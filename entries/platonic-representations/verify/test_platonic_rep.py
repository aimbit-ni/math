#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Numerical companion to PlatonicRep: translators, repair protocols and superposition.

Needs Python 3.9+ and NumPy. Uses synthetic data only: no network, no model weights, no GPU.
"""
import itertools
import unittest

import numpy as np


# --------------------------------------------------------------------------- translators

class Translator:
    """Row-vector translator x -> (x - mx) W.T + my whose statistics come from anchor rows only."""

    def __init__(self, W, mx, my):
        self.W, self.mx, self.my = W, mx, my

    def __call__(self, X):
        return (X - self.mx) @ self.W.T + self.my


def finite(name, *arrays):
    """The arrays in float64. NaN and infinity are rejected, because comparisons would hide them."""
    arrays = [np.asarray(a, dtype=np.float64) for a in arrays]
    if not all(np.all(np.isfinite(a)) for a in arrays):
        raise ValueError(f"non-finite {name} inputs")
    return arrays


def whitener(X, shrink):
    """Principal axes and gains 1 / sqrt(s^2 + shrink) of centered anchors.

    Without shrinkage, directions with a singular value at rounding level get gain 0 (pseudoinverse).
    """
    X, shrink = finite("whitener", X, shrink)
    if shrink < 0:
        raise ValueError("shrink must be nonnegative")
    _, s, Vt = np.linalg.svd(X, full_matrices=False)
    var = s ** 2 + shrink
    tol = max(X.shape) * np.finfo(np.float64).eps * (s[0] if len(s) and s[0] > 0 else 1.0)
    active = s > tol if shrink == 0 else var > 0
    return Vt.T, np.where(active, 1.0 / np.sqrt(np.maximum(var, 1e-300)), 0.0)


def mode_gain(tau, p, rho):
    """Gain max(1 - tau / rho, 0) * rho^p of a mode with canonical correlation rho, scalar or array.

    For rho > 0 this is `PlatonicRep.ProtocolAndSuperposition.modeGain`, and 0 < rho is the domain of the
    `modeGain_*` theorems. A mode with rho <= 0 is inactive and gets gain 0 for every tau and p. This is a
    convention of the numerical code: it avoids the NaN of 0 / 0, and it differs from the Lean definition
    at rho = p = 0, where division by zero gives 0 and the formula reads 1.
    """
    tau, rho_arr = finite("mode_gain", tau, rho)
    safe_rho = np.where(rho_arr > 0, rho_arr, 1.0)
    with np.errstate(over="ignore"):                       # tau / rho may overflow to inf, the gain is then 0
        gain = np.where(rho_arr > 0, np.maximum(1.0 - tau / safe_rho, 0.0) * safe_rho ** p, 0.0)
    return float(gain) if gain.ndim == 0 else gain


def filtered(X, Y, p, tau, lx=0.0, ly=0.0):
    """FilteredWhitenedProcrustes: gain `mode_gain` on every canonical mode.

    Whitening is undone with the pseudoinverse, so directions without variance stay at zero.
    """
    mx, my = X.mean(0), Y.mean(0)
    Vx, gx = whitener(X - mx, lx)
    Vy, gy = whitener(Y - my, ly)
    P, rho, Qt = np.linalg.svd((Vy * gy).T @ (Y - my).T @ (X - mx) @ (Vx * gx), full_matrices=False)
    inv_gy = np.divide(1.0, gy, out=np.zeros_like(gy), where=gy > 0)
    return Translator((Vy * inv_gy) @ (P * mode_gain(tau, p, rho)) @ Qt @ (Vx * gx).T, mx, my)


def ridge(X, Y, lam):
    mx, my = X.mean(0), Y.mean(0)
    Xc = X - mx
    return Translator((Y - my).T @ Xc @ np.linalg.inv(Xc.T @ Xc + lam * np.eye(Xc.shape[1])), mx, my)


def pessimistic_mrr(M):
    """Mean reciprocal rank of the diagonal entry in each row. Ties count against the predictor."""
    return float(np.mean(1.0 / (M >= np.diag(M)[:, None]).sum(axis=1)))


def retrieval_mrr(translator, X, Y, direction="both"):
    """Mean reciprocal rank of the paired row under cosine similarity around the anchor mean `my`.

    "x2y" ranks the rows of Y for each translated row of X, "y2x" the translated rows for each row of Y,
    and "both" averages the two. The rank counts all candidates that are at least as similar as the true
    partner, so N rows that all tie get 1 / N. A row equal to `my` has no direction and similarity 0.
    """
    if direction not in ("both", "x2y", "y2x"):
        raise ValueError(f"unknown direction {direction!r}")
    pred, Y, my = finite("retrieval", translator(X), Y, translator.my)
    if len(pred) == 0 or pred.shape != Y.shape:
        raise ValueError(f"retrieval needs paired, nonempty rows, got shapes {pred.shape} and {Y.shape}")

    def unit(Z):
        Zc = Z - my
        norms = np.linalg.norm(Zc, axis=1, keepdims=True)
        return np.divide(Zc, norms, out=np.zeros_like(Zc), where=norms > 0)

    S = unit(pred) @ unit(Y).T
    if direction == "x2y":
        return pessimistic_mrr(S)
    if direction == "y2x":
        return pessimistic_mrr(S.T)
    return 0.5 * (pessimistic_mrr(S) + pessimistic_mrr(S.T))


def pivoted_qr(X, m):
    """Greedy choice of m rows with the largest residual after projection on the chosen ones."""
    R, chosen = X - X.mean(0), []
    for _ in range(m):
        norms = (R ** 2).sum(1)
        norms[chosen] = -1
        i = int(norms.argmax())
        chosen.append(i)
        q = R[i] / np.linalg.norm(R[i])
        R = R - np.outer(R @ q, q)
    return chosen


def fit_and_select(X, Y, rows, groups):
    """Select (p, tau, shrinkage) by leaving one anchor group out, then refit on all anchor rows."""
    def score(config):
        out = []
        for g in np.unique(groups[rows]):
            fit, val = rows[groups[rows] != g], rows[groups[rows] == g]
            p, tau, lx = config
            out.append(retrieval_mrr(filtered(X[fit], Y[fit], p, tau, lx, 1.0), X[val], Y[val]))
        return np.mean(out)

    best = max(itertools.product((0, 1, 2), (0.0, 0.1), (1.0, 10.0)), key=score)
    return best, filtered(X[rows], Y[rows], best[0], best[1], best[2], 1.0)


# --------------------------------------------------------------------------- shared helpers

def center(K):
    """Double centering as in `PlatonicRep.centerMatrix`. A result at rounding level is set to zero."""
    Kc = K - K.mean(axis=1, keepdims=True) - K.mean(axis=0, keepdims=True) + K.mean()
    return Kc if np.linalg.norm(Kc) > len(K) * np.finfo(np.float64).eps * np.linalg.norm(K) else np.zeros_like(K)


def cka(K, L):
    """Linear CKA of two Gram matrices, with the degenerate values of `PlatonicRep.cka`.

    It is 0 for at most one sample (`centerMatrix_eq_zero_of_le_one`) and if a centered matrix vanishes
    (`cka_eq_zero_of_center_left`, `cka_eq_zero_of_center_right`), as for a zero or constant matrix.
    """
    K, L = finite("cka", K, L)
    if K.ndim != 2 or K.shape[0] != K.shape[1] or K.shape != L.shape:
        raise ValueError(f"cka needs square matrices of one size, got shapes {K.shape} and {L.shape}")
    if len(K) <= 1:
        return 0.0
    Kc, Lc = center(K), center(L)
    denom = np.sqrt((Kc ** 2).sum() * (Lc ** 2).sum())
    return float((Kc * Lc).sum() / denom) if denom > 0 else 0.0


def r2(target, prediction, mean=0.0):
    """1 - relative squared error. `mean = 0` is the baseline of the Lean statement."""
    return 1 - ((target - prediction) ** 2).sum() / ((target - mean) ** 2).sum()


def orthogonal(rng, d):
    return np.linalg.qr(rng.normal(size=(d, d)))[0]


class TranslationProtocol(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        rng = np.random.default_rng(7)
        cls.groups = np.repeat(np.arange(5), 40)
        latent = rng.normal(size=(200, 6)) + 1.5 * rng.normal(size=(5, 6))[cls.groups]
        cls.X = latent @ rng.normal(size=(6, 9)) + 0.3 * rng.normal(size=(200, 9))
        cls.Y = latent @ rng.normal(size=(6, 8)) + 0.3 * rng.normal(size=(200, 8))
        cls.train, cls.test = np.flatnonzero(cls.groups < 3), np.flatnonzero(cls.groups >= 3)

    def test_held_out_rows_change_neither_selection_nor_fit(self):
        rng = np.random.default_rng(8)
        noisy_x, noisy_y = self.X.copy(), self.Y.copy()
        noisy_x[self.test] = 1e4 * rng.normal(size=(80, 9))
        noisy_y[self.test] = 1e4 * rng.normal(size=(80, 8))
        config, clean = fit_and_select(self.X, self.Y, self.train, self.groups)
        config_noisy, noisy = fit_and_select(noisy_x, noisy_y, self.train, self.groups)
        self.assertEqual(config, config_noisy)
        for name in ("W", "mx", "my"):
            np.testing.assert_array_equal(getattr(clean, name), getattr(noisy, name))
        chance = np.mean(1 / np.arange(1, 81))
        self.assertGreater(retrieval_mrr(clean, self.X[self.test], self.Y[self.test]), 5 * chance)

    def test_leak_detector_reacts_to_pooled_statistics(self):
        leaky = lambda X: whitener(X - X.mean(0), 1.0)[1]
        changed = self.X.copy()
        changed[self.test] *= 10
        self.assertFalse(np.allclose(leaky(self.X), leaky(changed)))
        np.testing.assert_array_equal(leaky(self.X[self.train]), leaky(changed[self.train]))

    def test_whitening_and_procrustes(self):
        X, Y = (Z[self.train] - Z[self.train].mean(0) for Z in (self.X, self.Y))
        (Vx, gx), (Vy, gy) = whitener(X, 0), whitener(Y, 0)
        Zx, Zy = X @ (Vx * gx), Y @ (Vy * gy)
        np.testing.assert_allclose(Zx.T @ Zx, np.eye(9), atol=1e-10)
        P, _, Qt = np.linalg.svd(Zy.T @ Zx, full_matrices=False)
        Q = P @ Qt
        np.testing.assert_allclose(Q @ Q.T, np.eye(8), atol=1e-10)
        rng = np.random.default_rng(9)
        best = np.trace(Q.T @ Zy.T @ Zx)
        self.assertTrue(all(np.trace(orthogonal(rng, 9)[:8].T @ Zy.T @ Zx) < best for _ in range(200)))
        np.testing.assert_allclose((Vy / gy) @ Q @ (Vx * gx).T,
                                   filtered(self.X[self.train], self.Y[self.train], 0, 0).W, atol=1e-9)

    def test_power_one_without_floor_is_ridge(self):
        X, Y = self.X[self.train], self.Y[self.train]
        for lx, ly in ((0.5, 0.1), (20.0, 0.1), (20.0, 50.0)):
            np.testing.assert_allclose(filtered(X, Y, 1, 0, lx, ly).W, ridge(X, Y, lx).W, atol=1e-10)
        self.assertGreater(np.abs(filtered(X, Y, 0, 0, 20, 1).W - ridge(X, Y, 20).W).max(), 1e-2)

    def test_mode_gain(self):
        rho = np.linspace(0.01, 1, 100)
        np.testing.assert_array_equal(mode_gain(0, 0, rho), 1)
        np.testing.assert_array_equal(mode_gain(0, 1, rho), rho)
        np.testing.assert_allclose(mode_gain(0.3, 1, rho), np.maximum(rho - 0.3, 0), atol=1e-15)
        for p in range(4):
            self.assertEqual(np.abs(mode_gain(0.3, p, rho[rho <= 0.3])).max(), 0)

    def test_constant_mean_translator_gets_worst_tie_mrr(self):
        X, Y = self.X[self.test], self.Y[self.test]
        mx, my = self.X[self.train].mean(0), self.Y[self.train].mean(0)
        constant = Translator(np.zeros((8, 9)), mx, my)            # predicts the anchor mean for every input
        for direction in ("both", "x2y", "y2x"):
            self.assertAlmostEqual(retrieval_mrr(constant, X, Y, direction), 1 / 80, places=12)

        # Identical rows tie: with k copies of each point the true partner has rank k.
        identity = Translator(np.eye(4), np.zeros(4), np.zeros(4))
        for copies in (1, 2, 5):
            Z = np.repeat(np.eye(4), copies, axis=0)
            for direction in ("both", "x2y", "y2x"):
                self.assertAlmostEqual(retrieval_mrr(identity, Z, Z, direction), 1 / copies, places=12)

        # Row 0 of Y is a hub: predictions 1 to 3 rank it before their partner, and every row of Y finds its partner first.
        P = 0.5 * np.eye(4) + np.eye(4)[0]
        self.assertAlmostEqual(retrieval_mrr(identity, P, np.eye(4), "x2y"), (1 + 3 / 2) / 4, places=12)
        self.assertAlmostEqual(retrieval_mrr(identity, P, np.eye(4), "y2x"), 1, places=12)
        self.assertAlmostEqual(retrieval_mrr(identity, P, np.eye(4)), 0.8125, places=12)
        fitted = filtered(self.X[self.train], self.Y[self.train], 1, 0.0, 1.0, 1.0)
        x2y, y2x = (retrieval_mrr(fitted, X, Y, d) for d in ("x2y", "y2x"))
        self.assertAlmostEqual(retrieval_mrr(fitted, X, Y), 0.5 * (x2y + y2x), places=15)

        for bad in (np.nan, np.inf, -np.inf):
            broken_x, broken_y, broken_my = X.copy(), Y.copy(), my.copy()
            broken_x[3, 2] = broken_y[3, 2] = broken_my[2] = bad
            with self.assertRaises(ValueError):
                retrieval_mrr(fitted, broken_x, Y)
            with self.assertRaises(ValueError):
                retrieval_mrr(fitted, X, broken_y)
            with self.assertRaises(ValueError):
                retrieval_mrr(Translator(fitted.W, mx, broken_my), X, Y)
        for arguments in ((X, Y, "y2y"), (X[:0], Y[:0]), (X, Y[:-1]), (X, Y[:, :-1])):
            with self.assertRaises(ValueError):
                retrieval_mrr(fitted, *arguments)

    def test_degenerate_boundaries_cka_mode_gain_and_whitener(self):
        rng = np.random.default_rng(16)
        A = rng.normal(size=(8, 3))
        gram = A @ A.T
        self.assertAlmostEqual(cka(gram, gram), 1, places=12)
        for flat in (np.zeros((8, 8)), np.full((8, 8), 5.0)):      # Basic.cka_eq_zero_of_center_left and _right
            for pair in ((flat, gram), (gram, flat), (flat, flat)):
                self.assertEqual(cka(*pair), 0.0)
        self.assertEqual(cka(np.full((7, 7), 0.1), gram[:7, :7]), 0.0)       # 0.1 and 1 / 7 are not exact
        self.assertEqual(cka(np.array([[2.0]]), np.array([[3.0]])), 0.0)     # Basic.centerMatrix_eq_zero_of_le_one
        self.assertEqual(cka(np.zeros((0, 0)), np.zeros((0, 0))), 0.0)
        for pair in ((gram, gram[:7, :7]), (A, A), (np.full((8, 8), np.nan), gram), (gram, np.full((8, 8), np.inf))):
            with self.assertRaises(ValueError):
                cka(*pair)

        for p in (0, 1, 2):
            for tau in (0.0, 0.3):
                self.assertEqual(mode_gain(tau, p, 0.0), 0.0)
                np.testing.assert_array_equal(mode_gain(tau, p, np.array([0.0, 0.5])), [0.0, mode_gain(tau, p, 0.5)])
        self.assertIsInstance(mode_gain(0.3, 1, 0.5), float)
        for arguments in ((np.nan, 0, 0.5), (0.0, 0, np.nan), (0.0, 1, np.array([0.5, np.inf]))):
            with self.assertRaises(ValueError):
                mode_gain(*arguments)

        V, gains = whitener(np.zeros((20, 9)), 0.0)
        self.assertEqual(V.shape, (9, 9))
        self.assertTrue(np.all(np.isfinite(V)))
        np.testing.assert_array_equal(gains, np.zeros(9))
        for arguments in ((np.full((20, 9), np.nan), 0.0), (np.zeros((20, 9)), -1.0), (np.zeros((20, 9)), np.nan)):
            with self.assertRaises(ValueError):
                whitener(*arguments)
        with np.errstate(all="raise"):
            for p in (0, 1, 2):
                zero = filtered(np.zeros((20, 9)), np.zeros((20, 8)), p, 0, 0.0, 0.0)
                np.testing.assert_array_equal(zero.W, np.zeros((8, 9)))

        # Rank-deficient data without shrinkage: power 1 is the minimum-norm least-squares map.
        X, Y = rng.normal(size=(20, 5)) @ rng.normal(size=(5, 9)), rng.normal(size=(20, 3)) @ rng.normal(size=(3, 8))
        least_squares = (np.linalg.pinv(X - X.mean(0), rcond=1e-10) @ (Y - Y.mean(0))).T
        np.testing.assert_allclose(filtered(X, Y, 1, 0).W, least_squares, atol=1e-10)
        self.assertEqual(np.linalg.matrix_rank(filtered(X, Y, 0, 0).W, tol=1e-10), 3)

    def test_pivoted_qr_conditioning(self):
        rng = np.random.default_rng(10)
        pool = np.vstack([0.02 * rng.normal(size=(180, 12)) + rng.normal(size=12), rng.normal(size=(20, 12))])
        floor = lambda rows: np.linalg.svd(pool[rows] - pool.mean(0), compute_uv=False)[-1]
        chosen = pivoted_qr(pool, 12)
        self.assertEqual(len(set(chosen)), 12)
        random = [floor(rng.choice(200, 12, replace=False)) for _ in range(200)]
        self.assertGreater(floor(chosen), 10 * np.median(random))

    def test_rank_deficient_anchors_hide_a_reflection(self):
        rng = np.random.default_rng(11)
        d = 8
        basis = orthogonal(rng, d)
        w, anchors = basis[0], rng.normal(size=(40, d - 1)) @ basis[1:]
        self.assertEqual(np.linalg.matrix_rank(anchors), d - 1)
        Q = np.eye(d) - 2 * np.outer(w, w)
        np.testing.assert_allclose(Q.T @ Q, np.eye(d), atol=1e-12)
        self.assertLess(np.abs(anchors @ Q.T - anchors).max(), 1e-12)
        f = 3.5 * w
        self.assertAlmostEqual(np.linalg.norm(Q @ f - f), 2 * np.linalg.norm(f), places=12)


class RepairProtocol(unittest.TestCase):

    def test_skip_stream_hides_an_inverted_jump(self):
        rng = np.random.default_rng(12)
        delta = rng.normal(size=64)
        u = rng.normal(size=64)
        u -= (u @ delta) / (delta @ delta) * delta
        eps = 0.0099
        u *= np.sqrt((4 / eps - 1) * (delta @ delta) / (u @ u))
        self.assertAlmostEqual(r2(delta, -delta), -3, places=12)
        self.assertGreater(r2(u + delta, u - delta), 0.99)
        self.assertAlmostEqual(r2(u + delta, u - delta), 1 - eps, places=10)  # the bound is attained

    def test_two_zero_factors_do_not_train(self):
        rng = np.random.default_rng(13)
        Z, target = rng.normal(size=(50, 5)), rng.normal(size=(50, 4))

        def train(W, T, steps=50):
            for _ in range(steps):
                error = Z @ T.T @ W.T - target
                W, T = W - 1e-3 * 2 * error.T @ Z @ T.T, T - 1e-3 * 2 * W.T @ error.T @ Z
            return W, T, ((Z @ T.T @ W.T - target) ** 2).sum()

        W, T, loss = train(np.zeros((4, 3)), np.zeros((3, 5)))
        self.assertFalse(W.any() or T.any())
        self.assertEqual(loss, (target ** 2).sum())
        self.assertLess(train(np.zeros((4, 3)), rng.normal(size=(3, 5)))[2], loss)  # one zero factor trains

    def test_overcomplete_dictionary_has_a_common_nullspace(self):
        rng = np.random.default_rng(14)
        for d, m in ((4, 5), (16, 64)):
            D = rng.normal(size=(d, m))
            v = np.linalg.svd(D)[2][-1]
            self.assertAlmostEqual(np.linalg.norm(v), 1, places=12)
            for e in (1, d, 2 * d):
                self.assertLess(np.abs(rng.normal(size=(e, d)) @ D @ v).max(), 1e-11)
        self.assertEqual(np.linalg.matrix_rank(rng.normal(size=(5, 5)) @ rng.normal(size=(5, 4))), 4)

    def test_equal_distance_order_with_smaller_cka(self):
        a, b = np.array([0.0, 1.0, 3.0]), np.array([0.0, 1.0, 4.0])
        da, db = (np.abs(np.subtract.outer(p, p)) for p in (a, b))
        for i, j, k, l in itertools.product(range(3), repeat=4):
            self.assertEqual(da[i, j] < da[k, l], db[i, j] < db[k, l])
        value = cka(np.outer(a, a), np.outer(b, b))
        self.assertLess(value, 1 - 1e-3)
        self.assertGreater(value, 0.9)

    def test_full_neighbor_agreement_with_vanishing_cka(self):
        for n in (10, 40, 160):
            i = np.arange(n)
            f, eps = i + i ** 2 / (2 * n ** 2), 1e-3 / n
            distance = np.subtract.outer(f, f) ** 2
            lifted = 2 * (1 - np.eye(n)) + eps ** 2 * distance     # squared distances of g = (e_i, eps f_i)
            order = lambda D, k: np.argsort(D + np.diag([np.inf] * n), axis=1)[:, :k]
            for k in (1, 5, n - 1):
                np.testing.assert_array_equal(order(distance, k), order(lifted, k))
            value = cka(np.outer(f, f), np.eye(n) + eps ** 2 * np.outer(f, f))
            self.assertAlmostEqual(value * np.sqrt(n - 1), 1, places=3)

    def test_swiglu_gauge_and_midpoint_collapse(self):
        rng = np.random.default_rng(15)
        silu = lambda t: t / (1 + np.exp(-t))
        block = lambda G, U, D, x: (silu(x @ G.T) * (x @ U.T)) @ D.T
        G, U, D = rng.normal(size=(12, 6)), rng.normal(size=(12, 6)), rng.normal(size=(4, 12))
        x = rng.normal(size=(100, 6))
        out = block(G, U, D, x)
        perm, c = rng.permutation(12), rng.choice([-1, 1], 12) * rng.uniform(0.5, 2, 12)
        copy = (G[perm], c[:, None] * U[perm], D[:, perm] / c)
        np.testing.assert_allclose(block(*copy, x), out, atol=1e-11)
        midpoint = block(*((p + q) / 2 for p, q in zip((G, U, D), copy)), x)
        self.assertLess(r2(out, midpoint), 0.5)
        opposite = block(G, (U + -U) / 2, (D + -D) / 2, x)          # scalings c = 1 and c = -1
        self.assertEqual(np.abs(opposite).max(), 0)


if __name__ == "__main__":
    unittest.main()
