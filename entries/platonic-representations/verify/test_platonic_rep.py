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


def whitener(X, shrink):
    """Principal axes and gains 1 / sqrt(s^2 + shrink) of centered anchors."""
    s, V = np.linalg.svd(X, full_matrices=False)[1:]
    return V.T, 1 / np.sqrt(s ** 2 + shrink)


def mode_gain(tau, p, rho):
    return np.maximum(1 - tau / rho, 0) * rho ** p


def filtered(X, Y, p, tau, lx=0.0, ly=0.0):
    """FilteredWhitenedProcrustes: gain `mode_gain` on every canonical mode."""
    mx, my = X.mean(0), Y.mean(0)
    Vx, gx = whitener(X - mx, lx)
    Vy, gy = whitener(Y - my, ly)
    P, rho, Qt = np.linalg.svd((Vy * gy).T @ (Y - my).T @ (X - mx) @ (Vx * gx), full_matrices=False)
    return Translator((Vy / gy) @ (P * mode_gain(tau, p, rho)) @ Qt @ (Vx * gx).T, mx, my)


def ridge(X, Y, lam):
    mx, my = X.mean(0), Y.mean(0)
    Xc = X - mx
    return Translator((Y - my).T @ Xc @ np.linalg.inv(Xc.T @ Xc + lam * np.eye(Xc.shape[1])), mx, my)


def retrieval_mrr(translator, X, Y):
    """Mean reciprocal rank of the paired row under cosine similarity around the anchor mean."""
    unit = lambda Z: Z / np.linalg.norm(Z, axis=1, keepdims=True)
    S = unit(translator(X) - translator.my) @ unit(Y - translator.my).T
    return float(np.mean(1 / (1 + (S > np.diag(S)[:, None]).sum(1))))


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

def cka(K, L):
    H = np.eye(len(K)) - 1 / len(K)
    Kc, Lc = H @ K @ H, H @ L @ H
    return float((Kc * Lc).sum() / np.sqrt((Kc ** 2).sum() * (Lc ** 2).sum()))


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
