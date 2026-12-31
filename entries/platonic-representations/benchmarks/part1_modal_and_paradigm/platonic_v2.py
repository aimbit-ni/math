# SPDX-License-Identifier: MIT
"""platonic_v2: closed-form alignment between frozen representation spaces.

Conventions. Samples are rows. A translator maps `x -> x @ W_eff.T + b_eff`. Every statistic
(mean, spectrum, rotation) is fitted on anchor pairs in `fit` and frozen afterwards.

Theorem names refer to the Lean 4 library `PlatonicRep` of this entry. The theorems hold
under exact hypotheses (equal kernels, exact whitening). Real models satisfy them only
approximately, so the theorems motivate the construction; they do not certify its accuracy.
"""
from __future__ import annotations

import math

import numpy as np
import torch

F64 = torch.float64


def _t(x):
    return torch.as_tensor(x).to(F64)


# =========================================================================== alignment metrics
# Centring runs in float64 and by means, without an explicit centring matrix.
def center_gram(K):
    """H K H by means (`centerMatrix_add_bias`: any bias u_i + v_j cancels)."""
    K = _t(K)
    return K - K.mean(0, keepdim=True) - K.mean(1, keepdim=True) + K.mean()


def hsic_biased(K, L):
    """tr(K H L H)."""
    return (center_gram(K) * center_gram(L).T).sum()


def hsic_unbiased(K, L):
    """Song et al. 2012, Eq. 5."""
    m = K.shape[0]
    K, L = _t(K).clone().fill_diagonal_(0), _t(L).clone().fill_diagonal_(0)
    v = (K * L.T).sum() + K.sum() * L.sum() / ((m - 1) * (m - 2)) - 2 * (K.sum(0) * L.sum(1)).sum() / (m - 2)
    return v / (m * (m - 3))


def _norm_ratio(kl, kk, ll):
    d = math.sqrt(max(float(kk) * float(ll), 0.0))
    return float(kl) / d if d > 0 else 0.0


def cka(X, Y, unbiased=False):
    """Linear CKA. Invariant to orthogonal maps, not to invertible linear ones (`cka_not_gl_invariant`)."""
    X, Y = _t(X), _t(Y)
    K, L = X @ X.T, Y @ Y.T
    h = hsic_unbiased if unbiased else hsic_biased
    return _norm_ratio(h(K, L), h(K, K), h(L, L))


def _knn_mask(K, k, exclude_self=True):
    K = _t(K).clone()
    if exclude_self:
        K.fill_diagonal_(-math.inf)
    return torch.zeros_like(K).scatter_(1, K.topk(k, dim=1).indices, 1.0)


def mutual_knn(X, Y, topk=10):
    """Mean overlap of the k-nearest-neighbour sets; depends on rankings only
    (`ordinal_alignment_without_isometry`)."""
    X, Y = _t(X), _t(Y)
    return float((_knn_mask(X @ X.T, topk) * _knn_mask(Y @ Y.T, topk)).sum(1).mean() / topk)


METRICS = {"cka": cka, "mutual_knn": mutual_knn}


def compute_score(x_layers, y_layers, metric="mutual_knn", normalize=True, **kw):
    """Best (score, (x_layer, y_layer)), always in (x, y) order, starting from -inf."""
    best, pair = -math.inf, None
    nz = (lambda t: torch.nn.functional.normalize(_t(t), dim=-1)) if normalize else _t
    ys = [nz(y) for y in y_layers]
    for i, x in enumerate(x_layers):
        x = nz(x)
        for j, y in enumerate(ys):
            s = METRICS[metric](x, y, **kw)
            if s > best:
                best, pair = s, (i, j)
    return best, pair


def null_calibrated(X, Y, metric="cka", n_perm=200, alpha=0.05, seed=0, **kw):
    """Permutation-null calibration of Groeger, Wen, Brbic (arXiv 2602.14486, Eq. 8-12).

    tau is the ceil((1-alpha)(K+1))-th order statistic of the K null scores and the observed one;
    calibrated = max((s - tau) / (1 - tau), 0). Kernels are built once: permuting Y permutes L.
    """
    X, Y = _t(X), _t(Y)
    n, g = X.shape[0], torch.Generator().manual_seed(seed)
    if metric == "cka":
        A, B = center_gram(X @ X.T), center_gram(Y @ Y.T)
        scale = float(A.norm() * B.norm())
        f = lambda B_: float((A * B_).sum()) / scale
    elif metric == "mutual_knn":
        k = kw.get("topk", 10)
        A, B = _knn_mask(X @ X.T, k), _knn_mask(Y @ Y.T, k)
        f = lambda B_: float((A * B_).sum()) / (n * k)
    else:
        raise ValueError(metric)
    s = f(B)
    null = np.array([f(B[p][:, p]) for p in (torch.randperm(n, generator=g) for _ in range(n_perm))])
    tau = np.sort(np.append(null, s))[math.ceil((1 - alpha) * (n_perm + 1)) - 1]
    return {"observed": s, "null_mean": float(null.mean()), "null_std": float(null.std()), "tau": float(tau),
            "calibrated": float(max((s - tau) / (1 - tau), 0.0)), "p": float((1 + (null >= s).sum()) / (n_perm + 1))}


# =========================================================================== translators
def spectrum(Xc):
    """Thin SVD (U, S, V) of a centred matrix through the smaller Gram matrix, in float64."""
    m, d = Xc.shape
    if m <= d:
        w, U = torch.linalg.eigh(Xc @ Xc.T)
        w, U = w.flip(0).clamp_min(0), U.flip(1)
        S = w.sqrt()
        keep = S > S[0] * 1e-7
        U, S = U[:, keep], S[keep]
        return U, S, Xc.T @ U / S
    w, V = torch.linalg.eigh(Xc.T @ Xc)
    w, V = w.flip(0).clamp_min(0), V.flip(1)
    S = w.sqrt()
    keep = S > S[0] * 1e-7
    V, S = V[:, keep], S[keep]
    return Xc @ V / S, S, V


class Anchors:
    """Mean and spectrum of one side of the anchor set. Reusable across translators."""

    def __init__(self, X):
        X = _t(X)
        self.m, self.mu = X.shape[0], X.mean(0)
        self.Xc = X - self.mu
        self.U, self.S, self.V = spectrum(self.Xc)

    def whitener(self, r, shrink):
        """(V_r, gains) with gains (s_j^2/(m-1) + lam)^(-1/2) and lam = shrink * mean top-r variance."""
        var = self.S[:r] ** 2 / (self.m - 1)
        return self.V[:, :r], (var + shrink * var.mean()).rsqrt()


def _anchors(X):
    return X if isinstance(X, Anchors) else Anchors(X)


class LinearTranslator:
    """Common part: one matrix W_eff, one bias b_eff."""

    W_eff: torch.Tensor
    b_eff: torch.Tensor

    def _set(self, W, ax, ay):
        self.ax, self.ay, self.W_eff, self.b_eff = ax, ay, W, ay.mu - W @ ax.mu
        return self

    def translate(self, X):
        return _t(X) @ self.W_eff.T + self.b_eff

    def pullback_linear_head(self, W_B, b_B):
        """Head on B -> head on A with the same value on translated inputs (`skill_transplant`):
        W_B @ (W_eff x + b_eff) + b_B = (W_B W_eff) x + (b_B + W_B b_eff). No extra FLOPs at inference."""
        W_B, b_B = _t(W_B), _t(b_B)
        return W_B @ self.W_eff, b_B + W_B @ self.b_eff

    def anchor_amplitude_ratio(self):
        """RMS(Y - mu_Y) / RMS(Yhat - mu_Y) on the anchors themselves: how much the map shrinks targets.
        In-sample, so it understates the shrinkage on new topics whenever the fit overfits."""
        return float(self.ay.Xc.norm() / (self.ax.Xc @ self.W_eff.T).norm().clamp_min(1e-300))

    def rescaled(self, alpha):
        """Same map with displacements from the anchor mean multiplied by alpha: still one affine map.
        Cosine retrieval centred on the anchors does not change; the logits of a head with a bias do."""
        return LinearTranslator()._set(alpha * self.W_eff, self.ax, self.ay)


class SpectralWhitenedProcrustes(LinearTranslator):
    """Whiten both sides on the anchors, rotate, de-whiten: closed form, no SGD.

    Exact whitening turns a linear relation into an orthogonal one (`whitening_forces_orthogonal`),
    and U V^T of svd(Z_Y^T Z_X) is the best rotation (`procrustes_optimal`). With m anchors and
    r = m-1, shrink = 0, the fit is exact for *any* targets, so zero anchor error proves nothing.
    """

    def __init__(self, r=128, shrink=0.1):
        self.r, self.shrink = r, shrink

    def fit(self, X, Y):
        ax, ay = _anchors(X), _anchors(Y)
        r = min(self.r, ax.m - 1, len(ax.S), len(ay.S))
        Vx, gx = ax.whitener(r, self.shrink)
        Vy, gy = ay.whitener(r, self.shrink)
        # Z_Y^T Z_X with Z = Xc V diag(g) = U diag(S g)
        M = (ay.U[:, :r] * (ay.S[:r] * gy)).T @ (ax.U[:, :r] * (ax.S[:r] * gx))
        P, sv, Qt = torch.linalg.svd(M)
        self.Q, self.canonical_corr, self.rank = P @ Qt, sv / (ax.m - 1), r
        return self._set((Vy / gy) @ self.Q @ (Vx * gx).T, ax, ay)


def canonical_factors(ax, ay, r, shrink_x, shrink_y):
    """(L, R, rho) with W_eff = L diag(gamma) R^T for any mode filter gamma; rho = regularised canonical correlations."""
    r = min(r, ax.m - 1, len(ax.S), len(ay.S))
    Vx, gx = ax.whitener(r, shrink_x)
    Vy, gy = ay.whitener(r, shrink_y)
    M = (ay.U[:, :r] * (ay.S[:r] * gy)).T @ (ax.U[:, :r] * (ax.S[:r] * gx))
    P, sv, Qt = torch.linalg.svd(M)
    return (Vy / gy) @ P, (Vx * gx) @ Qt.T, sv / (ax.m - 1)


def mode_filter(rho, power, floor=0.0):
    """gamma_k = max(1 - floor / rho_k, 0) * rho_k^power.

    For power >= 1 this is max(rho - floor, 0) * rho^(power - 1). power = 0, floor = 0 gives gamma = 1
    (pure Procrustes), which the form max(rho - floor, 0) * rho^max(power - 1, 0) does not: it gives rho
    for every power in [0, 1].
    """
    rho = rho.clamp_min(1e-300)
    return (1 - floor / rho).clamp_min(0) * rho ** power


class FilteredWhitenedProcrustes(LinearTranslator):
    """Whitened Procrustes whose canonical modes are damped by `mode_filter` instead of all getting gain 1.

    power = 0, floor = 0 is `SpectralWhitenedProcrustes`. power = 1, floor = 0 is ridge regression
    restricted to the top-r principal subspaces: diag(g_Y)^-1 P diag(rho) Q^T diag(g_X) =
    diag(g_Y)^-1 M diag(g_X) / (m-1), and g_Y cancels against the one inside M. At full rank it is ridge
    exactly, so only power != 1, floor > 0 or truncation can make a difference to ridge.
    """

    def __init__(self, r=256, shrink_x=10.0, shrink_y=10.0, power=1.0, floor=0.0, normalized=False):
        self.r, self.shrink_x, self.shrink_y = r, shrink_x, shrink_y
        self.power, self.floor, self.normalized = power, floor, normalized

    def fit(self, X, Y):
        ax, ay = _anchors(X), _anchors(Y)
        L, R, rho = canonical_factors(ax, ay, self.r, self.shrink_x, self.shrink_y)
        self.canonical_corr, self.rank = rho, len(rho)
        self.gamma = mode_filter(rho / rho[0].clamp_min(1e-12) if self.normalized else rho, self.power, self.floor)
        return self._set((L * self.gamma) @ R.T, ax, ay)


class SubspaceProcrustes(LinearTranslator):
    """Same rotation without whitening, with one global scale."""

    def __init__(self, r=128):
        self.r = r

    def fit(self, X, Y):
        ax, ay = _anchors(X), _anchors(Y)
        r = min(self.r, ax.m - 1, len(ax.S), len(ay.S))
        M = (ay.U[:, :r] * ay.S[:r]).T @ (ax.U[:, :r] * ax.S[:r])
        P, sv, Qt = torch.linalg.svd(M)
        self.Q, self.rank = P @ Qt, r
        return self._set(sv.sum() / (ax.S[:r] ** 2).sum() * ay.V[:, :r] @ self.Q @ ax.V[:, :r].T, ax, ay)


class RidgeTranslator(LinearTranslator):
    """Least squares with ridge = alpha * mean squared singular value (alpha = 0: ordinary least squares)."""

    def __init__(self, alpha=0.1):
        self.alpha = alpha

    def fit(self, X, Y):
        ax, ay = _anchors(X), _anchors(Y)
        g = ax.S / (ax.S ** 2 + self.alpha * (ax.S ** 2).mean())
        self.rank = len(ax.S)
        return self._set((ay.Xc.T @ ax.U) * g @ ax.V.T, ax, ay)


class RandomOrthogonal(LinearTranslator):
    """Unaligned control: a random partial isometry with matched mean and scale."""

    def __init__(self, seed=0):
        self.seed = seed

    def fit(self, X, Y):
        ax, ay = _anchors(X), _anchors(Y)
        d1, d2 = ax.Xc.shape[1], ay.Xc.shape[1]
        G = torch.randn(max(d1, d2), min(d1, d2), generator=torch.Generator().manual_seed(self.seed), dtype=F64)
        R = torch.linalg.qr(G).Q
        self.rank = min(d1, d2)
        return self._set(ay.S.norm() / ax.S.norm() * (R if d2 >= d1 else R.T), ax, ay)


# =========================================================================== open-world heads
def cosine_prototype_head(Y, y, mu):
    """Unit class prototypes of L2-normalised, anchor-centred features. Every class counts once whatever
    its size. The logits vanish at mu and have no other bias, so argmax ignores the length of yhat - mu."""
    nz = lambda T: torch.nn.functional.normalize(T, dim=1)
    Z, y, classes = nz(_t(Y) - mu), np.asarray(y), np.unique(y)
    W = nz(torch.stack([Z[y == c].mean(0) for c in classes]))
    return W, -W @ mu, classes


def sinkhorn_prior(logits, iters=300):
    """TRANSDUCTIVE. Posteriors of an unlabelled batch rescaled until every class gets equal total mass.
    Assumes a class-balanced batch and is wrong by construction when the batch is not."""
    Q = torch.softmax(_t(logits), 1)
    n, c = Q.shape
    for _ in range(iters):
        Q = Q * (n / c / Q.sum(0).clamp_min(1e-300))
        Q = Q / Q.sum(1, keepdim=True)
    return Q


# =========================================================================== retrieval
class Scorer:
    """Cosine similarity in the target space, centred on the anchors, optionally anchor-whitened."""

    def __init__(self, Y_anchor, r=None, shrink=0.1):
        ay = _anchors(Y_anchor)
        self.mu, self.P = ay.mu, None
        if r is not None:
            V, g = ay.whitener(min(r, len(ay.S)), shrink)
            self.P = V * g

    def __call__(self, Yhat, Y):
        f = lambda T: torch.nn.functional.normalize((_t(T) - self.mu) if self.P is None else (_t(T) - self.mu) @ self.P, dim=1)
        return f(Yhat) @ f(Y).T


def retrieval_ranks(S):
    """0-based rank of the true partner per row; ties count against us."""
    d = S.diagonal()[:, None]
    return ((S >= d).sum(1) - 1).cpu().numpy()


def retrieval_metrics(S):
    out = {}
    for name, M in (("x2y", S), ("y2x", S.T)):
        r = retrieval_ranks(M)
        out[name] = {**{f"R@{k}": float((r < k).mean()) for k in (1, 5, 10)}, "MRR": float((1 / (r + 1)).mean())}
    return out


# =========================================================================== anchors and certificate
def select_pivoted_qr_anchors(X_pool, m, rank=None):
    """Greedy max-volume (pivoted Gram-Schmidt) choice of m rows, from model A's features only.

    `rank`: work in the top-`rank` principal subspace of the pool (None: full space). When the
    residual is exhausted before m rows are found, a new round starts on the remaining rows.
    """
    X = _t(X_pool)
    R0 = X - X.mean(0)
    if rank is not None:
        U, S, _ = spectrum(R0)
        R0 = U[:, :rank] * S[:rank]
    if m > len(R0):
        raise ValueError("more anchors than pool rows")
    chosen, free = [], torch.ones(len(R0), dtype=torch.bool)
    R, floor = R0.clone(), 1e-9 * float((R0 ** 2).sum(1).max())
    while len(chosen) < m:
        e = torch.where(free, (R ** 2).sum(1), -1.0)
        i = int(e.argmax())
        if e[i] <= floor:
            R = R0.clone()
            e = torch.where(free, (R ** 2).sum(1), -1.0)
            i = int(e.argmax())
        chosen.append(i)
        free[i] = False
        n = R[i].norm()
        if n > 0:
            q = R[i] / n
            R = R - (R @ q)[:, None] * q
    return np.array(chosen)


def ood_certificate(X_test, X_anchor, rank=None):
    """Label-free diagnostic from model A's inputs alone.

    With c the minimum-norm affine expansion x ~ sum_i c_i a_i (sum c_i = 1) in the top-`rank`
    anchor subspace, returns
      kappa    = sum |c_i|, the factor in the bound eps + (delta+eps) kappa (`quantitative_transfer`);
      rho_perp = |(I-P)(x-mu)| / |x-mu|, the part no anchor constrains
                 (`anchor_rank_deficiency_ood_catastrophe`).
    """
    a = _anchors(X_anchor)
    r = len(a.S) if rank is None else min(rank, len(a.S))
    D = _t(X_test) - a.mu
    P = D @ a.V[:, :r]
    c = (P / a.S[:r]) @ a.U[:, :r].T + 1.0 / a.m
    n2 = (D ** 2).sum(1)
    rho = ((n2 - (P ** 2).sum(1)).clamp_min(0) / n2.clamp_min(1e-300)).sqrt()
    return {"kappa": c.abs().sum(1).numpy(), "rho_perp": rho.numpy(), "coeffs": c}


# =========================================================================== theta and hive
class ThetaCanonicalizer:
    """Gauge fixing for two-layer MLPs  x -> W2 act(W1 x + b1) + b2,  params = (W1, b1, W2, b2).

    Neuron permutations are exact symmetries (`mlpEval_perm_invariant`). General rotations of a
    ReLU/GELU layer are not, so the orthogonal gauge is applied to the output head only.
    """

    def __init__(self, act=torch.relu):
        self.act = act

    def hidden(self, p, X):
        return self.act(_t(X) @ _t(p[0]).T + _t(p[1]))

    def forward(self, p, X):
        return self.hidden(p, X) @ _t(p[2]).T + _t(p[3])

    def match(self, p1, p2, X_anchor):
        """Permutation of model 2's neurons that maximises activation correlation with model 1."""
        from scipy.optimize import linear_sum_assignment

        z = lambda H: (H - H.mean(0)) / (H - H.mean(0)).norm(dim=0).clamp_min(1e-12)
        C = z(self.hidden(p1, X_anchor)).T @ z(self.hidden(p2, X_anchor))
        return torch.as_tensor(linear_sum_assignment(C.numpy(), maximize=True)[1])

    def canonicalize(self, p1, p2, X_anchor):
        i = self.match(p1, p2, X_anchor)
        W1, b1, W2, b2 = map(_t, p2)
        return W1[i], b1[i], W2[:, i], b2

    def transport_head(self, p1, p2, X_anchor):
        """Model 2's head in model 1's hidden frame, W2 Q with h2 ~ Q h1 (`theta_canonical_head_unique`)."""
        H1, H2 = self.hidden(p1, X_anchor), self.hidden(p2, X_anchor)
        U, _, Vt = torch.linalg.svd(H2.T @ H1)
        return _t(p2[2]) @ (U @ Vt), _t(p2[3])

    @staticmethod
    def interpolate(p1, p2, t=0.5):
        return tuple((1 - t) * _t(a) + t * _t(b) for a, b in zip(p1, p2))

    @staticmethod
    def distance(p1, p2):
        return math.sqrt(sum(float(((_t(a) - _t(b)) ** 2).sum()) for a, b in zip(p1, p2)))


class WeightLatent:
    """Linear autoencoder of whole checkpoints: theta -> z in R^k -> theta_hat (PCA of flattened weights)."""

    @staticmethod
    def flatten(p):
        return torch.cat([_t(a).reshape(-1) for a in p])

    @staticmethod
    def unflatten(v, like):
        return tuple(a.reshape(b.shape) for a, b in zip(v.split([b.numel() for b in like]), like))

    def fit(self, params):
        T = torch.stack([self.flatten(p) for p in params])
        self.mu = T.mean(0)
        _, self.S, self.V = spectrum(T - self.mu)
        return self

    def encode(self, p, k):
        return (self.flatten(p) - self.mu) @ self.V[:, :k]

    def decode(self, z, like):
        return self.unflatten(self.mu + self.V[:, :len(z)] @ z, like)


def effective_rank(M):
    """exp(entropy) of the normalised squared singular values."""
    s = torch.linalg.svdvals(_t(M)) ** 2
    s = s / s.sum()
    s = s[s > 0]
    return float(torch.exp(-(s * s.log()).sum()))


class HiveMerger:
    """One head on backbone A equal to the average of head A and the transported head B
    (`hive_single_backbone_merge`)."""

    def __init__(self, translator: LinearTranslator):
        self.t = translator

    def merge(self, W_A, b_A, W_B, b_B, t=0.5):
        W, b = self.t.pullback_linear_head(W_B, b_B)
        return (1 - t) * _t(W_A) + t * W, (1 - t) * _t(b_A) + t * b
