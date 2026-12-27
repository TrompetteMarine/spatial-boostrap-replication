"""Quadratic window summaries and the two scalar interval procedures."""

from functools import lru_cache

import numpy as np
from scipy.optimize import brentq
from scipy.special import k0e

ALPHA = 0.05
SIDE = 12000.0
BASE = np.array([50, 100, 200, 400, 800, 1600])


def geometry(frame):
    """Shortest coordinate separations for the two padded study layouts."""
    u, v = (
        np.abs(np.subtract.outer(frame[j].to_numpy(), frame[j].to_numpy())) for j in ("x", "y")
    )
    assert max(u.max(), v.max()) < SIDE / 2
    return u, v, np.maximum(u, v)


def kernel(u, v, b, side=SIDE):
    """Return n K_b. The caller supplies toroidal distances u, v."""
    if not 0 < b <= side / 2:
        raise ValueError("Window width must lie in (0,H/2].")
    return np.maximum(1 - u / b, 0) * np.maximum(1 - v / b, 0) - (b / side) ** 2


def triple(u, v, s, side=SIDE):
    """Return n G_s, the signed combination of three window kernels."""
    a, b, c = (kernel(u, v, j * s, side) for j in (1, 2, 3))
    return (a / 2 - 4 * b + 4.5 * c) / (1 - 25 * (s / side) ** 2)


@lru_cache(None)
def lower_factor(k, beta):
    """Deterministic choice of q and u from Proposition 2."""
    if k < 1 or not 0 < beta < 0.5:
        raise ValueError("Require k >= 1 and 0 < beta < 1/2.")
    u = np.exp(np.linspace(-18, 60, 7801))
    transform = k0e(0.125 / u) / np.sqrt(4 * np.pi * u)
    q = (np.log(beta) / k - np.log(transform)) / u
    i = q.argmax()
    if not 0 < q[i] < 1:
        raise ValueError("Extend the deterministic search grid for this calibration.")
    return q[i], u[i]


def paired(y, alpha=ALPHA):
    """Replicate axis 1, scale axis 2. Split alpha over two samples and events."""
    m, widths = y.shape[1:]
    k = m // 2
    beta = alpha / (4 * widths)
    q, _ = lower_factor(k, beta)
    z = np.log(2 / beta)
    half = (y[:, : 2 * k : 2] - y[:, 1 : 2 * k : 2]) / 2
    scale = np.sqrt(np.mean(half**2, axis=1))
    return y.mean(axis=1), 2 * (np.sqrt(z / m) + z / m) * scale / np.sqrt(q)


@lru_cache(None)
def roots(m, n, alpha=ALPHA):
    """Chernoff roots with alpha/2 divided over n(n-1) archive forms."""
    if n < 2:
        raise ValueError("The pairwise envelope needs at least two sites.")
    eta = alpha / (2 * n * (n - 1))
    z = 2 * np.log(2 / eta) / m

    def f(y):
        return np.expm1(y) - y - z

    return np.exp([brentq(f, -z - 2, 0), brentq(f, 0, np.log(3 * z + 5))])


def envelope(x, distance, widths, drift, alpha=ALPHA):
    """Bound the absolute tail for every width in increasing order."""
    m, n = x.shape
    c = x.T @ x / m
    ii, jj = np.triu_indices(n, 1)
    a, b = roots(m, n, alpha)
    diag = c.diagonal()[ii] + c.diagonal()[jj]
    plus = np.maximum(0, diag + 2 * c[ii, jj])
    minus = np.maximum(0, diag - 2 * c[ii, jj])
    upper = np.maximum(abs(plus / b - minus / a), abs(plus / a - minus / b)) / 4
    tau = [2 * upper[distance[ii, jj] > s].sum() / n for s in widths]
    if (
        len(widths) != len(drift)
        or np.any(np.diff(widths) < 0)
        or np.any(np.asarray(drift) < 0)
    ):
        raise ValueError("Supply a nonnegative bound for each sorted width.")
    return np.minimum.accumulate(np.asarray(tau) + drift)


def intersection(center, radius):
    """Empty intersections have length zero and count as failures."""
    return np.maximum(0, (center - radius).max(axis=1)), (center + radius).min(axis=1)
