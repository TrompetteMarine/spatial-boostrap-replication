"""Independent simulation implementation. No imports from the estimator code."""

from functools import lru_cache

import numpy as np
import pandas as pd
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from scipy.special import gammaincinv, lambertw


@lru_cache(None)
def scale(m, count):
    """Use quadrature and a continuous search, then check adjacent grid points."""
    beta = 0.05 / (4 * count)

    def objective(t):
        u = np.exp(t)
        value, error = quad(
            lambda z: np.exp(-z * z / 2) / np.sqrt(1 + 2 * u * z * z),
            0,
            np.inf,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        assert error < 1e-11
        return (np.log(value * np.sqrt(2 / np.pi)) - np.log(beta) / (m // 2)) / u

    loc = minimize_scalar(objective, bounds=(-6, 5), method="bounded")
    assert loc.success and -5.9 < loc.x < 4.9
    q = -min(objective(round(loc.x, 2) + 0.01 * j) for j in range(-2, 3))
    assert 0 < q < 1
    z = np.log(2 / beta) / m
    return (np.sqrt(z) + z) / np.sqrt(q)


def estimate(y):
    delta = np.diff(y.reshape(y.shape[0], -1, 2, y.shape[-1]), axis=2)[:, :, 0, :]
    return y.mean(1), np.sqrt(np.mean(delta**2, axis=1)) * scale(*y.shape[1:])


def validate(df, key, start, lower, upper):
    rows = df[key].iloc[start : start + len(lower)]
    np.testing.assert_array_equal(rows.draw, np.arange(start, start + len(lower)))
    np.testing.assert_allclose(rows.lower, lower, rtol=2e-10, atol=2e-10)
    np.testing.assert_allclose(rows.upper, upper, rtol=2e-10, atol=2e-10)
    np.testing.assert_array_equal(rows.hit, (lower <= rows.truth) & (rows.truth <= upper))
    np.testing.assert_array_equal(rows["empty"], lower > upper)


def direct(x):
    """Enumerate all translated square sums with a periodic summed-area table."""
    a = np.pad(x, ((0, 0), (0, 0), (0, 5), (0, 5)), mode="wrap")
    sat = np.pad(a.cumsum(-1).cumsum(-2), ((0, 0), (0, 0), (1, 0), (1, 0)))

    def q(b):
        sums = (
            sat[:, :, b : b + 12, b : b + 12]
            - sat[:, :, :12, b : b + 12]
            - sat[:, :, b : b + 12, :12]
            + sat[:, :, :12, :12]
        )
        return np.var(sums, axis=(-1, -2)) / (b * b)

    q2 = q(2)
    return np.stack(
        [(q(1) - 8 * q2 + 9 * q(3)) * 72 / 119, (q2 - 8 * q(4) + 9 * q(6)) * 72 / 44], axis=2
    )


def grid(out):
    df = dict(tuple(pd.read_csv(out / "grid_draws.csv.gz").groupby(["scenario", "method"])))
    rng = np.random.default_rng(260326)

    # Advance to the same part of the stream with the original call shapes.
    def sample(m):
        return rng.standard_normal((20, m, 12, 12)) / np.sqrt(2) + rng.standard_normal(
            (20, m, 1, 1)
        ) / np.sqrt(96)

    for _ in range(100):
        sample(128)
        sample(128)
        rng.standard_normal((20, 128, 6, 6))
    for start in range(0, 2000, 20):
        x, y = sample(512), sample(512)
        effect = rng.standard_normal((20, 512, 6, 6))
        w = x.mean(axis=(-2, -1)) ** 2 * 144
        archive = (
            w.sum(1) / (2 * gammaincinv(256, 0.975)),
            w.sum(1) / (2 * gammaincinv(256, 0.025)),
        )
        a, ra = estimate(w[:, :, None] - direct(x))
        unchanged = estimate(direct(y))
        shifted = estimate(direct(y + np.kron(effect, np.ones((2, 2)))))
        for scenario, (t, rt), bias in [
            ("stable", unchanged, 0),
            ("tiles", shifted, 0),
            ("common_zero", unchanged, 0),
            ("common_three", unchanged, 3),
        ]:
            validate(df, (scenario, "archive"), start, *archive)
            lower = np.maximum(0, (a - ra + t - rt - bias).max(1))
            upper = (a + ra + t + rt + bias).min(1)
            validate(df, (scenario, "signed"), start, lower, upper)
    print("PASS 16,000 grid intervals via direct moving sums", flush=True)


def irregular(out):
    xy = pd.read_csv(out / "states.csv")[["x", "y"]].to_numpy()
    dist = np.abs(xy[None, :, :] - xy[:, None, :])
    u, v = dist.max(axis=2), dist.min(axis=2)
    n = len(xy)
    cov = (np.eye(n) + np.exp(-dist.sum(axis=2) / 900)) / 2
    root = np.linalg.cholesky(cov)
    widths = np.array([50, 100, 200, 400, 800, 1600])
    den = (12000**2 - 25 * widths**2) / 12000**2

    def flat(s):
        x, y = u / s, v / s
        return np.select(
            [x <= 1, x <= 2, x <= 3],
            [1.0, 1 + (x - 1) * (1 - y) / 2, (3 - x) * (3 - y) / 2],
            0.0,
        )

    g = np.stack([(1 + (flat(s) - 1) / d) / n for s, d in zip(widths, den)])

    def totals(x):
        return np.einsum("bmi,sij,bmj->bms", x, g, x, optimize=True)

    # Invert both branches of the Chernoff equation using the Lambert W function.
    rhs = np.exp(-1 - 2 * np.log(4 * n * (n - 1) / 0.05) / 96)
    low, high = (-lambertw(-rhs, branch).real for branch in [0, -1])
    i, j = np.triu_indices(n, 1)
    rng = np.random.default_rng(26122603)
    df = dict(tuple(pd.read_csv(out / "irregular_draws.csv.gz").groupby("method")))
    for start in range(0, 1500, 25):
        x = rng.standard_normal((25, 96, n)) @ root.T
        y = rng.standard_normal((25, 512, n)) @ root.T
        a, ra = estimate(x.sum(2)[:, :, None] ** 2 / n - totals(x))
        t, rt = estimate(totals(y))
        # Work from squared sums and differences of the raw observations.
        plus = np.mean((x[:, :, i] + x[:, :, j]) ** 2, axis=1)
        minus = np.mean((x[:, :, i] - x[:, :, j]) ** 2, axis=1)
        bound = (
            np.maximum(np.abs(plus / high - minus / low), np.abs(plus / low - minus / high)) / 4
        )
        upper = np.stack([2 * bound[:, u[i, j] > s].sum(1) / n for s in widths], axis=1)
        # With zero drift the row-wise sums decrease, so no running minimum is needed.
        assert (np.diff(upper, axis=1) <= 1e-10).all()
        np.testing.assert_allclose(
            df["absolute"].bound1600.iloc[start : start + 25], upper[:, -1], rtol=1e-10
        )
        for label, mean, r in [
            ("signed", a + t, ra + rt),
            ("absolute", t, rt + upper / den),
            ("omit_archive_radius", a + t, rt),
        ]:
            validate(df, label, start, np.maximum(0, (mean - r).max(1)), (mean + r).min(1))
    print(
        "PASS 4,500 state intervals via piecewise weights and raw pair differences", flush=True
    )


def run(out):
    irregular(out)
    grid(out)
