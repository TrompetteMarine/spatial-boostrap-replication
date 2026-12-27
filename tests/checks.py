"""Fast checks of the mathematical identities and their printed consequences."""

from fractions import Fraction
from math import comb, sqrt

import numpy as np
import pandas as pd
from scipy.integrate import quad

from methods import envelope, lower_factor, paired, roots, triple
from simulate import spectrum, grid_summary


def four_widths():
    """Exact integration by counting all integer origins on an irregular subgrid."""
    H = 36
    points = [(0, 0), (3, 0), (9, 2), (27, 21), (33, 33)]
    field = [2, -1, 3, 7, -4]
    n = len(points)
    d = {
        max(min(abs(u - v), H - abs(u - v)) for u, v in zip(x, y))
        for x in points
        for y in points
    }
    assert {3, 6} <= d and not d.intersection({4, 5})

    def scaled(b):
        sums = [
            sum(z for (x, y), z in zip(points, field) if (x - i) % H < b and (y - j) % H < b)
            for i in range(H)
            for j in range(H)
        ]
        avg = Fraction(sum(sums), H**2)
        return sum((s - avg) ** 2 for s in sums) / n

    f = list(map(scaled, range(3, 7)))
    coeff = Fraction(H**2, 6 * sum(range(3, 7)))

    def invert(x):
        return coeff * (x[0] - 3 * x[1] + 3 * x[2] - x[3])

    w = Fraction(sum(field) ** 2, n)
    assert invert(f) == w
    delta = Fraction(1, 1000)
    assert (
        invert([value + (-1) ** j * delta for j, value in enumerate(f)]) - w
        == 8 * delta * coeff
    )
    # The next set of widths straddles the distance 3 and breaks the identity.
    other = list(map(scaled, range(2, 6)))
    assert invert(other) * Fraction(sum(range(3, 7)), sum(range(2, 6))) != w


def quadratic_checks():
    weights = spectrum()
    rng = np.random.default_rng(42)
    x = rng.normal(size=(4, 1, 12, 12))
    np.testing.assert_allclose(
        grid_summary(x, weights), grid_summary(x + 7, weights), atol=2e-13
    )
    basis = np.eye(36).reshape(-1, 1, 6, 6).repeat(2, 2).repeat(2, 3)
    np.testing.assert_allclose(grid_summary(basis, weights).sum((0, 1)), 4.0, atol=1e-12)

    # Matrix extension, including signed cross-channel entries.
    xy = rng.uniform(0, 40, size=(12, 2))
    uv = np.abs(xy[:, None, :] - xy[None, :, :])
    u, v = uv[:, :, 0], uv[:, :, 1]
    d = np.maximum(u, v)
    for s in (1, 10, 20):
        den = 1 - 25 * (s / 120) ** 2
        g = triple(u, v, s, 120)
        np.testing.assert_allclose(g[d <= s], 1, atol=2e-14)
        z = rng.normal(size=(23, len(xy), 4))
        blocks = np.einsum("mil,mjk->ijlk", z, z) / len(z)
        tail = np.linalg.norm(blocks[d > s], ord=2, axis=(1, 2)).sum() / len(xy)
        err = np.mean([a.T @ (1 - g) @ a for a in z], axis=0) / len(xy)
        assert np.linalg.norm(err, 2) <= tail / den + 1e-12
    # Boundary cases of the sign mixture in the proof of Theorem 1.
    for p in (1, 2, 5, 20, 80):
        for d in (1, 10, 200):
            theta = min(0.5, sqrt(0.15 * p / d))
            second = sum(
                (comb(p, j) / 2**p) * (1 - theta**2 * (1 - 2 * j / p) ** 2) ** (-d / 2)
                for j in range(p + 1)
            )
            assert 1 <= second <= (1 - 2 * d * theta**2 / p) ** (-0.5) + 1e-12


def calibration():
    for m, n in [(2, 1), (3, 1), (96, 6), (512, 6), (512, 2)]:
        k, beta = m // 2, 0.05 / (4 * n)
        q, u = lower_factor(k, beta)
        value = quad(
            lambda z: np.sqrt(2 / np.pi) * np.exp(-z * z / 2) / np.sqrt(1 + 2 * u * z * z),
            0,
            np.inf,
            epsabs=1e-14,
            epsrel=1e-12,
        )[0]
        np.testing.assert_allclose(
            k * (np.log(value) + u * q), np.log(beta), atol=2e-9, rtol=0.0
        )
    assert np.all(paired(np.zeros((2, 5, 3)))[1] == 0.0)
    x = np.random.default_rng(42).normal(size=(32, 8))
    x[:, 2] = -x[:, 3]
    distance = np.abs(np.subtract.outer(np.arange(8), np.arange(8)))
    widths = [1, 2, 5, 7]
    budget = [0.4, 2.0, 0.1, 0.0]
    a, b = roots(32, 8)
    slow = []
    for s, delta in zip(widths, budget):
        total = 0.0
        for i, j in zip(*np.where(distance > s)):
            p = np.mean((x[:, i] + x[:, j]) ** 2)
            v = np.mean((x[:, i] - x[:, j]) ** 2)
            total += max(abs(p / b - v / a), abs(p / a - v / b)) / 4
        slow.append(total / 8 + delta)
    np.testing.assert_allclose(
        envelope(x, distance, widths, budget), np.minimum.accumulate(slow)
    )


def published(out):
    table = pd.read_csv(out / "simulations.csv").set_index(["scenario", "method"])
    assert len(table) == 11 and table.index.is_unique
    for name in ["grid", "irregular"]:
        data = pd.read_csv(out / f"{name}_draws.csv.gz")
        assert len(data) == (16000 if name == "grid" else 4500)
        np.testing.assert_array_equal(
            data.hit, (data.lower <= data.truth) & (data.truth <= data.upper)
        )
        np.testing.assert_array_equal(data["empty"], data.lower > data.upper)
        np.testing.assert_allclose(
            data.length, np.maximum(0, data.upper - data.lower), atol=2e-10
        )
        for key, cell in data.groupby(["scenario", "method"]):
            row = table.loc[key]
            assert len(cell) == row.runs and set(cell.draw) == set(range(len(cell)))
            assert cell.hit.sum() == row.hits and cell["empty"].sum() == row["empty"]
            np.testing.assert_allclose(
                [
                    cell.truth.min(),
                    cell.truth.max(),
                    cell.hit.mean(),
                    cell.length.mean(),
                    cell.length.sem(),
                ],
                [row.truth, row.truth, row.coverage, row.length, row.se_length],
                rtol=5e-9,
            )
    for case, truth, archive, signed, length in [
        ("stable", 2, 1915, 2000, 1.40),
        ("tiles", 6, 0, 2000, 2.36),
        ("common_zero", 5, 0, 0, 1.40),
        ("common_three", 5, 0, 2000, 5.70),
    ]:
        a, t = table.loc[(case, "archive")], table.loc[(case, "signed")]
        assert a.truth == t.truth == truth and a.hits == archive and t.hits == signed
        assert (
            a.runs == t.runs == 2000
            and round(a.length, 2) == 0.49
            and round(t.length, 2) == length
        )
    p = 1915 / 2000
    assert (
        round(100 * sqrt(p * (1 - p) / 2000), 2) == 0.45
        and round(100 * (1 - 0.05 ** (1 / 2000)), 2) == 0.15
    )
    a, t = table.loc[("state_decay", "absolute")], table.loc[("state_decay", "signed")]
    omit = table.loc[("state_decay", "omit_archive_radius")]
    assert (
        a.runs == t.runs == omit.runs == 1500 and a.hits == t.hits == 1500 and omit.hits == 147
    )
    assert (round(a.length, 2), round(t.length, 2)) == (40.51, 5.70)
    assert (round(a.se_length, 2), round(t.se_length, 2)) == (0.03, 0.01)
    assert round(data.bound1600.mean(), 2) == 18.27 and round(data.tail1600.mean(), 3) == 0.403
    history = pd.read_csv(out / "historical.csv").set_index(["panel", "sample"])
    for name, sub, raw, corrected in [
        ("Temperature", "all", 1.39, 2.08),
        ("Unemployment", "all", 6.32, 2.24),
        ("Unemployment", "exclude_2020", 5.62, 1.90),
    ]:
        row = history.loc[(name, sub)]
        assert (round(row.raw_pct, 2), round(row.corrected_pct, 2)) == (raw, corrected)
    assert round(history.loc[("Unemployment", "all")].share_2020_pct, 1) == 99.4


def run(out):
    four_widths()
    quadratic_checks()
    calibration()
    published(out)
    print(
        "PASS exact recovery, matrix checks, interval calibration and published results",
        flush=True,
    )
