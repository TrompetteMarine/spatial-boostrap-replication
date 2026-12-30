"""Reconstruct every sector interval using pairwise contrasts and gamma inversion."""

import csv
import math
from pathlib import Path
from statistics import fmean, stdev

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammainc

from src.sectors import endpoints

OUT = Path(__file__).resolve().parents[1] / "results"


def contrasts(y):
    # All 28 pairwise differences. Their squared sum is 8 times the centered sum.
    total = np.zeros(y.shape[:-1])
    for i in range(8):
        for j in range(i):
            total += np.square(y[..., i] - y[..., j])
    return total / 56


def raw_replay():
    rng = np.random.Generator(np.random.PCG64(271828))
    means = np.empty((5, 2000))
    for start in range(0, 2000, 25):
        draws = rng.standard_normal(25 * 2 * 512 * 9).reshape(25, 2, 512, 9)
        za, zt = draws[:, 0, :, :8], draws[:, 1, :, :8]
        la, lt = draws[:, 0, :, 8], draws[:, 1, :, 8]
        wa = np.square(za.sum(-1) / math.sqrt(8) + la)
        ta = contrasts(za + (la / math.sqrt(8))[..., None])
        stable = contrasts(zt + (lt / math.sqrt(8))[..., None])
        sector = contrasts(math.sqrt(3) * zt + (lt / math.sqrt(8))[..., None])
        common = contrasts(zt + (lt * math.sqrt(3 / 8))[..., None])
        np.testing.assert_allclose(common, stable, rtol=2e-13, atol=1e-14)
        np.testing.assert_allclose(sector, 3 * stable, rtol=2e-13, atol=1e-14)
        for k, field in enumerate([wa, ta, stable, sector, common]):
            means[k, start : start + 25] = field.mean(axis=1)
    np.testing.assert_allclose(means.mean(axis=1), [2, 1, 1, 3, 1], atol=0.01, rtol=0)
    return means


def independent_limits(values, df, marginal):
    def invert(p):
        return brentq(lambda x: gammainc(df / 2, x / 2) - p, 0, 4 * df)

    p = (1 - marginal) / 2
    return np.stack((values * (df / invert(1 - p)), values * (df / invert(p))))


def reconstruction():
    w, a, stable, sector, common = raw_replay()
    archive = independent_limits(w, 512, 0.95)
    level = math.exp(math.log(0.95) / 3)
    base = independent_limits(w, 512, level) - independent_limits(a, 3584, level)[::-1]
    cases = [
        ("stable", 1, 1, 0, stable),
        ("sector", 3, 1, 0, sector),
        ("common", 1, 3, 0, common),
        ("common", 1, 3, 2, common),
    ]
    for name, v, u, b, t in cases:
        interval = base + independent_limits(t, 3584, level) + np.array([[-b], [b]])
        np.clip(interval[0], 0, None, out=interval[0])
        yield name, v, u, b, "archive", *archive
        yield name, v, u, b, "corrected", *interval


def check(out=OUT):
    with (Path(out) / "sectors.csv").open(newline="", encoding="utf-8") as file:
        rows = list(csv.DictReader(file))
    assert len(rows) == 8
    for row, expected, actual in zip(rows, reconstruction(), endpoints(), strict=True):
        name, v, u, b, method, lo, hi = expected
        assert actual[:5] == expected[:5]
        np.testing.assert_allclose(actual[5:], (lo, hi), rtol=1e-11, atol=1e-12)
        truth = v + u
        covered = (lo <= truth) & (hi >= truth)
        np.testing.assert_array_equal(covered, (actual[5] <= truth) & (actual[6] >= truth))
        lengths = [max(0.0, float(y - x)) for x, y in zip(lo, hi, strict=True)]
        hits = int(covered.sum())
        assert (row["scenario"], row["method"]) == (name, method)
        integer_fields = ("v", "u", "drift_bound", "truth", "trials", "hits", "empty")
        assert [int(row[k]) for k in integer_fields] == [
            v,
            u,
            b,
            truth,
            2000,
            hits,
            int((lo > hi).sum()),
        ]
        np.testing.assert_allclose(
            [float(row["coverage_pct"]), float(row["mcse_coverage_pp"])],
            [hits / 20, math.sqrt(hits * (2000 - hits) / 2000) / 20],
            rtol=0,
            atol=5.01e-7,
        )
        np.testing.assert_allclose(
            [float(row["mean_length"]), float(row["mcse_length"])],
            [fmean(lengths), stdev(lengths) / math.sqrt(2000)],
            rtol=0,
            atol=5.01e-10,
        )
    print("PASS sectors for 16,000 interval comparisons and eight summary checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    check()
