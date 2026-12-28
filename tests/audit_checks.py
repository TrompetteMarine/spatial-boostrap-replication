"""Checks for the new audit experiments, geometric bounds and printed numbers."""

from fractions import Fraction as F
from math import comb

import numpy as np
import pandas as pd
from bls_certificate import check as certify_bls
from scipy.stats import chi2


def empty_factor(path, sites, limit):
    """Integrate the origin rectangles by an exact sweep over the archived decimals."""
    xy = pd.read_csv(path, dtype=str)
    p = [(F(x), F(y)) for x, y in zip(xy.x, xy.y, strict=True)]
    assert len(set(p)) == len(p) == sites
    b, h = 4800, 12000
    assert all(max(v) - min(v) + b < h for v in zip(*p))
    # Vertical cut intervals. All covered y-intervals have the same height b.
    edges = sorted({t for x, y in p for t in (x - b, x)})
    # Keep the active y endpoints in sorted order with multiplicities.
    from bisect import insort

    events = {x: [] for x in edges}
    for x, y in p:
        events[x - b].append((y, True))
        events[x].append((y, False))
    area, active = 0, []
    prev = edges[0]
    for x in edges:
        if active:
            height = b + sum(min(b, y - z) for z, y in zip(active, active[1:]))
            area += height * (x - prev)
        for y, start in events[x]:
            if start:
                insort(active, y)
            else:
                active.remove(y)
        prev = x
    assert not active and 0 < area < h * h
    empty = 1 - area / (h * h)
    factor = (1 - empty) / (empty * F(b * b, h * h))
    assert F(limit) - F(1, 1000) < factor <= F(limit)
    print(path.name, "empty fraction", float(empty), "factor", float(factor))


def run(out):
    certify_bls(out.parent / "data")
    empty_factor(out / "network.csv", 1092, "5.555")
    empty_factor(out / "states.csv", 48, "4.443")
    f, p, m, d, b = [
        pd.read_csv(out / f"audit_{name}.csv")
        for name in ("fixed", "priority", "models", "drift", "blocks")
    ]
    assert [len(x) for x in (f, p, m, d, b)] == [44, 351, 88, 88, 29]

    def close(x, y):
        np.testing.assert_allclose(x, y, rtol=2e-8, atol=2e-9)

    assert not f.duplicated(["panel", "k"]).any()
    assert not p.duplicated(["panel", "k"]).any()
    assert (f.runs == 100000).all() and (m.runs == 100000).all() and (d.runs == 4000).all()
    for x in (m, d):
        assert not x.duplicated(["panel", "k", "law"]).any()
        assert set(x.law) == {"gaussian", "empirical"}
        assert len(x.merge(f, on=["panel", "k", "n"])) == 88
    ratios = f.k * (1 / chi2.ppf(0.025, f.k) - 1 / chi2.ppf(0.975, f.k))
    close(f.pivot_ratio, ratios)
    for x in [m, f]:
        close(x.coverage, x.hits / x.runs)
        close(x.relative_length, x.mean_length / x.theta)
        close(x.se_coverage, np.sqrt(x.coverage * (1 - x.coverage) / x.runs))
        # Analytic common expected length. Account for pointwise MC noise.
        pred = x.k * (1 / chi2.ppf(0.025, x.k) - 1 / chi2.ppf(0.975, x.k)) * x.theta
        assert (abs(x.mean_length - pred) <= 7 * x.se_length + 1e-6).all()
        assert ((x.lo_length <= x.median_length) & (x.median_length <= x.hi_length)).all()
    gaussian = m[(m.law == "gaussian") & (m.k == 48)].set_index("panel")
    assert gaussian.loc[["NOAA", "BLS"], "hits"].tolist() == [95041, 94968]
    assert m[m.law == "gaussian"].coverage.between(0.946, 0.954).all()
    assert ((d.upper_hits >= d.joint_hits) & (d.upper_hits <= d.runs)).all()
    assert (d.mean_recycled_length >= d.mean_pivot_length).all()
    # CSVs carry eleven significant digits. The one-field limits can exceed 10^6.
    assert (d.mean_excess >= d.mean_upper - d.drift - 2e-10 * d.mean_upper).all()
    assert (d[d.law == "gaussian"].joint_hits / 4000 > 0.95).all()
    close(abs(d.theta - d.z), d.drift)
    close(abs(f.theta - f.z), f.drift)
    rows = f.merge(p, on=["panel", "k"], suffixes=("", "_priority"))
    for name in ["lower", "upper", "length"]:
        close(rows["priority_" + name], rows[name])
    assert (f.drift_hits >= f.hits).all()
    for name, n, k10, hits in [
        ("NOAA", 120, 83, [94950, 96354, 98511, 99985]),
        ("BLS", 120, 3, [11518, 4, 0, 79815]),
        ("BLS_ex2020", 108, 54, [74434, 79383, 88139, 99622]),
    ]:
        r = f[f.panel == name].set_index("k")
        assert r.loc[[12, 24, 48, 96], "hits"].tolist() == hits
        assert r.loc[n, "hits"] == 100000
        target = r.iloc[0].theta
        c = p[p.panel == name].sort_values("k")
        assert np.array_equal(c.k.values, np.arange(n + 1))
        assert c.added.is_unique
        assert c.lower.is_monotonic_increasing and c.upper.is_monotonic_decreasing
        assert (c.lower <= target + 1e-7).all() and (c.upper >= target - 1e-7).all()
        assert c[c.length <= 0.1 * c.lower].k.min() == k10
        assert (c.length <= c.uniform_mean_length + 1e-8).all()
        close(c.relative_length, c.length / target)
        close(c.length, c.upper - c.lower)
        dd = b[b.panel == name]
        assert dd.subsets.tolist() == [comb(n // 12, r) for r in range(1, n // 12 + 1)]
        close(dd.hits / dd.subsets, dd.coverage)
        close(dd.relative_length, r.loc[dd.k, "pivot_ratio"])
    assert (f[(f.panel == "BLS") & f.k.between(26, 80)].hits == 0).all()
    from pathlib import Path
    from shutil import copyfile
    from tempfile import TemporaryDirectory

    import audit_figure

    with TemporaryDirectory() as work:
        for name in ("audit_models.csv", "audit_fixed.csv"):
            copyfile(out / name, Path(work) / name)
        audit_figure.run(Path(work))
        assert (Path(work) / "audit.svg").read_bytes() == (out / "audit.svg").read_bytes()
    print("PASS audit designs, analytical lengths, hit counts and finite-panel brackets.")
