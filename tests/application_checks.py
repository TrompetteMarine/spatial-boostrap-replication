"""Exact calendar, law, extrapolation and survey checks, independent of the generators."""

import csv
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from statistics import mean, pvariance

ROOT = Path(__file__).resolve().parents[1]


def rows(p):
    with p.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def seasonal(out):
    table = {int(r["days"]): F(r["variance"]) for r in rows(ROOT / "data/boulder.csv")}
    x = {
        int(r["day"]): F(r["amplitude"]) for r in rows(ROOT / "tests/fixtures/boulder_contrast.csv")
    }
    assert len(x) == 150 and sorted(table) == list(range(1, 31))
    assert sum(x[t] for t in range(1, 91)) == sum(x[t] for t in range(121, 181)) == F(".28")
    base = [F(".044")] * 180 + [F(".006")] * 184 + [F(".032")]
    expected = None
    for sign in [-1, 1]:
        a = [x.get(t, 0) * (sign if t > 90 else 1) for t in range(1, 366)]
        panel = [[v + u * z for v, z in zip(base, a, strict=True)] for u in (0, 1, 1, -1, -1, 0)]
        assert all(0 < y < F(".088") for row in panel for y in row)
        totals = list(map(sum, panel[1:5]))
        assert mean(totals) == F("9.056") and pvariance(totals) == (F(".3136") if sign == 1 else 0)
        # Work with actual partial calendars. All intermediate endpoints give
        # the same result because every nonconstant block ends by day 209.
        for nov, aug in product([305, 334], [213, 243]):
            periods = [(1, 365)] * 4
            periods = [(nov, 365), *periods, (1, aug)]
            release = []
            for b in table:
                variance = F(0)
                for start in range(1, 366, b):
                    end = min(start + b - 1, 365)
                    samples = [
                        sum(row[start - 1 : end])
                        for row, (lo, hi) in zip(panel, periods, strict=True)
                        if lo <= start and end <= hi
                    ]
                    assert 4 <= len(samples) <= 5
                    if min(samples) != max(samples):
                        assert len(samples) == 5 and end <= 209
                    variance += pvariance(samples)
                release.append(variance)
            if expected is None:
                expected = release
            assert release == expected
    results = rows(out / "boulder.csv")
    assert len(results) == 30
    for b, (z, r) in enumerate(zip(expected, results, strict=True), 1):
        err = abs(z - table[b])
        upper = F(5, 4) * ((364 + b) // b) * (table[b] + F(1, 20000))
        assert err < F("0.000000018") and F(r["printed"]) == table[b] and int(r["days"]) == b
        assert F(r["upper_four_year_dispersion"]) == upper and int(r["blocks"]) == ((364 + b) // b)
        assert abs(F(r["both_witnesses"]) - z) < F(1, 10**16) and abs(
            F(r["abs_residual"]) - err
        ) < F(1, 10**16)
    assert min(F(r["upper_four_year_dispersion"]) for r in results) == F("2.1831875")
    # Verify both seasonal laws for each choice of the five active year multipliers.
    prob = {-1: F(2, 5), 0: F(1, 5), 1: F(2, 5)}
    coefs = []
    for sign in (1, -1):
        signed = {t: (z if t <= 90 else sign * z) for t, z in x.items()}
        assert sum(p * (u * sum(signed.values())) ** 2 for u, p in prob.items()) == (
            F(".25088") if sign == 1 else 0
        )
        coefs.append(
            [
                sum(
                    sum(z for t, z in signed.items() if (t - 1) // b == j) ** 2
                    for j in range((364 + b) // b)
                )
                for b in table
            ]
        )
    assert coefs[0] == coefs[1]
    mass = total = F(0)
    for u in product(prob, repeat=5):
        weight = prod(prob[t] for t in u)
        total += weight
        var = pvariance(u)
        if all(
            abs(var * c - v) < F(1, 20000) for c, v in zip(coefs[0], table.values(), strict=True)
        ):
            mass += weight
    assert total == 1 and mass == F(".1536")
    print(
        "PASS 30 Boulder variances, 4 partial calendars, both witnesses and all 243 multiplier outcomes"
    )
    return table


def fits(out, v):
    """Solve the small normal equations exactly to check the floating-point SVD."""
    table = rows(out / "boulder_fits.csv")
    assert len(table) == 8
    for r in table:
        days = (
            list(range(10, 31))
            if r["widths"] == "10-30"
            else list(map(int, r["widths"].split("+")))
        )
        x = [F(365, b) - 1 for b in days]
        n = int(r["degree"]) + 1
        a = [[sum(t ** (i + j) for t in x) for j in range(n)] + [F(i == 0)] for i in range(n)]
        for i in range(n):
            a[i] = [z / a[i][i] for z in a[i]]
            for j in range(n):
                if j != i:
                    a[j] = [z - a[j][i] * p for z, p in zip(a[j], a[i], strict=True)]
        w = [F(5, 4) * sum(a[i][-1] * t**i for i in range(n)) for t in x]
        assert sum(w) == F(5, 4)
        assert abs(sum(v[b] * z for b, z in zip(days, w, strict=True)) - F(r["estimate"])) <= F(
            1, 2 * 10**10
        )
        assert abs(sum(map(abs, w)) / 20000 - F(r["rounding_bound"])) <= F(1, 2 * 10**10)
    print("PASS 8 seasonal fit and rounding calculations")


def survey(out):
    data = rows(ROOT / "data/lfs_july.csv")
    assert len(data) == 90
    actual = rows(out / "lfs_holdout.csv")
    stats = rows(out / "lfs_summary.csv")
    assert len(actual) == 45 and len(stats) == 10
    groups = {}
    for r in data:
        areas = list(r)[3:]
        assert len(areas) == 11 and areas[0] == "CA"
        y = F(r["CA"]) ** 2
        t = sum(F(r[g]) ** 2 for g in areas[1:])
        key = (r["outcome"], r["measure"])
        groups.setdefault(key, {})[r["date"]] = (y, t)
    assert len(groups) == 9
    errors = {}
    for k, series in groups.items():
        dates = sorted(series)
        assert dates == [f"{i}-07" for i in range(2016, 2026)]
        a = mean(series[i][0] for i in dates[:5])
        c = a - mean(series[i][1] for i in dates[:5])
        for date in dates[5:]:
            y, t = series[date]
            (row,) = [r for r in actual if (r["outcome"], r["measure"], r["date"]) == (*k, date)]
            assert F(row["target"]) == y and F(row["correction"]) == c
            for field, z in zip(("raw", "archive", "corrected"), (t, a, t + c), strict=True):
                err = 100 * abs(z / y - 1)
                assert F(row[field]) == z and abs(F(row[field + "_ape"]) - err) < F(1, 10**9)
                errors.setdefault((*k, field), []).append(err)
                errors.setdefault(("all", "all", field), []).append(err)
    assert len({(r["outcome"], r["measure"]) for r in stats}) == 10
    for r in stats:
        for field in ("raw", "archive", "corrected"):
            e = errors[r["outcome"], r["measure"], field]
            assert abs(F(r[field + "_ape"]) - mean(e)) < F(1, 10**9)
    assert sum(mean(errors[*k, "corrected"]) < mean(errors[*k, "raw"]) for k in groups) == 4
    assert [
        round(float(mean(errors["all", "all", k])), 2) for k in ["raw", "archive", "corrected"]
    ] == [1.42, 16.14, 1.50]
    print("PASS 990 Canadian standard errors and all 45 held-out release comparisons")


def run(out):
    fits(out, seasonal(out))
    survey(out)
