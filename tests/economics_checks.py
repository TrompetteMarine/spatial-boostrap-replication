"""Independent checks for archived CPI area statistics and wage releases."""

import csv
from collections import defaultdict
from decimal import Decimal as D
from pathlib import Path
from statistics import mean, median

import numpy as np

DATA = Path(__file__).resolve().parents[1] / "data"


def read(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def cpi(out):
    a = read(DATA / "cpi.csv")
    assert [r["month"] for r in a] == [
        f"{y}-{m:02}" for y in range(2005, 2008) for m in range(1, 13)
    ]
    for k, target in zip(
        ["bootstrap_se", "regular_se", "jackknife_se"], [0.144, 0.125, 0.147], strict=True
    ):
        assert round(mean(float(i[k]) for i in a), 3) == target
    for j, s in enumerate([0.10, 0.16, 0.11]):
        assert round(median([float(x["regular_se"]) for x in a[12 * j : 12 * j + 12]]), 2) == s
    # Totals printed on p. 4, every May and November.
    for i, x in zip(
        range(4, 36, 6), [0.09601, 0.11839, 0.19046, 0.14601, 0.13394, 0.10679], strict=True
    ):
        assert abs(float(a[i]["regular_se"]) - x) < 0.0001
    for t in range(12, 36):
        assert a[t]["cpi_u_lag12"] == a[t - 12]["cpi_u"]
    by_month = {r["month"]: r for r in a}
    rows = read(out / "cpi_holdout.csv")
    groups = defaultdict(list)
    assert len(rows) == 36 and len({(i["month"], i["archive_start"]) for i in rows}) == 36
    for t in rows:
        key = (t["archive_start"], t["month"][:4])
        z = by_month[t["month"]]
        train = [i for i in a if key[0] <= i["month"][:4] < key[1]]
        target = D(z["regular_se"]) ** 2
        area = D(z["bootstrap_se"]) ** 2
        hist = mean(D(r["regular_se"]) ** 2 for r in train)
        delta = hist - mean(D(r["bootstrap_se"]) ** 2 for r in train)
        inflation = 100 * (D(z["cpi_u"]) / D(z["cpi_u_lag12"]) - 1)
        for k, x in zip(
            list(t)[2:], [inflation, inflation**2, target, area, area + delta, hist], strict=True
        ):
            assert abs(D(t[k]) - x) <= D("5.1e-11")
        groups[key].append(t)
    summary = read(out / "cpi_errors.csv")
    assert len(summary) == 9 and set(groups) == {
        ("2005", "2006"),
        ("2005", "2007"),
        ("2006", "2007"),
    }
    for t in summary:
        values = groups[t["archive_start"], t["test_year"]]
        errors = [D(i[t["method"]]) - D(i["regular_variance"]) for i in values]
        assert len(values) == 12
        for k, x in zip(
            ["mae", "mean_error", "rmse"],
            [mean(map(abs, errors)), mean(errors), mean(e * e for e in errors).sqrt()],
            strict=True,
        ):
            assert abs(D(t[k]) - x) < D("2e-10")
    # A shift acts on every realized area selection, including repeats.
    den = np.arange(1.0, 39.0)
    num = den * (1 + np.arange(38) / 1000)
    sel = np.random.default_rng(38).integers(38, size=(4000, 38))

    def ratio(y):
        return 100 * (y[sel].sum(axis=1) / den[sel].sum(axis=1) - 1)

    np.testing.assert_allclose(ratio(num + 0.01 * den) - ratio(num), 1, atol=2e-13, rtol=0)
    print("PASS 36 CPI observations, six printed anchors, three archive splits and shift identity")


def wages(out):
    rows = read(out / "wages.csv")
    assert len(rows) == 84 and len({tuple(x.values())[:4] for x in rows}) == 84
    observed = {}
    swapped = 0
    totals = defaultdict(lambda: np.zeros(2, dtype=int))
    for group in ("men", "women"):
        ref = read(DATA / f"cfm_{group}_reference.csv")
        assert len(ref) == 961
        grid = read(DATA / f"cfm_{group}_grid.csv")
        assert len(grid) == (470 if group == "men" else 465)
        assert np.all(np.diff([float(r["log_wage"]) for r in grid]) > 0)
        for year in ["1979", "1988"]:
            source = read(DATA / f"cfm_{group}_{year}.csv")
            assert len(source) == len(grid)
            truth = np.array([int(t["rank" + year]) for t in ref])
            assert min(truth) >= 1 and max(truth) <= len(grid) and min(np.diff(truth)) >= 0
            # Recompute all first crossings over integers. Local numerator
            # weights 16, -75, 108, -49 times the common factor below.
            for row in rows:
                if row["year"] != year or row["group"] != group:
                    continue
                method = row["design"]
                d = int(row["decimals"])
                unit = 10 ** (16 - d)

                def q(z, w):
                    return (int(z[f"q{w}"]) + unit // 2) // unit

                if method == "local":
                    coeff = {32: 16, 40: -75, 48: 108, 56: -49}
                    num, den = 50400**2 * 64, 6 * 8**3 * 176
                else:
                    s = 8400 if method == "wide" else 4200
                    coeff = {s: 1, s * 2: -8, s * 3: 9}
                    num, den = (18, 11) if s == 8400 else (72, 119)
                a = [num * sum(v * q(z, k) for k, v in coeff.items()) for z in source]
                upper = np.maximum.accumulate(np.array(a, dtype=object))
                threshold = np.array([i * i * 10**d * den for i in range(20, 981)], dtype=object)

                def rank(offset):
                    return (
                        np.searchsorted(upper * 2 * unit * 10**6 + offset, threshold * 2 * unit) + 1
                    )

                r = rank(0)
                assert int(row["matched"]) == sum(r == truth)
                if d == 8:
                    observed[group, year, method] = [D(grid[j - 1]["log_wage"]) for j in r]
                    observed[group, year, "cfm"] = [D(grid[j - 1]["log_wage"]) for j in truth]
                if method == "wide" and d == 16:
                    other = "1979" if year == "1988" else "1988"
                    swapped += sum(r == np.array([int(t["rank" + other]) for t in ref]))
                assert int(row["no_crossing"]) == sum(r > len(grid))
                e = num * sum(map(abs, coeff.values())) * 10**6 * (unit + 1 if d < 16 else 1)
                ok = (rank(e) == rank(-e)) & (r <= len(grid))
                assert int(row["certified"]) == (ok.sum() if method != "intermediate" else 0)
                totals[method, d] += [int(row["matched"]), int(row["certified"])]
    for k, target in [
        (("local", 16), (3844, 3844)),
        (("local", 8), (2, 0)),
        (("wide", 8), (3844, 3843)),
        (("wide", 10), (3844, 3844)),
        (("intermediate", 16), (2865, 0)),
    ]:
        assert tuple(totals[k]) == target
    assert swapped == 10
    check_comparison(out, observed)
    print("PASS 3844 CFM benchmark ranks, all 84 design rows, independent integer error bounds")


def run(out):
    cpi(out)
    wages(out)
    leases()
    import economics_figure

    assert (out / "economics.svg").read_text() == economics_figure.svg(out)


def leases():
    a = read(DATA / "hpp_holdout.csv")
    assert len(a) == 2
    for row, (date, n, usd) in zip(
        a, [("19541109", 19, 23357029), ("19620316", 205, 268333397)], strict=True
    ):
        assert (row["target_date"], int(row["n_target"]), int(row["target_nominal_usd"])) == (
            date,
            n,
            usd,
        )
        assert 0 < D(row["diameter_deg"]) <= D(row["s_deg"]) == D(row["H_deg"]) / 6
        f = D(row["first_real_usd"]) / D(row["first_nominal_usd"])
        m = D(row["first_real_usd"]) / D(row["n_first"])
        nominal, real = usd * f, D(row["target_real_usd"])
        benchmark = (nominal - n * m) ** 2 / n / 10**12
        W = (real - n * m) ** 2 / n / 10**12
        T = 18 * (D(row["Q_s"]) - 8 * D(row["Q_2s"]) + 9 * D(row["Q_3s"])) / 11
        assert abs(T - W) < D("1.5e-11") and abs(W - benchmark) < D("0.000013")
        assert abs(benchmark - D(row["W_BOEM"])) < D("1e-12")
        assert abs(real / f - usd) < 2
    print("PASS two lease-sale targets against BOEM using archived square variances")


def check_comparison(out, observed):
    from xml.etree import ElementTree

    import wage_comparison

    groups = ("men", "women")
    keys = ("cfm", "local", "intermediate", "wide")
    table = read(out / "wage_comparison.csv")
    assert [(r["group"], int(r["percentile"])) for r in table] == [
        (g, p) for g in groups for p in (10, 50, 90)
    ]
    curves = {}
    for group in groups:
        curves[group] = {}
        for key in keys:
            a, b = (observed[group, year, key] for year in ("1979", "1988"))
            changes = [100 * (y.exp() / x.exp() - 1) for x, y in zip(a, b, strict=True)]
            curves[group][key] = [float(z) for z in changes]
            for row in table:
                if row["group"] != group:
                    continue
                idx = 10 * int(row["percentile"]) - 20
                assert abs(changes[idx] - D(row[key + "_pct"])) <= D("0.0000005")
                if key == "cfm":
                    for year, vals in [("1979", a), ("1988", b)]:
                        assert abs(D(row["cfm_" + year]) - vals[idx].exp()) <= D("0.0000005")
    assert D(table[4]["cfm_pct"]) > 0 > D(table[4]["local_pct"])
    svg = (out / "wage_comparison.svg").read_text()
    ElementTree.fromstring(svg)
    assert wage_comparison.plot(curves) == svg
    print("PASS six observed wage comparisons and two curves at all 961 probabilities per group")
