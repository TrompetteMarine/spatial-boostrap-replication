"""Audit wage ranks by scanning integer crossing levels in grid order."""

import csv
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wages"
TAUS = range(20, 981)


def records(path):
    with path.open(newline="", encoding="utf-8") as file:
        yield from csv.DictReader(file)


def half_even(x, scale):
    quotient, rem = divmod(x.numerator * scale, x.denominator)
    den = x.denominator
    return quotient + int(2 * rem > den or (2 * rem == den and quotient % 2 == 1))


def first_crossings(rows, n, digits):
    # For p=1/n the squared CDF is (4 n^2 Qp - 4 n (n-1) Q0)/(n-1).
    # At finite precision, work entirely in integer units of the final digit.
    first = [{}, {}, {}]
    scale = 1 if digits == "exact" else 10 ** int(digits)
    radius = 0 if digits == "exact" else 2 * n * (2 * n - 1)
    for i, row in enumerate(rows, start=1):
        a, b = row[0], row[n]
        if digits != "exact":
            a, b = half_even(a, scale), half_even(b, scale)
        central = 4 * n * (n * b - (n - 1) * a)
        for positions, offset in zip(first, (0, radius, -radius), strict=True):
            square = (central + offset) * 1_000_000 // ((n - 1) * scale)
            limit = isqrt(max(0, square))
            for tau in range(20 + len(positions), min(980, limit) + 1):
                positions[tau] = str(i)
    for tau in TAUS:
        rank, early, late = (table.get(tau, "") for table in first)
        yield tau, (rank, early, late, int(bool(late) and early == late))


def run(out=ROOT / "results"):
    data = defaultdict(list)
    for row in records(DATA / "release.csv"):
        sequence = data[row["group"], row["year"]]
        assert int(row["rank"]) == len(sequence) + 1
        sequence.append(
            {0: Fraction(row["q0"]), 3: Fraction(row["q_third"]), 100: Fraction(row["q_hundredth"])}
        )
    reference = {
        (r["group"], year, int(r["tau_milli"])): r["rank" + year]
        for r in records(DATA / "reference.csv")
        for year in ("1979", "1988")
    }
    assert len(reference) == 3844
    designs = list(product((3, 100), ("exact", "3", "4", "5", "6", "8")))
    expected = {
        (f"1/{n}", digits, group, year, tau): triple
        for n, digits in designs
        for (group, year), values in data.items()
        for tau, triple in first_crossings(values, n, digits)
    }
    assert len(expected) == 46128
    remaining = set(expected)
    totals = defaultdict(lambda: [0, 0, 0, 0])
    for row in records(out / "wage_ranks.csv"):
        series = row["p"], row["decimals"]
        obs = row["group"], row["year"], int(row["tau_milli"])
        key = (*series, *obs)
        remaining.remove(key)
        prediction = expected[key]
        rank, early, late, certified = prediction
        assert prediction == (
            row["recovered"],
            row["first_upper"],
            row["first_lower"],
            int(row["certified"]),
        )
        truth = reference[obs]
        assert truth == row["reference"] and int(early) <= int(truth)
        assert not late or int(truth) <= int(late)
        assert not certified or rank == truth
        counts = totals[series]
        counts[0] += 1
        counts[1] += rank == truth
        counts[2] += certified
        counts[3] += not rank
    assert not remaining
    for row in records(out / "wage_summary.csv"):
        counts = totals.pop((row["p"], row["decimals"]))
        assert counts == [int(row[k]) for k in ("total", "matched", "certified", "no_crossing")]
        if row["decimals"] == "exact":
            assert counts == [3844, 3844, 3844, 0]
    assert not totals

    # Compare displayed wage levels and changes using decimal exponentiation.
    wages = {
        (r["group"], r["rank"]): Decimal(r["log_wage"]).exp() for r in records(DATA / "grid.csv")
    }
    cases = {
        (f"1/{n}", digits, group, tau)
        for (n, digits), group, tau in product(designs, ("men", "women"), (100, 500, 900))
    }
    for row in records(out / "wage_comparison.csv"):
        group, tau = row["group"], int(row["tau_milli"])
        p, d = row["p"], row["decimals"]
        cases.remove((p, d, group, tau))
        pair = [expected[p, d, group, year, tau] for year in ("1979", "1988")]
        assert int(row["both_certified"]) == all(x[3] for x in pair)
        truth = [reference[group, year, tau] for year in ("1979", "1988")]
        for prefix, ranks, change in (
            ("cfm", truth, "cfm_change_pct"),
            ("recovered", [x[0] for x in pair], "change_pct"),
        ):
            a, b = (wages[group, rank] for rank in ranks)
            assert [row[prefix + year] for year in ("1979", "1988")] == [f"{a:.6f}", f"{b:.6f}"]
            assert row[change] == f"{100 * (b / a - 1):.4f}"
    assert not cases
    print("PASS wages for 46,128 rank checks, 12 summaries and 72 comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    run()
