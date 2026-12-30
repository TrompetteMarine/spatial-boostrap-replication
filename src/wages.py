"""Decode the two CFM wage designs, then score the predictions against CFM ranks."""

import argparse
import csv
import math
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DESIGNS = {Fraction(1, 3): "q_third", Fraction(1, 100): "q_hundredth"}
DECIMALS = (None, 3, 4, 5, 6, 8)
TAUS = range(20, 981)
YEARS = (1979, 1988)
GROUPS = ("men", "women")


def rows(path):
    with path.open(newline="") as stream:
        yield from csv.DictReader(stream)


def save(path, header, records):
    with path.open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(records)


def rounded(x, decimals):
    if decimals is None:
        return x
    scale = 10**decimals
    return Fraction(round(x * scale), scale)


def release(path):
    pairs = {(group, year): [] for group in GROUPS for year in YEARS}
    for row in rows(path):
        values = pairs[row["group"], int(row["year"])]
        assert int(row["rank"]) == len(values) + 1
        values.append({key: Fraction(row[key]) for key in ("q0", *DESIGNS.values())})
    return pairs


def decode(values, p, decimals):
    scale = 4 / (p * (1 - p))
    error = 0 if decimals is None else scale * (2 - p) / (2 * 10**decimals)
    scores = [
        scale * (rounded(row[DESIGNS[p]], decimals) - (1 - p) * rounded(row["q0"], decimals))
        for row in values
    ]
    # A running maximum gives exactly the original first crossing, even if
    # rounding produced reversals. Neither clipping nor interpolation is needed.
    sequence = list(accumulate(scores, max))

    def first(target):
        index = bisect_left(sequence, target)
        return index + 1 if index < len(sequence) else None

    for tau in TAUS:
        target = Fraction(tau, 1000) ** 2
        rank = first(target)
        early = first(target - error)
        late = first(target + error)
        certified = late is not None and early == late
        yield tau, (rank, early, late, certified)


def levels(grid, group, indices):
    x, y = [grid[group, rank] if rank is not None else None for rank in indices]
    return (
        "" if x is None else f"{math.exp(x):.6f}",
        "" if y is None else f"{math.exp(y):.6f}",
        "" if None in (x, y) else f"{100 * math.expm1(y - x):.4f}",
    )


def evaluate(inputs, output):
    inputs, output = Path(inputs), Path(output)
    pairs = release(inputs / "release.csv")
    predictions = {
        (p, d): {key: dict(decode(values, p, d)) for key, values in pairs.items()}
        for p in DESIGNS
        for d in DECIMALS
    }
    # Labels and observed CFM ranks enter only after every prediction is frozen.
    grid = {(r["group"], int(r["rank"])): float(r["log_wage"]) for r in rows(inputs / "grid.csv")}
    reference = {
        (r["group"], year, int(r["tau_milli"])): int(r[f"rank{year}"])
        for r in rows(inputs / "reference.csv")
        for year in YEARS
    }
    assert len(reference) == 3844
    for (group, year), values in pairs.items():
        assert len(values) == sum(g == group for g, _ in grid)

    summary, ranks, comparison = [], [], []
    for (p, d), results in predictions.items():
        label = (str(p), "exact" if d is None else d)
        matches = certificates = missing = 0
        for (group, year, tau), truth in reference.items():
            rank, early, late, certified = results[group, year][tau]
            matches += rank == truth
            certificates += certified
            missing += rank is None
            assert early is not None and early <= truth and (late is None or truth <= late)
            assert not certified or rank == truth == early == late
            ranks.append((*label, group, year, tau, truth, rank, early, late, int(certified)))
        if d is None:
            assert matches == certificates == len(reference)
        summary.append((*label, len(reference), matches, certificates, missing))
        for group in GROUPS:
            for tau in (100, 500, 900):
                truth = levels(grid, group, [reference[group, y, tau] for y in YEARS])
                decoded = levels(grid, group, [results[group, y][tau][0] for y in YEARS])
                certified = all(results[group, y][tau][3] for y in YEARS)
                comparison.append((*label, group, tau, *truth, *decoded, int(certified)))

    output.mkdir(parents=True, exist_ok=True)
    save(
        output / "wage_summary.csv",
        ["p", "decimals", "total", "matched", "certified", "no_crossing"],
        summary,
    )
    save(
        output / "wage_ranks.csv",
        [
            "p",
            "decimals",
            "group",
            "year",
            "tau_milli",
            "reference",
            "recovered",
            "first_upper",
            "first_lower",
            "certified",
        ],
        ranks,
    )
    save(
        output / "wage_comparison.csv",
        [
            "p",
            "decimals",
            "group",
            "tau_milli",
            "cfm1979",
            "cfm1988",
            "cfm_change_pct",
            "recovered1979",
            "recovered1988",
            "change_pct",
            "both_certified",
        ],
        comparison,
    )


def run(out=ROOT / "results"):
    evaluate(ROOT / "data" / "wages", out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=ROOT / "data" / "wages")
    parser.add_argument("--output", type=Path, default=ROOT / "results")
    args = parser.parse_args()
    evaluate(args.inputs, args.output)
