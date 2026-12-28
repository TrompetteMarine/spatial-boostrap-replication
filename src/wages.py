"""Decode change-in-distribution summaries without access to CPS records."""

import csv
from fractions import Fraction
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parents[1] / "data"
H = 50400
DIGITS = [4, 6, 8, 10, 12, 14, 16]


def designs():
    b, h = 32, 8
    widths = tuple(b + j * h for j in range(4))
    weights = [
        Fraction(H**2 * x**2 * c, 6 * h**3 * (4 * b + 6 * h))
        for x, c in zip(widths, (1, -3, 3, -1), strict=True)
    ]
    yield "local", widths, weights
    for name, s in [("intermediate", 4200), ("wide", 8400)]:
        yield (
            name,
            (s, 2 * s, 3 * s),
            [Fraction(c * H**2, 2 * (H**2 - 25 * s**2)) for c in (1, -8, 9)],
        )


def decode(path):
    # The only data input is a rank and a row of released variances.
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert [int(r["rank"]) for r in rows] == list(range(1, len(rows) + 1))
    for name, widths, coeff in designs():
        X = np.array([[int(row[f"q{b}"]) for b in widths] for row in rows], dtype=object)
        for d in DIGITS:
            factor = 10 ** (16 - d)
            # Round nonnegative published values to d decimals, ties up.
            q = (2 * X + factor) // (2 * factor)
            y = (q @ np.array(coeff, dtype=object)) / 10**d
            # At lower precisions include both roundings.
            err = sum(map(abs, coeff)) * (
                Fraction(1, 2 * 10**16) + (Fraction(1, 2 * 10**d) if d < 16 else 0)
            )

            # Exact comparisons against squared probabilities. No isotonic fit.
            def cross(shift):
                tops = np.maximum.accumulate(y + shift)
                return np.searchsorted(tops, TARGETS) + 1

            r = cross(0)
            valid = r <= len(rows)
            certify = (
                (cross(err) == cross(-err)) & valid
                if name != "intermediate"
                else np.zeros(len(r), bool)
            )
            yield name, d, r, valid, certify, float(err)


TARGETS = np.array([Fraction(i * i, 10**6) for i in range(20, 981)], dtype=object)


def run(out):
    rows = []
    for group in ("men", "women"):
        for year in (1979, 1988):
            predictions = list(decode(DATA / f"cfm_{group}_{year}.csv"))
            ref = np.genfromtxt(
                DATA / f"cfm_{group}_reference.csv", delimiter=",", names=True, dtype=int
            )
            assert np.array_equal(ref["tau_milli"], np.arange(20, 981))
            truth = ref[f"rank{year}"]
            grid = np.loadtxt(DATA / f"cfm_{group}_grid.csv", delimiter=",", skiprows=1, usecols=1)
            for name, d, r, valid, certify, bound in predictions:
                match = (r == truth) & valid
                assert not (certify & ~match).any()
                delta = np.abs(grid[r[valid] - 1] - grid[truth[valid] - 1])
                rows.append(
                    [
                        group,
                        year,
                        name,
                        d,
                        int(match.sum()),
                        int(certify.sum()),
                        int((~valid).sum()),
                        f"{delta.mean():.9f}" if len(delta) else "",
                        f"{bound:.9g}" if name != "intermediate" else "",
                    ]
                )
    with (out / "wages.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            [
                "group",
                "year",
                "design",
                "decimals",
                "matched",
                "certified",
                "no_crossing",
                "mae_log_wage_if_crossed",
                "max_rounding_error_squared_cdf",
            ]
        )
        writer.writerows(rows)
