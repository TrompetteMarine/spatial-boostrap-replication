"""Reconstruct the empirical variance of average US Treasury yield changes."""

import csv
from datetime import datetime
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt
from pathlib import Path
from statistics import mean, pvariance

ROOT = Path(__file__).resolve().parents[1]


def quotes(year):
    """Read both maturities on the same dates, in basis points."""
    data = []
    with (ROOT / "data" / "treasury" / f"{year}.csv").open(
        encoding="utf-8-sig", newline=""
    ) as stream:
        for row in csv.DictReader(stream):
            rates = [row[name].strip() for name in ("2 Yr", "10 Yr")]
            if any(rate in ("", "N/A") for rate in rates):
                continue
            date = datetime.strptime(row["Date"], "%m/%d/%Y").date()
            if date.year != year:
                raise ValueError(f"{date} in the {year} file")
            data.append((date, *(100 * F(rate) for rate in rates)))
    data.sort()
    if len(data) < 2 or len({q[0] for q in data}) != len(data):
        raise ValueError(f"Insufficient or duplicate joint quotes in {year}")
    return data


def readings(x, y):
    """Exact conditional variances under four uniform subset designs."""
    return (
        pvariance((x, y)),
        pvariance((x, y, x + y)),
        pvariance((y, x + y)),
        pvariance((x, x + y)),
    )


def magnitude(variance):
    """The separate variance equals the omitted coordinate's square divided by four."""
    root = F(isqrt(variance.numerator), isqrt(variance.denominator))
    if root**2 != variance:
        raise ValueError("Expected the square of a rational number")
    return 2 * root


def decode(singleton, pooled, left, right):
    """Recover a squared change or bound it under alternative information sets."""
    a, b = magnitude(left), magnitude(right)
    upper = F(9, 2) * pooled
    return upper - 3 * singleton, upper, (a - b) ** 2 / 4, (a + b) ** 2 / 4


def annual(year):
    data = quotes(year)
    moves = [(b[1] - a[1], b[2] - a[2]) for a, b in pairwise(data)]
    xbar, ybar = map(mean, zip(*moves, strict=True))
    decoded = []
    for dx, dy in moves:
        x, y = dx - xbar, dy - ybar
        values = decode(*readings(x, y))
        recovered, pooled, lower, upper = values
        assert recovered == ((x + y) / 2) ** 2
        assert 0 <= recovered <= pooled and lower <= recovered <= upper
        decoded.append(values)

    recovered, pooled, lower, upper = map(mean, zip(*decoded, strict=True))
    direct = pvariance((dx + dy) / 2 for dx, dy in moves)
    assert recovered == direct
    row = {
        "year": year,
        "quotes": len(data),
        "changes": len(moves),
        "first_quote": data[0][0],
        "last_quote": data[-1][0],
    }
    estimates = {
        "direct": direct,
        "recovered": recovered,
        "pooled_lower": F(0),
        "pooled_upper": pooled,
        "separate_lower": lower,
        "separate_upper": upper,
    }
    # Python 3.12 formats Fraction directly. Round only the display columns.
    row.update({f"{key}_bp2": f"{value:.2f}" for key, value in estimates.items()})
    row.update({f"{key}_bp2_exact": value for key, value in estimates.items()})
    return row


def run(out: Path):
    rows = [annual(year) for year in range(2022, 2026)]
    with (out / "treasury.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    run(ROOT / "results")
