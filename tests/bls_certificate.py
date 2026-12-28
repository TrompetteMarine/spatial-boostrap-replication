"""Exact 95% pivot tail comparisons for the published 2015–2024 BLS panel.

Run with Python 3.10+ and the repository's data directory as the sole argument.
Uses only integer and rational operations for the tests. Floats are display only.
"""

import csv
import hashlib
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path


def chisq_cdf_bounds(k, value):
    """For even k, F_k(x) = 1 - sum_{j<k/2} (x/2)^j/j! divided by exp(x/2)."""
    assert k > 0 and k % 2 == 0 and value > 0
    x = F(value) / 2
    n = 160
    assert x < n + 1 and k // 2 <= n
    term = F(1)
    series = []
    for j in range(1, n + 1):
        series.append(term)
        term *= x / j
    # Sum terms 0 to n-1. Bound the remainder by term n times a geometric sum.
    lower = sum(series)
    upper = lower + term / (1 - x / (n + 1))
    short = sum(series[: k // 2])
    return 1 - short / lower, 1 - short / upper


def check(data):
    raw = data / "la.data.3.AllStatesS"
    assert (
        hashlib.sha256(raw.read_bytes()).hexdigest()
        == "1d708cb81f789aa1a748c7d3f77a35cdbefe96f98233bbae7e7526489a116f72"
    )
    # Exclude Alaska, Hawaii, DC and territories by Federal Information Processing code.
    states = set(range(1, 57)) - {2, 3, 7, 11, 14, 15, 43, 52}
    assert len(states) == 48
    codes = {"LASST" + str(j).zfill(2) + "0" * 12 + "3" for j in states}
    months = [(2014, 12)] + [(y, m) for y in range(2015, 2025) for m in range(1, 13)]
    levels = {date: {} for date in months}
    with raw.open() as stream:
        for record in csv.reader(stream, delimiter="\t"):
            code = record[0].strip()
            if code not in codes:
                continue
            date = (int(record[1]), int(record[2].strip()[1:]))
            if date in levels:
                value = 10 * F(record[3].strip())
                assert value.denominator == 1 and code not in levels[date]
                levels[date][code] = int(value)
    assert all(row.keys() == codes for row in levels.values())
    sums = [sum(levels[t].values()) for t in months]
    weights = [(a - b) ** 2 for a, b in zip(sums, sums[1:])]
    assert months[1 + weights.index(max(weights))] == (2020, 4)
    p = F(max(weights), sum(weights))
    N = len(weights)
    assert N == 120
    print("April 2020 share", p, float(p))
    print("Mean W", F(sum(weights), N * 48 * 100))
    a, b = N * (1 - p), N * p
    alpha = F(1, 20)
    # The chi-square quantiles increase in k. These endpoint comparisons suffice.
    for k, x, tail, sign in [
        (26, a, alpha / 2, "<"),
        (80, b, 1 - alpha / 2, ">"),
        (92, N, 1 - alpha / 2, "<"),
        (120, b, alpha / 2, ">"),
    ]:
        lo, hi = chisq_cdf_bounds(k, x)
        assert lo <= hi
        assert (hi < tail) if sign == "<" else (lo > tail)
        print(f"F_{k}({float(x):.9f}) ~ {float(lo):.12f} {sign} {float(tail)}")
    # For 1 <= k <= 25, a subset composed of small months misses below
    # the pivot with probability > 0.05. Quantiles increase with k.
    # For k=1, F_1(x) <= sqrt(2x/pi) < sqrt(x).
    ordered = sorted(F(N * w, sum(weights)) for w in weights)
    assert ordered[9] < (alpha / 2) ** 2 and F(10, N) > alpha
    for low, high, r in [(2, 3, 80), (4, 5, 110), (6, 25, 110)]:
        worst = sum(ordered[r - high : r])
        assert chisq_cdf_bounds(low, worst)[1] < alpha / 2
        miss_lower = F(comb(r, high), comb(N, high))
        assert miss_lower > alpha
        print(f"k={low}..{high} miss probability at least {float(miss_lower):.5f}")
    # For 26 <= k <= 113, omitting April forces a miss. For 114 <= k <= 120
    # the inclusion probability is k/N. Thus 114 is the first passing value.
    assert F(113, N) < 1 - alpha == F(114, N)
    print("PASS 95% pivot inclusion = 0 for k=26..80, = k/120 for k=92..120. First 95% at k=114.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check(Path(sys.argv[1]))
