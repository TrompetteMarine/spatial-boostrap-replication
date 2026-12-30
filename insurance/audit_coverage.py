#!/usr/bin/env python3
"""Insurance audit. Exact enclosures conditional on the reconstructed decimal squared errors.

Run python3 audit_coverage.py [path/to/paid.csv] (standard library only).
The input W column holds the normalised squared total for each insurer-line row
as a decimal string. Each of the k audits draws a row independently and uniformly
with replacement. Both lengths are divided by theta and computed analytically.
No random numbers or floating point operations are used to bound the results.
"""

import csv
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path


def decimal(x, places, upwards=False):
    """Round a nonnegative rational outwards to an indicated decimal precision."""
    y = (10**places) * x
    i, r = divmod(y.numerator, y.denominator)
    i += int(upwards and r != 0)
    head, tail = divmod(i, 10**places)
    return f"{head}.{tail:0{places}d}"


def fmt(bounds, places=5, mult=1):
    return (
        "["
        + decimal(bounds[0] * mult, places)
        + ", "
        + decimal(bounds[1] * mult, places, True)
        + "]"
    )


def log_bounds(x, terms=18):
    """Rational bounds on log(x) for 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 2 * terms, 2))
    hi = lo + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def length_bounds(B, k, a):
    """For a>0, Elength/theta is 2k/(Ba) or 2k log(1/a)/(B(1-a))."""
    assert 0 < a < 1
    x, j = 1 / a, 0
    while x > 2:
        x /= 2
        j += 1
    fixed = F(2 * k, B) / a
    c = F(2 * k, B) / (1 - a)
    rand = tuple(c * (r + j * s) for r, s in zip(log_bounds(x), log_bounds(F(2))))
    return (fixed, fixed), rand


def coverage_bounds(w, B, ks, bins, alpha=F(1, 20)):
    """Truncated integer convolution, giving rigorous finite-population coverage.

    Write T = 2*V_k / (B*theta). The fixed rule covers iff T>=a. The
    randomised rule covers conditionally with probability clamped between
    zero and one of (T-a)/(1-a). Both are increasing in T and certain when
    T>=1. If D sums the k floored, scaled row values, D <= bins*T < D+k.
    Thus evaluating at D and D+k bounds coverage. All coefficients count
    ordered samples exactly. Dropped coefficients correspond to certain success.
    """
    assert all(x >= 0 for x in w)
    theta = sum(w) / len(w)
    assert theta > 0
    inc = Counter(int(2 * bins * x / (B * theta)) for x in w)
    # Pack the polynomial into a Python integer. Each coefficient of the
    # jth power is at most len(w)**j. Wider digits prevent carries.
    bits = (len(w) ** max(ks)).bit_length()
    width = (bits + 7) // 8
    stride = 8 * width
    shifts = [(stride * i, c) for i, c in inc.items() if i < bins]
    mask = (1 << (stride * bins)) - 1
    counts = 1
    for k in range(1, max(ks) + 1):
        # Multiply by the sparse histogram, grouping identical bin indices.
        nxt = 0
        for shift, c in shifts:
            if c == 1:
                nxt += counts << shift
            else:
                nxt += (counts * c) << shift
        counts = nxt & mask
        if k not in ks:
            continue
        a = 1 - F(B - 1, B) ** k / alpha
        assert 0 < a < 1
        raw = counts.to_bytes(width * bins, "little")
        ways = [int.from_bytes(raw[i : i + width], "little") for i in range(0, len(raw), width)]
        den = len(w) ** k
        assert sum(ways) <= den

        def bracket(shift):
            u, v = a.numerator, a.denominator
            missfixed = sum(freq for i, freq in enumerate(ways) if v * (i + shift) < u * bins)
            d = (v - u) * bins
            missrand = sum(
                freq * max(0, min(d, v * (bins - i - shift))) for i, freq in enumerate(ways)
            )
            return 1 - F(missfixed, den), 1 - F(missrand, d * den)

        fixed, rand = tuple(zip(bracket(0), bracket(k)))
        assert 0 <= rand[0] <= rand[1] <= fixed[1] <= 1 and rand[0] <= fixed[0]
        yield k, fixed, rand, *length_bounds(B, k, a)


def main(path):
    if not __debug__:
        raise RuntimeError("Run without -O so validation checks are enabled.")
    with open(path, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
        w = [F(row["W"]) for row in rows]
    assert len(w) == 327
    theta = sum(w) / len(w)
    bstar = sum(x * x for x in w) / (len(w) * theta * theta)
    print("N =", len(w), "theta", fmt((theta, theta), 12), "B*", fmt((bstar, bstar), 10))
    print("For each B,k: coverage (%) fixed, randomised; expected length/theta fixed, randomised")
    for B, ks, bins in [(3, [8], 32768), (18, [53], 8192), (20, [59, 64, 80], 8192)]:
        q = F(B - 1, B)
        assert q ** ks[0] < F(1, 20) < q ** (ks[0] - 1)
        for k, f, r, lf, lr in coverage_bounds(w, B, ks, bins):
            print(
                B,
                k,
                fmt(f, 6, 100),
                fmt(r, 6, 100),
                fmt(lf, 4),
                fmt(lr, 4),
                "bins",
                bins,
                "moment restriction holds" if bstar <= B else "moment restriction violated",
                flush=True,
            )


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("paid.csv"))
