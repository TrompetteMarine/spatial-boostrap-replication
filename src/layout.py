"""Reproduce the two layout witnesses in the paper with integer arithmetic.

The two rational inequalities certify the witness before any rounding.
The CSV coordinates are treated as the exact decimals printed in those files.
Only the layout and the width list enter this diagnostic.
"""

import math
from csv import DictReader
from fractions import Fraction

BASE = [50, 100, 200, 400, 800, 1600]
WIDTHS = sorted({m * s for m in (1, 2, 3) for s in BASE})


def determinant(a):
    """Fraction-free elimination for a positive definite Gram matrix."""
    a = [r[:] for r in a]
    prev = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                q, r = divmod(pivot * a[i][j] - a[i][k] * a[k][j], prev)
                assert r == 0
                a[i][j] = q
        prev = pivot
    assert a[-1][-1] > 0
    return a[-1][-1]


def verify(path, n, low, high):
    with path.open(newline="") as f:
        coords = [(Fraction(r["x"]), Fraction(r["y"])) for r in DictReader(f)]
    assert len(coords) == n and n % 2 == 0 and len(WIDTHS) == 13
    scale = math.lcm(*(z.denominator for xy in coords for z in xy))
    xy = [(int(x * scale), int(y * scale)) for x, y in coords]
    H = 12000 * scale
    widths = [b * scale for b in WIDTHS]
    # The vector x in the paper is a normalized indicator of odd rows.
    # Column b is K_b x scaled by the positive number n sqrt(n/2) H² b².
    cols = [[-(n // 2) * b**4] * n for b in widths]
    for i, (x, y) in enumerate(xy):
        for xj, yj in xy[::2]:
            u, v = abs(x - xj), abs(y - yj)
            assert max(u, v) * 2 < H
            for b, col in zip(widths, cols):
                if u < b and v < b:
                    col[i] += H**2 * (b - u) * (b - v)
    cols.append([1] * n)
    gram = [[sum(x * y for x, y in zip(c, d)) for c in cols] for d in cols]
    # The Schur complement divided by n is the squared projection residual
    # for g. Multiplying by (g' x)^2 = 1/2 gives the squared witness.
    witness_sq = Fraction(determinant(gram), 2 * n * determinant([r[:-1] for r in gram[:-1]]))
    assert Fraction(low, 100000) ** 2 < witness_sq < Fraction(high, 100000) ** 2
    print(f"{path.name}: {low / 100000} < witness < {high / 100000} ({math.sqrt(witness_sq):.11f})")


def run(out):
    verify(out / "network.csv", 1092, 2299, 2300)
    verify(out / "states.csv", 48, 2892, 2893)
