"""Reproduce the two-site audit table. No dependencies or simulation required.

Theorems 1 and 2 give the conditions tested below for each possible audit
size. The three information patterns are derived in Section 2.
"""

from fractions import Fraction
from math import log

N = 8
Q = Fraction(2, 3)
ALPHA = Fraction(1, 20)
BOUNDARY = Q**7


def minimum(design, alpha, relative, randomised=False):
    """Return the first eligible audit size. Every design bounds all eight."""
    if design not in {"Pooled", "Separate", "Combined"}:
        raise ValueError(design)
    for k in range(N + 1):
        j = N
        h = N if design == "Combined" else k
        finite_rho = design != "Pooled"
        if not relative:
            eligible = Q**j < alpha
        else:
            eligible = Q**h < alpha or (Q**h == alpha and j > h and finite_rho and randomised)
        if eligible:
            return k
    return None


def table():
    for name in ("Pooled", "Separate", "Combined"):
        yield (
            name,
            (
                minimum(name, ALPHA, False),
                minimum(name, ALPHA, True),
                minimum(name, BOUNDARY, True),
                minimum(name, BOUNDARY, True, True),
            ),
        )


if __name__ == "__main__":
    print("Record,95_finite,95_relative,critical_relative_fixed,critical_relative_random")
    for design, counts in table():
        print(design, *counts, sep=",")
        for relative in (False, True):
            assert minimum(design, ALPHA, relative) == minimum(design, ALPHA, relative, True)
    assert Q**8 < ALPHA < Q**7
    print("Exact critical coverage", 1 - BOUNDARY, f"({float(100 * (1 - BOUNDARY)):.9f}%)")
    assert minimum("Separate", Fraction(585, 10000), True, True) == 8
    a = 1 - Q**8 / ALPHA
    print(
        "Expected length / variance, fixed and random denominators",
        f"{16 / (3 * float(a)):.2f}",
        f"{16 * log(1 / a) / (3 * (1 - a)):.2f}",
    )
    p, high = Fraction(441, 641), Fraction(651, 10)
    assert p**8 > ALPHA
    assert p + (1 - p) * high == 21
    assert p + (1 - p) * high**2 == 3 * 21**2
    print("Deterministic ratio lower bound at W=1", 21 - 1)
