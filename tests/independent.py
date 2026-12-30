"""Recompute the Fieller sets without using the program's quadratic coefficients."""

from fractions import Fraction
from math import isclose, log, sqrt


def check(inputs, results, table):
    for source, row, printed in zip(inputs, results, table, strict=True):
        d, i = -float(source["direct"]), -float(source["indirect"])
        u, v, w = [float(source[name]) for name in ("sD", "sI", "sT")]
        share = i / (d + i)
        assert f"{100 * share:.1f}" == printed["share"]
        for label, covariance in (
            ("marginal_union", -u * v),
            ("zero", 0),
            ("full", (w**2 - u**2 - v**2) / 2),
        ):

            def test(r):
                # Signed distance from the acceptance boundary.
                se = sqrt((r * u) ** 2 + ((1 - r) * v) ** 2 - 2 * r * (1 - r) * covariance)
                return abs(i - r * (i + d)) - 1.96 * se

            assert test(share) < 0 and test(0) > 0 and test(1) > 0
            for suffix, outside in (("_L", 0.0), ("_U", 1.0)):
                inside = share
                for _ in range(70):
                    midpoint = (outside + inside) / 2
                    if test(midpoint) > 0:
                        outside = midpoint
                    else:
                        inside = midpoint
                assert isclose(inside, float(row[label + suffix]), abs_tol=1e-13, rel_tol=0)
                assert printed[label + suffix] == f"{inside * 100:.1f}"

    decisions = ["includes", "above", "sensitive", "below", "sensitive", "includes"]
    for k in ("full", "compatible"):
        assert [r[k + "_robust_decision"] for r in results] == decisions
    assert all(r["zero_robust_decision"] == "includes" for r in results)
    assert round(float(results[1]["correlation"]), 2) == 0.71
    assert round(float(results[1]["zero_se70"]), 3) == 0.301
    assert round(float(results[1]["full_se70"]), 3) == 0.167
    print(
        "PASS 36 endpoints by bisection, Table 1, baseline standard errors and all rounding decisions"
    )

    # Theorem 1 and the comparison of deterministic and randomised bounds in Section 3.
    q = Fraction(2, 3)
    alpha = Fraction(1, 20)
    assert q**8 < alpha < q**7
    a = 1 - q**8 / alpha
    assert round(float(16 / (3 * a)), 2) == 24.28
    assert round(16 * log(1 / a) / (3 * (1 - a)), 2) == 10.36
    p = Fraction(441, 641)
    z = Fraction(651, 10)
    assert p + (1 - p) * z == 21 and p + (1 - p) * z * z == 3 * 21**2 and p**8 > alpha
    print("PASS two-site thresholds, length ratios and deterministic lower bound")
