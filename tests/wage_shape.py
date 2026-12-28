"""Check the wage reconstruction under three ways of handling decreasing steps.

Run python tests/wage_shape.py for a stand-alone check. The complete replication
also verifies the input manifests. Arithmetic through crossing detection is
rational. Only changes in wages require floating-point exponentials.
"""

import csv
import math
from bisect import bisect_left
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
H = 50400
PROBS = [F(i * i, 10**6) for i in range(20, 981)]


def read(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def local():
    coef = (1, -3, 3, -1)
    return {
        b: F(H**2 * sign * b**2, 6 * 8**3 * (4 * 32 + 6 * 8))
        for b, sign in zip([32, 40, 48, 56], coef)
    }


def triple(s):
    d = 1 - F(25 * s**2, H**2)
    return {i * s: F(a, 2) / d for i, a in enumerate((1, -8, 9), 1)}


def first(s):
    """First crossing, equivalently a binary search on running maxima."""
    upper = list(accumulate(s, max))
    return [1 + bisect_left(upper, p) for p in PROBS]


def monotone(s):
    """Exact equal-weight least-squares fit to the squared CDF on its ordered grid."""
    blocks = []
    for z in s:
        v, k = z, 1
        while blocks and v / k < blocks[-1][0] / blocks[-1][1]:
            total, count = blocks.pop()
            v += total
            k += count
        blocks.append((v, k))
    fit = [v / k for v, k in blocks for _ in range(k)]
    # Optimality check using exact cumulative residuals, dual feasibility
    # and zero residual sum at strict jumps and at the final threshold.
    residual = F(0)
    for i, (x, y) in enumerate(zip(s, fit)):
        residual += x - y
        assert residual >= 0
        if i + 1 == len(s) or y < fit[i + 1]:
            assert residual == 0
        else:
            assert y == fit[i + 1]
    # Clipping to [0,1] leaves all reported crossing probabilities unchanged.
    return fit


def compute(rows, coeff, decimals):
    def rounded(row, b):
        unit = 10 ** (16 - decimals)
        return F((int(row[f"q{b}"]) + unit // 2) // unit, 10**decimals)

    y = [sum(a * rounded(row, b) for b, a in coeff.items()) for row in rows]
    predictions = {
        "raw": first(y),
        "isotonic": first(monotone(y)),
        "sorted": first(sorted(y)),
    }
    delta = F(1, 2 * 10**16)
    if decimals < 16:
        delta += F(1, 2 * 10**decimals)
    tol = sum(map(abs, coeff.values())) * delta
    lo = first([z + tol for z in y])
    hi = first([z - tol for z in y])
    certain = sum(a == b <= len(y) for a, b in zip(lo, hi))
    decreases = sum(a > b for a, b in zip(y, y[1:]))
    return predictions, certain, decreases


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so that all audit assertions execute.")
    weights = {"local": local(), "intermediate": triple(4200), "wide": triple(8400)}
    inputs = {
        (g, yr): read(f"data/cfm_{g}_{yr}.csv") for g in ("men", "women") for yr in (1979, 1988)
    }
    results = {
        (name, dec, group, year): compute(rows, coeff, dec)
        for dec in (8, 10, 16)
        for name, coeff in weights.items()
        for (group, year), rows in inputs.items()
    }
    # The log-wage labels and references are first read after predicting all ranks.
    table = read("results/wage_comparison.csv")
    grid = {g: read(f"data/cfm_{g}_grid.csv") for g in ("men", "women")}
    refs = {g: read(f"data/cfm_{g}_reference.csv") for g in ("men", "women")}
    assert len(table) == 6 and all(len(rr) == 961 for rr in refs.values())
    for name, coef in weights.items():
        print(f"{name} absolute coefficient sum {float(sum(map(abs, coef.values()))):.7f}")
    print(
        "decimals design / matches out of 3844 / certificates for raw identities / adjacent decreases"
    )
    for dec in (8, 10, 16):
        for name in weights:
            matches = dict(raw=0, isotonic=0, sorted=0)
            total = cert = bad = 0
            for (g, yr), rows in inputs.items():
                preds, certain, decreases = results[name, dec, g, yr]
                total += len(refs[g])
                cert += certain
                bad += decreases
                for m, pred in preds.items():
                    matches[m] += sum(x == int(r[f"rank{yr}"]) for x, r in zip(pred, refs[g]))
            assert total == 3844
            if name == "wide":
                assert list(matches.values()) == [3844] * 3 and bad == 0
                assert cert == (3843 if dec == 8 else 3844)
            if name == "local" and dec == 8:
                assert matches == {"raw": 2, "isotonic": 136, "sorted": 120}
                assert bad == 695 and cert == 0
            print(dec, name, matches, "-" if name == "intermediate" else cert, bad)
    print("At eight decimals, 1979 to 1988 percent change by percentile")
    for row in table:
        g, pct = row["group"], int(row["percentile"])
        i = pct * 10 - 20
        assert int(refs[g][i]["tau_milli"]) == pct * 10

        def wage(yr, key):
            if key == "cfm":
                rank = int(refs[g][i][f"rank{yr}"])
            else:
                d, m = key
                rank = results[d, 8, g, yr][0][m][i]
            return float(grid[g][rank - 1]["log_wage"])

        def change(key):
            return 100 * math.expm1(wage(1988, key) - wage(1979, key))

        for yr in (1979, 1988):
            assert abs(float(row[f"cfm_{yr}"]) - math.exp(wage(yr, "cfm"))) < 1e-6
        assert abs(float(row["cfm_pct"]) - change("cfm")) < 1e-6
        for d in weights:
            assert abs(float(row[f"{d}_pct"]) - change((d, "raw"))) < 1e-6
        expected = {
            10: ("8.62", "-11.63", "-3.33"),
            50: ("-13.24", "17.77", "8.04"),
        }
        if g == "women" and pct in expected:
            assert (
                tuple(f"{change(('local', mode)):.2f}" for mode in ("raw", "isotonic", "sorted"))
                == expected[pct]
            )
        print(f"{g:5} {pct} archive {change('cfm'):+.2f}", end="")
        for m in ("raw", "isotonic", "sorted"):
            print(f" local-{m} {change(('local', m)):+.2f}", end="")
        print(f" wide {change(('wide', 'raw')):+.2f}")
    print("PASS 36 comparison cells, rank counts, wage sensitivity and isotonic optimality")


if __name__ == "__main__":
    run()
