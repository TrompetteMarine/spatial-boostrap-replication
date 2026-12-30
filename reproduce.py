"""Boston Fed 17-15. All calculations use published summaries only, no random draws."""

import argparse
import csv
import hashlib
import io
from decimal import Decimal as F
from decimal import getcontext
from itertools import product
from pathlib import Path

getcontext().prec = 48
ROOT = Path(__file__).resolve().parent
Z = F("1.96")
P = F(".70")
H = F(".005")


def variance(r, u, v, w2):
    # u,v are s_D,s_I and w2 is the *variance* of D+I
    return (1 - r) * v * v + r * u * u - r * (1 - r) * w2


def ci(d, i, u, v, w2):
    # The six specifications are bounded and strictly inside (0,1).
    # Fail explicitly for any new case outside this domain.
    a = (i + d) ** 2 - Z**2 * w2
    b = -2 * i * (i + d) - Z**2 * (u * u - v * v - w2)
    c = i * i - Z**2 * v * v
    assert a > 0 and d > Z * u and i > Z * v
    rad = (b * b - 4 * a * c).sqrt()
    pair = ((-b - rad) / (2 * a), (-b + rad) / (2 * a))
    assert 0 < pair[0] < i / (d + i) < pair[1] < 1
    for r in pair:
        implicit = ((1 - r) * i - r * d) ** 2 - Z**2 * variance(r, u, v, w2)
        assert abs(implicit) < F("1e-40")
    return pair


def decide(lo, hi):
    if lo > P:
        return "above"
    if hi < P:
        return "below"
    return "includes"


def bounds(d, i, t, u, v, w, common=True, total_restriction=False):
    """Check all display bins. Optional restriction intersects with the printed total's bin."""
    assert min(u, v, w) > H
    assert abs(u - v) + 2 * H < w - H and w + H < u + v - 2 * H  # PSD throughout
    assert abs(t - i - d) <= 3 * H
    # r in [0,1]. For fixed r, (1-r)I-rD increases in I and decreases in D.
    # Enumerate vertices including intersections with |D+I-t|<=H, if requested.
    ds = (d - H, d + H)
    ii = (i - H, i + H)
    pts = set(product(ds, ii))
    if total_restriction:
        for tt in (t - H, t + H):
            pts.update((a, tt - a) for a in ds)
            pts.update((tt - b, b) for b in ii)
        pts = {p for p in pts if abs(sum(p) - t) <= H and abs(p[0] - d) <= H and abs(p[1] - i) <= H}
    assert pts
    # Variance increases with u and v, decreases with w for r in [0,1].
    # q=d+i in every calculation. At r=0,1 both component t statistics exceed Z.
    vals = []
    for a, b in sorted(pts):
        for x, y, z in product((u - H, u + H), (v - H, v + H), (w - H, w + H)):
            w2 = z * z if common else x * x + y * y
            left, right = ci(a, b, x, y, w2)
            stat = ((1 - P) * b - P * a) / variance(P, x, y, w2).sqrt()
            vals.append((left, right, stat))
    ll, rr, stats = zip(*vals)
    assert min(stats) > 0 or max(stats) < 0
    if min(ll) > P:
        label = "above"
    elif max(rr) < P:
        label = "below"
    elif max(ll) <= P <= min(rr):
        label = "includes"
    else:
        label = "sensitive"
    return [min(ll), max(ll), min(rr), max(rr), min(map(abs, stats)), max(map(abs, stats)), label]


def run(row):
    d, i, t = [-F(row[k]) for k in ("direct", "indirect", "total")]
    u, v, w = [F(row[k]) for k in ("sD", "sI", "sT")]
    cov = (w * w - u * u - v * v) / 2
    assert -u * v < cov < u * v
    res = dict(
        spec=row["table"] + "(" + row["column"] + ")",
        network=row["network"],
        weights=row["cap_weights"],
        share=i / (i + d),
        covariance=cov,
        correlation=cov / (u * v),
        T_over_sT=(i + d) / w,
    )
    # First two summaries alone allow every covariance in [-uv,uv].
    # Over [0,1], the broadest Fieller set uses -uv and the narrowest uses +uv.
    for case, z2 in [("marginal_union", (v - u) ** 2), ("zero", u * u + v * v), ("full", w * w)]:
        lo, hi = ci(d, i, u, v, z2)
        res[case + "_L"] = lo
        res[case + "_U"] = hi
        res[case + "_decision"] = decide(lo, hi)
        res[case + "_se70"] = variance(P, u, v, z2).sqrt()
        res[case + "_z70"] = ((1 - P) * i - P * d) / res[case + "_se70"]
    assert res["marginal_union_L"] <= res["zero_L"] <= res["full_L"]
    assert res["full_U"] <= res["zero_U"] <= res["marginal_union_U"]
    # Cross-check an independent expression for the variance and Fieller endpoints.
    for r in (P, res["full_L"], res["full_U"]):
        form = r * r * u * u + (1 - r) ** 2 * v * v - 2 * r * (1 - r) * cov
        assert abs(form - variance(r, u, v, w * w)) < F("1e-40")
    res["se70_possible_min"] = abs((1 - P) * v - P * u)
    res["se70_possible_max"] = (1 - P) * v + P * u
    res["contrast70"] = (1 - P) * i - P * d
    for name, common, restricted in [
        ("zero", False, False),
        ("full", True, False),
        ("compatible", True, True),
    ]:
        r = bounds(d, i, t, u, v, w, common, restricted)
        for label, n in zip("Lmin Lmax Umin Umax abs_zmin abs_zmax robust_decision".split(), r):
            res[name + "_" + label] = n
    return res


def render(rows):
    f = io.StringIO()
    w = csv.writer(f, lineterminator="\n")
    w.writerow(rows[0].keys())
    for row in rows:
        w.writerow([format(x, ".10f") if isinstance(x, F) else x for x in row.values()])
    return f.getvalue()


def main():
    if not __debug__:
        raise SystemExit("Please run Python without -O for the validation checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check", action="store_true", help="recompute and compare the saved tables (default)"
    )
    mode.add_argument("--write", action="store_true", help="regenerate the two CSV tables")
    parser.add_argument(
        "--audit",
        action="store_true",
        help="check all intervals by bisection and verify the paper’s numerical example",
    )
    parser.add_argument(
        "--source", type=Path, help="re-extract both panels from the original PDF with Poppler"
    )
    args = parser.parse_args()
    path = ROOT / "data/release.csv"
    assert (
        hashlib.sha256(path.read_text().encode()).hexdigest()
        == "0785531976381b88acf00c0b3036663e7cd18f4967e25a25450b2e18fa868765"
    )
    if args.source:
        from data.read_release import panels

        extracted = list(panels(args.source))
        expected = list(csv.reader(path.read_text().splitlines()))[1:]
        assert [list(map(str, x)) for x in extracted] == expected, (
            "Source differs from data/release.csv"
        )
        print("PASS 6 decompositions re-extracted from Boston Fed 17–15")
    inputs = list(csv.DictReader(path.read_text().splitlines()))
    rows = [run(row) for row in inputs]
    assert len(rows) == 6
    assert all(r["zero_robust_decision"] == "includes" for r in rows)
    assert rows[1]["full_robust_decision"] == "above" and rows[3]["full_robust_decision"] == "below"
    print("Network shares (%). Nominal 95% sets and rounding at 70%.")
    print("Spec  Network  Weights  Share  Union  Zero  Recovered  Rounding  Compatible")
    for r in rows:
        print(
            r["spec"],
            r["network"],
            r["weights"],
            f"{100 * r['share']:.2f}",
            *(
                f"[{100 * r[c + '_L']:.2f},{100 * r[c + '_U']:.2f}]"
                for c in ("marginal_union", "zero", "full")
            ),
            r["full_robust_decision"],
            r["compatible_robust_decision"],
        )

    paper = []
    for r in rows:
        rec = dict(network=r["network"], weights=r["weights"], share=f"{r['share'] * 100:.1f}")
        for key in ("marginal_union", "zero", "full"):
            for end in ("L", "U"):
                k = key + "_" + end
                rec[k] = f"{100 * r[k]:.1f}"
        paper.append(rec)
    if args.audit:
        from tests.independent import check

        check(inputs, rows, paper)
    for name, records in [("results.csv", rows), ("table1.csv", paper)]:
        path = ROOT / "results" / name
        output = render(records)
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(output.encode())
            print("Wrote", name)
        else:
            assert path.read_bytes() == output.encode(), f"{name} differs from regenerated table"
            print("PASS", name, "reproduced byte for byte")


if __name__ == "__main__":
    main()
