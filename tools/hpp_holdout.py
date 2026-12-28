"""Audit two held-out government sale aggregates using three new square readings.

Usage: python tools/hpp_holdout.py OCS_July_21.zip --output hpp_holdout.csv
Download links and interpretation are in docs/auctions.md.
"""

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from hpp import TABLE2, geoblocks, load_ocs, moments, validate

# U.S. Dept of the Interior, BOEM, Outer Continental Shelf Lease Sale Statistics,
# Table 2, Gulf of Mexico Oil & Gas Lease Offerings, PDF p. 10.
# https://www.boem.gov/sites/default/files/documents/about-boem/Swilertablecompletereport19DEC19_1.pdf
# date -> offering number, leased tracts, total bonus on leased tracts (nominal USD).
# Use the first sale in each paired year to infer deflation, then the second
# to check the implied aggregate in a distinct sale. Restrict to leased tracts.
BOEM = {
    541013: (1, 90, 116378476),
    541109: (2, 19, 23357029),
    620313: (9, 206, 177260305),
    620316: (10, 205, 268333397),
}
BOEM_HASH = "b3858788959bb722e27b33d0c4531309520a31a82013f692ad176ead40fb339b"


def crosscheck(path, x):
    """Check all public bid/tract/location fields independently of managed.txt."""
    data = {t: row for t, row in zip(x[:, 1], x, strict=True)}
    with ZipFile(path) as z:

        def rows(filename):
            for v in z.read(filename).decode("ascii").splitlines():
                if v.startswith("SaleDate"):
                    continue
                day, t = map(int, v.split()[:2])
                if day in TABLE2 and t in data:
                    assert day == data[t][0]
                    yield t, v

        tracts = set()
        repaired = 0
        for t, v in rows("tract79.txt"):
            u = v.strip().split("\t")
            if len(u) == 35:
                # The area and block fields are concatenated for three-letter areas.
                assert len(u[2]) == 7
                u.insert(3, u[2][3:])
                u[2] = u[2][:3]
                repaired += 1
            assert len(u) == 36
            assert int(u[16]) == data[t][7] and int(u[11]) == data[t][5]
            assert int(u[9]) == 6
            # 5/6 of predicted revenue minus costs, in tenths of real dollars.
            rev10 = round(float(u[34]) * 10)
            cost10 = round(float(u[35]) * 10)
            assert abs(5 * rev10 - 6 * cost10 - 60 * data[t][6]) <= 30
            tracts.add(t)
        assert repaired == 35
        bids = set()
        for t, v in rows("trbid79.txt"):
            if int(v[22:25]) == 1:
                assert float(v[25:40]) == data[t][7]
                bids.add(t)
        loc = set()
        for t, v in rows("trloc79.txt"):
            lon, lat = v.split()[-3:-1]
            assert round(float(lon) * 1e6) == data[t][2]
            assert round(float(lat) * 1e6) == data[t][3]
            loc.add(t)
        assert tracts == bids == loc == set(data)
    print(
        "PASS 1260 tract bids match trbid79.txt and tract79.txt, net revenues within $0.50, all coordinates match trloc79.txt"
    )


def square_reading(points, scores, denominator, b, H):
    """Exact X'K_b X. Coordinates and lengths use integer microdegrees."""
    assert 0 < 2 * b <= H
    total = 0
    for (x, y), a in zip(points, scores, strict=True):
        for (u, v), c in zip(points, scores, strict=True):
            dx, dy = abs(x - u), abs(y - v)
            dx, dy = min(dx, H - dx), min(dy, H - dy)
            overlap = max(b - dx, 0) * max(b - dy, 0)
            total += a * c * (H * H * overlap - b**4)
    return Fraction(total, len(scores) * denominator**2 * H**2 * b**2)


def triple(q1, q2, q3):
    return (q1 / 2 - 4 * q2 + 9 * q3 / 2) / Fraction(11, 36)


def holdout(x, date1, date2):
    def leased(day):
        a = x[(x[:, 0] == day) & (x[:, 5] == 0)]
        assert len(a) == BOEM[day][1]
        return a

    z1 = leased(date1)
    n0 = len(z1)
    _, _, nominal1 = BOEM[date1]
    _, n, nominal2 = BOEM[date2]
    total1 = sum(z1[:, 7].tolist())
    # The benchmark is frozen using the first sale and BOEM only.
    deflator = Fraction(total1, nominal1)
    center = Fraction(total1, n0 * 10**6)
    benchmark = (nominal2 * deflator / 10**6 - n * center) ** 2 / n
    z = leased(date2)
    total2 = sum(z[:, 7].tolist())
    assert abs(total2 / deflator - nominal2) < 2
    # Sizes chosen solely from the target coordinates, before computing scores.
    pts = z[:, 2:4].tolist()
    diam = int(np.ptp(z[:, 2:4], axis=0).max())
    s = ((diam + 999999) // 1000000) * 1000000
    H = 6 * s
    assert 0 < diam <= s
    scores = [n0 * bid - total1 for bid in z[:, 7].tolist()]
    denom = n0 * 10**6
    q = [square_reading(pts, scores, denom, k * s, H) for k in (1, 2, 3)]
    result = triple(*q)
    direct = Fraction(sum(scores) ** 2, n * denom**2)
    assert result == direct
    assert abs(result - benchmark) < Fraction(13, 10**6)
    # Sensitivity to the different, fixed-count HPP resampling rule.
    a = geoblocks(z)
    y = np.array(scores) / denom
    _, v = moments(a, y)
    _, v0 = moments(a, z[:, 7] / 1e6)
    np.testing.assert_allclose(v, v0, rtol=1e-12)
    return {
        "first_date": "19" + str(date1),
        "target_date": "19" + str(date2),
        "n_first": n0,
        "n_target": n,
        "first_nominal_usd": nominal1,
        "target_nominal_usd": nominal2,
        "first_real_usd": total1,
        "target_real_usd": total2,
        "factor": deflator,
        "center_real_m": center,
        "diameter_deg": Fraction(diam, 10**6),
        "s_deg": s // 10**6,
        "H_deg": H // 10**6,
        "Q_s": q[0],
        "Q_2s": q[1],
        "Q_3s": q[2],
        "triple": result,
        "W_direct": direct,
        "W_BOEM": benchmark,
        "absolute_gap": abs(result - benchmark),
        "implied_nominal_error_usd": total2 / deflator - nominal2,
        "neighborhood_Q": v / n,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--boem", type=Path, help="Check the original BOEM PDF digest if provided")
    parser.add_argument("--output", type=Path, default=Path("hpp_holdout.csv"))
    args = parser.parse_args()
    if args.boem and sha256(args.boem.read_bytes()).hexdigest() != BOEM_HASH:
        raise ValueError("BOEM edition checksum mismatch")
    x, a = load_ocs(args.archive)
    validate(x, a)
    crosscheck(args.archive, x)
    rows = [holdout(x, d, t) for d, t in [(541013, 541109), (620313, 620316)]]
    with args.output.open("w", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    k: f"{float(v):.12f}" if isinstance(v, (Fraction, float)) else v
                    for k, v in row.items()
                }
            )
    print("PASS both three-width reconstructions equal direct W in exact rational arithmetic")


if __name__ == "__main__":
    main()
