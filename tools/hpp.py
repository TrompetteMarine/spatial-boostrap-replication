"""Audit Penn State's public geocoded OCS tracts against HPP (2003).

Usage: python tools/hpp.py /path/to/OCS_July_21.zip [--write-tracts /tmp/hpp.csv]
Data: https://capcp.la.psu.edu/data-and-software/outer-continental-shelf-ocs-auction-data/
Direct ZIP: https://capcp.la.psu.edu/wp-content/uploads/sites/11/2020/07/OCS_July_21.zip
Source: Hendricks, Pinkse, Porter (2003), Review of Economic Studies 70, 115–145.
PDF: https://users.ssc.wisc.edu/~hendrick/publications/EmpiricalImplications.pdf

The algorithm below is an explicit reconstruction for all tracts in each
competition group. It is not a claim to have reproduced the unpublished sample
filters, finite Monte Carlo draws or printed rent estimates on p. 131.
"""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

import numpy as np

ZIP_HASH = "b362525d66649533dcf3390cfa195dfb5d0fedf05b05f3fcc53bf7c3e7ac5ae2"
TXT_HASH = "c71a0bea3ea4b306dc28c04f1df4973198f5632b91ce866b8d2d4d463b5717a6"
COLS = [
    "date",
    "tract",
    "lon_microdeg",
    "lat_microdeg",
    "potentials",
    "rejected",
    "net_revenue",
    "high_bid",
]
TABLE2 = {
    # Date, tracts, leased, accepted-tract net revenue, high bid in millions
    541013: (90, 90, 6.99, 4.49),
    541109: (19, 19, 0.46, 4.27),
    550712: (117, 117, 2.23, 3.14),
    600224: (173, 147, 21.61, 4.97),
    620313: (211, 206, 11.17, 2.47),
    620316: (210, 205, 9.69, 3.75),
    670613: (172, 158, 10.55, 7.80),
    680521: (141, 110, -0.87, 10.72),
    701215: (127, 119, 19.60, 15.18),
}
TABLE3 = [7, 45, 74, 115, 72, 94, 101, 138, 164, 189, 160, 85, 16]


def load_ocs(path):
    if sha256(path.read_bytes()).hexdigest() != ZIP_HASH:
        raise ValueError("archive checksum mismatch")
    with ZipFile(path) as z:
        raw = z.read("managed.txt")
    if sha256(raw).hexdigest() != TXT_HASH:
        raise ValueError("managed.txt checksum mismatch")
    records = raw.decode("ascii").split("NEXT>")[1:]
    assert len(records) == 4560
    data = {}
    neighbors = {}
    observed_max = {}
    for rec in records:
        a = rec.split()
        t = int(a[1])
        i = 32 + int(a[31])  # after list of other bids on this tract
        k = int(a[i])
        block = [t] + [int(s) for s in a[i + 1 : i + 1 + k]]
        assert len(set(block)) == k + 1
        bid = int(a[16])
        # Some actual high bids appear only as maximum rivals in managed.txt.
        row = (
            int(a[0]),
            t,
            round(float(a[4]) * 1e6),
            round(float(a[5]) * 1e6),
            int(a[-5]),
            int(a[2]),
            int(a[19]),
            max(bid, int(a[27])),
        )
        assert data.setdefault(t, row) == row
        assert neighbors.setdefault(t, block) == block
        observed_max[t] = max(observed_max.get(t, 0), bid)
    ids = sorted(data)
    assert len(ids) == 1260
    assert sum(observed_max[t] < data[t][-1] for t in ids) == 10
    x = np.asarray([data[t] for t in ids], dtype=np.int64)
    ix = {t: j for j, t in enumerate(ids)}
    observed = np.zeros((len(ids), len(ids)), dtype=bool)
    for i, t in enumerate(ids):
        observed[i, [ix[s] for s in neighbors[t]]] = True
    return x, observed


def geoblocks(x, half_lon=115750, half_lat=101250):
    """HPP p. 126 uses 2.5 × (0.0463, 0.0405) degrees and no later sales."""
    return (
        (x[:, 0, None] >= x[None, :, 0])
        & (np.abs(x[:, 2, None] - x[None, :, 2]) <= half_lon)
        & (np.abs(x[:, 3, None] - x[None, :, 3]) <= half_lat)
    )


def validate(x, observed):
    a = geoblocks(x)
    assert np.array_equal(a, observed)
    assert a.sum() == 13000
    assert np.sum((geoblocks(x, 115800, 101200) != a).any(axis=1)) == 5
    assert np.array_equal(np.bincount(x[:, 4]), TABLE3)
    for date, published in TABLE2.items():
        y = x[x[:, 0] == date]
        accepted = y[y[:, 5] == 0]
        got = (
            len(y),
            len(accepted),
            round(accepted[:, 6].mean() / 1e6, 2),
            round(y[:, 7].mean() / 1e6, 2),
        )
        assert got == published, (date, got, published)
    assert round(x[:, 7].mean() / 1e6, 2) == 6.19
    assert round(x[x[:, 5] == 0, 6].mean() / 1e6, 2) == 10.48
    print("PASS 4560 bids, 1260 tracts, 13 competition counts, nine sales, 13000 block incidences")
    return a


def distribution(a, mode):
    """HPP Appendix C literally draws the CDF value closest to the uniform.

    The generalized inverse CDF (mode='inverse') is a sensitivity variant.
    """
    w = 1.0 / a.sum(axis=1)
    w /= w.sum()
    if mode == "nearest":
        c = np.cumsum(w)
        return np.diff(np.r_[0.0, (c[1:] + c[:-1]) / 2, 1.0])
    if mode == "inverse":
        return w
    raise ValueError(mode)


def moments(a, values, mode="nearest"):
    """Exact conditional moments of a fixed-size resampled sum, up to float error.

    Blocks start with center j then the remaining IDs in ascending order.
    With r records still needed, use u=min(r, |A_j|) records of j's block.
    Conditional total mean is the prefix sum plus the mean at r-u.
    Conditional variance is the variance at r-u. Average using total variance.
    """
    n = len(values)
    size = a.sum(axis=1)
    p = distribution(a, mode)
    prefix = np.zeros((n, size.max() + 1))
    idx = np.arange(n)
    for j in idx:
        block = np.r_[j, idx[a[j] & (idx != j)]]
        prefix[j, 1 : 1 + len(block)] = np.cumsum(values[block])
    m = np.zeros(n + 1)
    v = np.zeros(n + 1)
    for r in range(1, n + 1):
        u = np.minimum(size, r)
        cond = prefix[idx, u] + m[r - u]
        m[r] = p @ cond
        v[r] = p @ (v[r - u] + (cond - m[r]) ** 2)
    return m[n], v[n]


def check():
    # Exhaustive two-site control. First block covers both, second only itself.
    a = np.array([[True, True], [False, True]])
    x = np.array([2.0, 3.0])
    for mode, p in [("nearest", 2 / 3), ("inverse", 1 / 3)]:
        # Draw (0), (1,0) both sum to 5; draw (1,1) sums to 6.
        q = (1 - p) ** 2
        np.testing.assert_allclose(moments(a, x, mode), [5 + q, q * (1 - q)])


def report(x, a):
    check()
    for name, low, high, printed, printed_se in [
        ("low", 1, 6, 3.75, 1.73),
        ("high", 7, 12, 3.65, 2.89),
    ]:
        mask = (x[:, 4] >= low) & (x[:, 4] <= high)
        z = x[mask]
        b = a[np.ix_(mask, mask)]
        rent = (z[:, 6] - z[:, 7]) / 1e6
        n = len(rent)
        assert np.array_equal(b, geoblocks(z))
        print(
            f"{name} tracts={n} incidences={b.sum()} mean={rent.mean():.9f} HPP={printed} HPP_SE={printed_se}"
        )
        for mode in ("nearest", "inverse"):
            m, v = moments(b, rent, mode)
            unit = np.ones(n) / np.sqrt(n)
            m1, v1 = moments(b, rent + unit, mode)
            np.testing.assert_allclose([m1 - m, v1], [np.sqrt(n), v], rtol=1e-11)
            print(
                f"  {mode} boot_mean={m / n:.8f} boot_se={np.sqrt(v) / n:.8f} Q={v / n:.8f} W={rent.sum() ** 2 / n:.8f}"
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write-tracts", type=Path)
    args = parser.parse_args()
    x, observed = load_ocs(args.archive)
    a = validate(x, observed)
    report(x, a)
    if args.write_tracts:
        with args.write_tracts.open("w", newline="", encoding="ascii") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(COLS)
            writer.writerows(x)


if __name__ == "__main__":
    main()
