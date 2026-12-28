"""Generate spatial variance summaries, then read the separate CFM benchmark.

Usage: python tools/extract_cfm.py 10582_data_and_programs_0.zip NEW_DIRECTORY
Only Data/*.dta and public spatial coordinates enter the release.
No Stata code is executed. All kernel products use integer arithmetic.
"""

import argparse
import csv
import hashlib
import io
import struct
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

SHA = "fc23624fb148cdfd8f061a1bf0fbc0d38ccae645ebd789341187ac5d0cc89107"
H = 50400
WIDTHS = [32, 40, 48, 56, 4200, 8400, 12600, 16800, 25200]
# US Census state codes in order of increasing FIPS, see data/SOURCES.md
CODES = [
    63,
    94,
    86,
    71,
    93,
    84,
    16,
    51,
    53,
    59,
    58,
    95,
    82,
    33,
    32,
    42,
    47,
    61,
    72,
    11,
    52,
    14,
    34,
    41,
    64,
    43,
    81,
    46,
    88,
    12,
    22,
    85,
    21,
    56,
    44,
    31,
    73,
    92,
    23,
    15,
    57,
    45,
    62,
    74,
    87,
    13,
    54,
    91,
    55,
    35,
    83,
]
FILES = ["Data/un79rw.dta", "Data/cps88.dta"]
YEARS = [1979, 1988]
GROUPS = ["men", "women"]


def microdata(raw):
    # Stata 7 uses ASCII numeric type codes. Adapt the in-memory header for
    # pandas' 7SE reader. No strings or extended missing values in these inputs.
    b = bytearray(raw)
    assert b[:4] == b"n\2\1\0"
    nvar = struct.unpack_from("<H", b, 4)[0]
    types = b[109 : 109 + nvar]
    assert set(types) <= set(b"bilfd")
    b[0] = 111
    b[109 : 109 + nvar] = types.translate(bytes.maketrans(b"bilfd", bytes(range(251, 256))))
    return pd.read_stata(io.BytesIO(b), convert_categoricals=False)


def state_kernels():
    from panels import project

    frame = pd.read_csv(ROOT / "data/CenPop2020_Mean_ST.txt")
    frame = frame.loc[frame.STATEFP <= 56].sort_values("STATEFP").copy()
    assert len(frame) == len(set(CODES)) == 51
    project(frame, "LATITUDE", "LONGITUDE")
    u, v = [
        np.abs(
            np.subtract.outer(
                np.rint(frame[j].to_numpy()).astype(int), np.rint(frame[j].to_numpy()).astype(int)
            )
        )
        for j in ("x", "y")
    ]
    ds = np.unique(np.maximum(u, v))
    print("First two positive distances and maximum (km)", ds[1], ds[2], ds[-1])
    assert ds[1] < 32 and 56 < ds[2] and ds[-1] < 8400
    for b in WIDTHS:
        assert H % b == 0 and 2 * b <= H
        # Coefficients over b^2 H^2, evaluated as Python integers.
        yield (
            np.maximum(b - u, 0).astype(object) * np.maximum(b - v, 0).astype(object) * H**2 - b**4
        )


def wave(x, sex, year):
    y = x.loc[x.female == sex]
    assert set(y.state) == set(CODES)
    wages = y.wage.to_numpy(float)
    if year == 1988:
        wages = (wages * 0.631).astype("f").astype(float)
    weights = y.eweight.to_numpy(float) * 2**18
    assert np.all(weights > 0) and (weights == weights.astype("int64")).all()
    return np.log(wages), weights.astype("int64"), y.state.to_numpy()


def pooled(waves):
    y, w = (np.concatenate(z) for z in list(zip(*waves))[:2])
    ix = np.argsort(y)
    assert 1000 * int(w.sum()) < 2**63
    return np.unique(y[ix[np.searchsorted(1000 * w[ix].cumsum(), np.arange(10, 991) * w.sum())]])


def release(grid, field, kernels):
    y, w, state = field
    m = np.zeros((len(grid) + 1, 51), dtype=np.int64)
    np.add.at(m, (grid.searchsorted(y), pd.Index(CODES).get_indexer(state)), w)
    a = m.cumsum(axis=0)[:-1].astype(object)
    # x_i = sqrt(51) times the state contribution. n cancels from each Q.
    total = int(w.sum())
    values = []
    for b, k in zip(WIDTHS, kernels, strict=True):
        den = (total * b * H) ** 2
        q = ((a @ k) * a).sum(axis=1)
        assert min(q) >= 0
        values.append([round(Fraction(t * 10**16, den)) for t in q])
        if b == 8400:
            # Independent pointwise check using the unrounded large triple below.
            first = q.copy()
        if b == 16800:
            second = q.copy()
        if b == 25200:
            assert np.all(18 * (first - 2 * second + q) == 11 * (a.sum(axis=1) * 8400 * H) ** 2)
    return zip(*values, strict=True)


def reference(raw, grid):
    # Mata fputmatrix, rows are taus .020,...,.980, columns 1:2 are observed.
    assert len(raw) == 38517 and raw[50:55] == b"MAT\0R"
    assert struct.unpack_from("<II", raw, 55) == (961, 5)
    y = np.frombuffer(raw, dtype="<d", count=961 * 5, offset=63).reshape(961, 5)[:, :2]
    idx = np.searchsorted(grid, y - 1e-12)
    assert np.allclose(grid[idx], y, atol=1e-12, rtol=0)
    return idx + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if hashlib.sha256(args.archive.read_bytes()).hexdigest() != SHA:
        raise ValueError("Unexpected Econometrica supplement")
    out = args.destination
    out.mkdir(exist_ok=False)
    kernels = list(state_kernels())
    grids = []
    with zipfile.ZipFile(args.archive) as z:
        datasets = [microdata(z.read(f)) for f in FILES]
        assert [len(x) for x in datasets] == [38394, 144750]
        for sex, g in enumerate(GROUPS):
            waves = [wave(x, sex, year) for x, year in zip(datasets, YEARS, strict=True)]
            grid = pooled(waves)
            grids.append(grid)
            print(g, len(grid), "thresholds, samples", [len(w[0]) for w in waves])
            for year, x in zip(YEARS, waves, strict=True):
                with (out / f"cfm_{g}_{year}.csv").open("x", newline="") as f:
                    writer = csv.writer(f, lineterminator="\n")
                    writer.writerow(["rank"] + [f"q{b}" for b in WIDTHS])
                    for j, row in enumerate(release(grid, x, kernels), 1):
                        writer.writerow([j, *row])
        # Only after all four archives close, open the independent results files.
        for g, grid in zip(GROUPS, grids, strict=True):
            with (out / f"cfm_{g}_grid.csv").open("x", newline="") as f:
                writer = csv.writer(f, lineterminator="\n")
                writer.writerow(["rank", "log_wage"])
                writer.writerows((i, f"{v:.12f}") for i, v in enumerate(grid, 1))
            idx = reference(z.read("Results/" + g + "_logit"), grid)
            with (out / f"cfm_{g}_reference.csv").open("x", newline="") as f:
                writer = csv.writer(f, lineterminator="\n")
                writer.writerow(["tau_milli", "rank1979", "rank1988"])
                writer.writerows((i, *v) for i, v in enumerate(idx, 20))


if __name__ == "__main__":
    main()
