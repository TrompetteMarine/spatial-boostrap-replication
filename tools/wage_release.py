"""Rebuild the aggregate wage inputs from the official CFM Econometrica archive."""

import argparse
import csv
import hashlib
import io
import struct
import zipfile
from fractions import Fraction
from pathlib import Path

import numpy as np
import pandas as pd

ARCHIVE_SHA256 = "fc23624fb148cdfd8f061a1bf0fbc0d38ccae645ebd789341187ac5d0cc89107"
FILES = {1979: "Data/un79rw.dta", 1988: "Data/cps88.dta"}
PROBABILITIES = (Fraction(1, 3), Fraction(1, 100))


def read_wave(raw):
    # Stata 110 and 111 share the record layout. Update the version byte and
    # translate the five numeric type codes to the format pandas accepts.
    data = bytearray(raw)
    assert data[:4] == b"n\2\1\0"
    n = struct.unpack_from("<H", data, 4)[0]
    types = data[109 : 109 + n]
    assert set(types) <= set(b"bilfd")
    data[0] = 111
    data[109 : 109 + n] = types.translate(bytes.maketrans(b"bilfd", bytes(range(251, 256))))
    return pd.read_stata(
        io.BytesIO(data), columns=["wage", "eweight", "female", "union"], convert_categoricals=False
    )


def sample(frame, sex, year):
    subset = frame.loc[frame["female"] == sex]
    wage = subset["wage"].to_numpy(float)
    if year == 1988:
        # Match the CFM multiplier and Stata's single-precision wage storage.
        wage = (wage * 0.631).astype("float32").astype(float)
    weights = subset["eweight"].to_numpy(float) * 2**18
    code = subset["union"].to_numpy()
    assert set(code) == {0, 1} and np.all(wage > 0)
    assert np.all(weights > 0) and np.array_equal(weights, weights.astype("int64"))
    return np.log(wage), weights.astype("int64"), code.astype("int64")


def pooled_grid(samples):
    logs, weights = [np.concatenate(v) for v in list(zip(*samples, strict=True))[:2]]
    order = np.argsort(logs)
    assert 1000 * int(weights.sum()) < 2**63
    indices = np.searchsorted(1000 * weights[order].cumsum(), np.arange(10, 991) * weights.sum())
    return np.unique(logs[order[indices]])


def readings(grid, logs, weights, code):
    bins = np.zeros((len(grid) + 1, 2), dtype="int64")
    np.add.at(bins, (grid.searchsorted(logs), code), weights)
    total = int(weights.sum())
    for left, right in bins.cumsum(axis=0)[:-1]:
        a, b = Fraction(int(left), total), Fraction(int(right), total)
        q0 = (a - b) ** 2 / 4
        yield [q0] + [(1 - p) * q0 + p * (1 - p) * (a + b) ** 2 / 4 for p in PROBABILITIES]


def benchmark(raw, grid):
    # Read only the first two (observed) columns of the Mata fputmatrix output.
    assert len(raw) == 38517 and raw[50:55] == b"MAT\0R"
    assert struct.unpack_from("<II", raw, 55) == (961, 5)
    values = np.frombuffer(raw, dtype="<d", count=961 * 5, offset=63).reshape(961, 5)[:, :2]
    indices = np.searchsorted(grid, values - 1e-12)
    assert np.allclose(grid[indices], values, atol=1e-12, rtol=0)
    return indices + 1


def build(archive, destination):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Unexpected CFM supplement. Check the original ZIP digest.")
    destination.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as source:
        waves = {year: read_wave(source.read(name)) for year, name in FILES.items()}
        assert [len(frame) for frame in waves.values()] == [38394, 144750]
        grids = {}
        with (destination / "release.csv").open("x", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(["group", "year", "rank", "q0", "q_third", "q_hundredth"])
            for sex, group in enumerate(("men", "women")):
                samples = {year: sample(frame, sex, year) for year, frame in waves.items()}
                grids[group] = pooled_grid(samples.values())
                for year, data in samples.items():
                    for rank, row in enumerate(readings(grids[group], *data), 1):
                        writer.writerow([group, year, rank, *row])
        with (destination / "grid.csv").open("x", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(["group", "rank", "log_wage"])
            for group, grid in grids.items():
                writer.writerows((group, i, f"{x:.12f}") for i, x in enumerate(grid, 1))
        # Open the CFM benchmark only after the release and grid are fixed.
        with (destination / "reference.csv").open("x", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(["group", "tau_milli", "rank1979", "rank1988"])
            for group, grid in grids.items():
                ranks = benchmark(source.read(f"Results/{group}_logit"), grid)
                writer.writerows((group, tau, *pair) for tau, pair in enumerate(ranks, 20))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("destination", type=Path, help="empty output directory")
    args = parser.parse_args()
    build(args.archive, args.destination)
