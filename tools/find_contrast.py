"""Optional numerical search for the Boulder example, separate from verification.

The release bundles an exact rational witness. Different BLAS builds may give
different feasible paths, so the search never overwrites that witness.
"""

import argparse
import csv
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

ROOT = Path(__file__).resolve().parents[1]
UNIT = 10**8


def search(output):
    with (ROOT / "data/boulder.csv").open() as f:
        v = np.array([float(r["variance"]) for r in csv.DictReader(f)])
    days = np.r_[0:90, 120:180]
    kernels = np.array([np.equal.outer(days // b, days // b) for b in range(1, 31)], dtype=float)
    segments = np.vstack([days < 90, days >= 120]).astype(float)

    def errors(x):
        return np.r_[0.8 * (kernels @ x @ x) - v, segments @ x - 0.28]

    def jac(x):
        return np.vstack([1.6 * (kernels @ x), segments])

    start = np.random.default_rng(42).normal(0.004, 0.020, len(days)).clip(-0.04, 0.04)
    fit = least_squares(
        errors,
        start,
        bounds=(-0.043, 0.043),
        jac=jac,
        gtol=1e-12,
        ftol=1e-12,
        xtol=1e-12,
        max_nfev=1000,
    )
    x = np.rint(np.round(fit.x, 8) * UNIT).astype(np.int64)
    for i, mask in zip([0, 90], segments.astype(bool), strict=True):
        x[i] += 28_000_000 - x[mask].sum()
    if np.max(abs(x)) >= 4_400_000 or np.max(abs(errors(x / UNIT))) >= 0.00005:
        raise RuntimeError("The search did not give a feasible witness.")
    with output.open("x", encoding="utf-8", newline="") as f:
        f.write("day,amplitude\n")
        for day, z in zip(days + 1, x, strict=True):
            f.write(f"{day},{z / UNIT:.8f}\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    search(p.parse_args().output)
