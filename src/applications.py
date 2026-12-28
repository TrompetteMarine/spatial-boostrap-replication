"""Two public releases. The Boulder calendar and Canadian survey are distinct designs."""

import csv
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
CONTRAST = ROOT / "tests/fixtures/boulder_contrast.csv"
PROVINCES = "NL PE NS NB QC ON MB SK AB BC".split()


def read(path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def contrasts(path=CONTRAST):
    values = {int(r["day"]): F(r["amplitude"]) for r in read(path)}
    if sorted(values) != [*range(1, 91), *range(121, 181)]:
        raise ValueError("Unexpected support of the Boulder witness")
    return [values.get(t, F(0)) for t in range(1, 366)]


def boulder(out):
    x = contrasts()
    curves = []
    obs = read(DATA / "boulder.csv")
    v = {int(r["days"]): F(r["variance"]) for r in obs}
    assert sorted(v) == list(range(1, 31)) and len(obs) == 30
    # Conditional variance equals 4/5 times the sum of squared block amplitudes.
    for b, value in v.items():
        sums = [sum(x[t : t + b]) for t in range(0, 365, b)]
        z = F(4, 5) * sum(s * s for s in sums)
        error = abs(value - z)
        assert error < F(1, 20000)
        bound = F(5, 4) * len(sums) * (value + F(1, 20000))
        curves.append(
            dict(
                days=b,
                blocks=len(sums),
                printed=f"{float(value):.4f}",
                both_witnesses=f"{float(z):.17f}",
                abs_residual=f"{float(error):.17f}",
                upper_four_year_dispersion=f"{float(bound):.7f}",
            )
        )
    write(out / "boulder.csv", curves)

    # Sensitivity only. The regression uses the authors' continuous boundary proxy.
    fits = []
    for widths in [(10, 20, 30), (10, 15, 20), (15, 20, 30), tuple(range(10, 31))]:
        a = 365 / np.array(widths, dtype=float) - 1
        for degree in (1, 2):
            weights = np.linalg.pinv(np.vander(a, degree + 1, increasing=True))[0] * 1.25
            estimate = weights @ np.array([float(v[b]) for b in widths])
            fits.append(
                dict(
                    widths="10-30" if len(widths) > 3 else "+".join(map(str, widths)),
                    degree=degree,
                    estimate=f"{estimate:.10f}",
                    rounding_bound=f"{np.abs(weights).sum() * 0.00005:.10f}",
                )
            )
    write(out / "boulder_fits.csv", fits)


def lfs(out):
    d = pd.read_csv(DATA / "lfs_july.csv")
    keys = ["outcome", "measure"]
    d["target"] = d["CA"] ** 2
    d["raw"] = (d[PROVINCES] ** 2).sum(axis=1)
    archive = d.loc[d.date < "2021-01"].copy()
    archive["gap"] = archive.target - archive.raw
    means = archive.groupby(keys).agg(archive=("target", "mean"), correction=("gap", "mean"))
    test = d.loc[d.date >= "2021-01", ["date", *keys, "target", "raw"]].join(
        means, on=keys, validate="many_to_one"
    )
    test["corrected"] = test.raw + test.correction
    cols = ["raw", "archive", "corrected"]
    for c in cols:
        test[c + "_ape"] = 100 * (test[c] / test.target - 1).abs()
    test.to_csv(out / "lfs_holdout.csv", index=False, float_format="%.12g")
    errs = [c + "_ape" for c in cols]
    agg = test.groupby(keys)[errs].mean()
    agg.loc[("all", "all"), :] = test[errs].mean().to_numpy()
    agg.to_csv(out / "lfs_summary.csv", float_format="%.12g")


def run(out):
    boulder(out)
    lfs(out)
