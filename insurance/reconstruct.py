"""Reconstruct the archived paid-loss bootstrap CV and verify from CAS lag-10 outcomes."""

import argparse
import csv
import hashlib
import subprocess
import sys
import urllib.request
from collections import Counter
from pathlib import Path

import numpy as np

# Cite Robbie Richter (2026) for the released coefficient of variation and
# bootstrap algorithm. Source of realised losses: Casualty Actuarial Society,
# Meyers and Shi (2011), original NAIC Schedule P loss reserving database.
base_url = "https://www.casact.org/sites/default/files/2021-04/"
commit = "ca80d22be1d1d2dab9b28ac8aa094c63a839c456"
digests = {
    "comauto_pos.csv": "3a9fa9d6cae8a40b9850b76bfa06bd8be66f855bffe1242d0b02b27130c52375",
    "medmal_pos.csv": "4fee1fa5b3e1bc56cd791e710e135d3c159283542e049b5fdf12ecd6c644c766",
    "othliab_pos.csv": "0a0773babb5f8e001c2ed985c8887db45fcfbb9b4d56dfdbe7bd93e87d45314f",
    "ppauto_pos.csv": "91ba5dc6d81d93136dc904549c5eb56532031438c9f0ab07cac16a5826ea2250",
    "prodliab_pos.csv": "a922336fecacd05b6eaa360db162f768bbcf391b95c75e91a1dee6910e435ff9",
    "wkcomp_pos.csv": "46f0388622941ab22148e7c15c6b137745cfd1dd396ba0e8b7bc73affda7c806",
}
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--repo",
    type=Path,
    default=root / "casengine",
    help="Richter source checkout, exact commit required",
)
parser.add_argument(
    "--raw", type=Path, default=root / "casorg", help="CAS files, downloaded if missing"
)
parser.add_argument("--out", type=Path, default=root / "paid.csv", help="destination CSV")
args = parser.parse_args()
if not __debug__:
    raise RuntimeError("Run without -O so validation checks are enabled.")
repo = args.repo.resolve()
raw = args.raw.resolve()
raw.mkdir(parents=True, exist_ok=True)
assert (
    subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    == commit
)
assert not subprocess.check_output(
    ["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=no"]
)
for name, sha in digests.items():
    item = raw / name
    if not item.exists():
        payload = urllib.request.urlopen(base_url + name, timeout=60).read()
        if hashlib.sha256(payload.replace(b"\r\n", b"\n")).hexdigest() != sha:
            raise ValueError(f"{name}: source changed, check the CAS edition")
        item.write_bytes(payload)
    assert hashlib.sha256(item.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == sha
sys.path.insert(0, str(repo))
sys.dont_write_bytecode = True
from reserving.bootstrap import odp_bootstrap  # noqa: E402
from reserving.data import company  # noqa: E402

actual = {}
for file in sorted(raw / name for name in digests):
    assert file.read_bytes().replace(b"\r\n", b"\n") == (
        repo / "data/raw" / file.name
    ).read_bytes().replace(b"\r\n", b"\n")
    print("CAS", file.name, hashlib.sha256(file.read_bytes()).hexdigest())
    with file.open(encoding="latin-1") as f:
        for row in csv.DictReader(f):
            if int(row["DevelopmentLag"]) != 10:
                continue
            key = (file.stem.split("_")[0], int(row["GRCODE"]))
            ay = int(row["AccidentYear"])
            assert int(row["DevelopmentYear"]) == ay + 9
            assert ay not in actual.setdefault(key, {})
            actual[key][ay] = float(next(v for k, v in row.items() if k.startswith("CumPaidLoss_")))
n = 2000
rows = []
alt = []
chain = []
with (repo / "reports/backtest_companies.csv").open() as f:
    releases = list(csv.DictReader(f))
assert len(releases) == 327
assert len({(r["lob"], r["grcode"]) for r in releases}) == 327
for i, row in enumerate(releases):
    lob, code = row["lob"], int(row["grcode"])
    key = lob, code
    tri = company(lob, code).paid
    b = odp_bootstrap(tri, n_sims=n, seed=7)
    latest = tri.latest.sum()
    z = latest + b.total
    mu = latest + b.total.mean()
    assert np.isclose(mu, z.mean(), rtol=1e-14)
    cv = float(row["boot_cv::paid"])
    err = abs(b.total_se / mu - cv)
    assert err < 1e-11, (key, err)
    assert set(actual[key]) == set(range(1988, 1998))
    a = sum(actual[key].values())
    assert a == float(row["target::paid"])
    assert np.isfinite(mu) and mu > 0
    # Sensitivity checks only. Neither alternative enters the coverage table.
    mu_alt = latest + odp_bootstrap(tri, n_sims=n, seed=8).total.mean()
    assert np.isfinite(mu_alt) and mu_alt != 0
    alt.append((1 - a / mu_alt) ** 2)
    chain.append((1 - a / float(row["cl_ult::paid"])) ** 2)
    e = 1 - a / mu
    x = (z - a) / (mu * np.sqrt(n))
    w = e * e
    q = cv * cv
    # Conditional multinomial weighting covariance n(I−P)/(n−1).
    w0 = x.sum() ** 2 / n
    q0 = n / (n - 1) * np.sum((x - x.mean()) ** 2)
    assert np.allclose([w, q], [w0, q0], atol=1e-14, rtol=1e-10)
    rows.append(
        dict(
            lob=lob,
            grcode=code,
            cv=cv,
            mean_boot_ultimate=mu,
            paid_lag10=a,
            e=e,
            W=w,
            Q=q,
            cv_abs_error=err,
            field_abs_error=max(abs(q - q0), abs(w - w0)),
        )
    )
    if (i + 1) % 50 == 0:
        print("confirmed", i + 1, flush=True)
with args.out.open("w", newline="", encoding="utf-8") as f:
    wri = csv.DictWriter(f, fieldnames=rows[0])
    wri.writeheader()
    wri.writerows(rows)
print(
    "Rows",
    len(rows),
    "groups",
    len(set(row["grcode"] for row in rows)),
    Counter(row["lob"] for row in rows),
)
print(
    "max CV residual",
    max(row["cv_abs_error"] for row in rows),
    "bit-wise identical",
    sum(row["cv_abs_error"] == 0 for row in rows),
    "max W,Q field identity residual",
    max(row["field_abs_error"] for row in rows),
)

w, q = (np.array([row[k] for row in rows]) for k in ["W", "Q"])
assert (w > q).sum() == 154
print("Absolute error above the released CV:", (w > q).sum())
print("Top three shares combined in sum of W squared:", sum(sorted(w * w)[-3:]) / sum(w * w))


def describe(label, losses):
    values = np.asarray(losses)
    ratio = np.mean(values**2) / np.mean(values) ** 2
    print(label, "theta", values.mean(), "RMS", np.sqrt(values.mean()), "moment ratio", ratio)
    return ratio


assert round(describe("Released simulation (seed 7)", w), 3) == 17.594
assert round(describe("New simulation (seed 8)", alt), 2) == 35.89
assert round(describe("Chain-ladder point forecast", chain), 2) == 11.01
