"""Independently parse both raw panels and recompute each retained block."""

import csv
import math
import re
import tarfile
from decimal import Decimal
from pathlib import Path

import numpy as np
from scipy.spatial.distance import pdist

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
OUT = ROOT / "results"
H = 12000


def close(a, b):
    assert math.isclose(a, b, abs_tol=2e-8, rel_tol=2e-9), (a, b)


def checkcsv(file, keys, expected):
    with open(OUT / (file + ".csv"), encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    seen = set()
    for row in rows:
        key = tuple(row[k] for k in keys)
        assert key in expected and key not in seen, (file, key)
        seen.add(key)
        for k, a in expected[key].items():
            b = row[k]
            if isinstance(a, (bool, np.bool_, str, int)):
                assert str(a) == b, (file, key, k, str(a), b)
            else:
                close(float(a), float(b))
    assert len(seen) == len(expected), (file, len(seen), len(expected))


def projected(p):
    # 3D tangent basis with chord-preserving radial distance.
    def xyz(lat, lon):
        phi, lam = map(math.radians, [lat, lon])
        return np.array(
            [math.cos(phi) * math.cos(lam), math.cos(phi) * math.sin(lam), math.sin(phi)]
        )

    z = xyz(39, -96)
    E = np.cross([0, 0, 1.0], z)
    E /= np.linalg.norm(E)
    N = np.cross(z, E)

    def f(lat, lon):
        a = xyz(float(lat), float(lon))
        d = a - z
        plane = np.array([E @ d, N @ d])
        return 6371 * np.linalg.norm(d) * plane / np.linalg.norm(plane)

    return np.array([f(*r) for r in p])


def bls():
    with open(DATA / "CenPop2020_Mean_ST.txt", encoding="utf-8-sig") as f:
        states = {
            row["STATEFP"]: row
            for row in csv.DictReader(f)
            if row["STNAME"] not in {"Alaska", "District of Columbia", "Hawaii", "Puerto Rico"}
        }
    assert len(states) == 48
    codes = sorted(states, key=lambda k: states[k]["STNAME"])
    loc = projected([(states[i]["LATITUDE"], states[i]["LONGITUDE"]) for i in codes])
    months = {i: {} for i in codes}
    IDs = {}
    with open(DATA / "la.data.3.AllStatesS") as f:
        for line in f:
            rec = line.strip().split()
            match = re.fullmatch(r"LASST([0-9]{2})0{12}3", rec[0])
            if not match or match[1] not in states:
                continue
            sid = match[1]
            IDs[sid] = rec[0]
            m = int(rec[2][1:])
            if not 1 <= m <= 12:
                continue
            key = 12 * int(rec[1]) + m - 1
            if key < 12 * 1977 - 1 or key >= 12 * 2025:
                continue
            assert key not in months[sid]
            value = Decimal(rec[3]) * 10
            assert value == int(value)
            months[sid][key] = int(value)
    assert {len(d) for d in months.values()} == {577}
    checkcsv(
        "states",
        ["STATEFP"],
        {
            (str(int(k)),): dict(
                STNAME=states[k]["STNAME"],
                series=IDs[k],
                POPULATION=int(states[k]["POPULATION"]),
                LATITUDE=float(states[k]["LATITUDE"]),
                LONGITUDE=float(states[k]["LONGITUDE"]),
                x=x,
                y=y,
            )
            for k, (x, y) in zip(codes, loc)
        },
    )
    vals = {}

    for year in range(1977, 2025):
        d = np.array(
            [
                [months[i][m] - months[i][m - 1] for i in codes]
                for m in range(12 * year, 12 * (year + 1))
            ]
        )
        vals[year] = d / 10
    return loc, vals


def noaa():
    keys = {}
    with open(DATA / "ushcn-v2.5-stations.txt", encoding="latin-1") as f:
        for line in f:
            k, lat, lon, elev, state, *_ = line.split()
            assert k not in keys
            keys[k] = (float(lat), float(lon), state)
    ids = sorted(keys)
    assert len(ids) == 1218
    place = {st: i for i, st in enumerate(ids)}
    arr = np.full((2, 80, 12, len(ids)), np.nan)
    records = re.compile(rb"(.{6})(.)(.)(.)")
    for ch, name in enumerate(["tavg", "prcp"]):
        used = set()
        with tarfile.open(DATA / (name + ".tar.gz")) as tf:
            for member in tf:
                if not member.isfile():
                    continue
                k = Path(member.name).name.split(".")[0]
                assert k not in used
                used.add(k)
                dest = place[k]
                seen = set()
                for line in tf.extractfile(member):
                    assert line[:11].decode() == k
                    yr = int(line[12:16])
                    if not 1941 <= yr <= 2020:
                        continue
                    assert yr not in seen
                    seen.add(yr)
                    obs = records.findall(line[16:])
                    assert len(obs) == 12
                    for mon, (value, dm, qc, ds) in enumerate(obs):
                        v = int(value)
                        if dm == b"E" or qc.strip() or v == -9999 or (ch == 1 and v < 0):
                            continue
                        arr[ch, yr - 1941, mon, dest] = v
        assert used == set(keys)
    keep = np.isfinite(arr.reshape(2, 40, 2, 12, -1)).all((0, 2))

    dev = keep[:20].sum((0, 1))
    use = dev >= 216
    assert use.sum() == 1092
    sites = [k for k in ids if use[place[k]]]
    loc = projected([keys[k][:2] for k in sites])
    checkcsv(
        "network",
        ["station"],
        {
            (k,): dict(
                state=keys[k][2],
                lat=keys[k][0],
                lon=keys[k][1],
                complete_training_pairs=int(dev[place[k]]),
                x=x,
                y=y,
            )
            for k, (x, y) in zip(sites, loc)
        },
    )
    vals = {}
    for t in range(40):
        A = arr[:, 2 * t : 2 * t + 2, :, :][:, :, :, use]
        X = (A[0, 1] - A[0, 0]) / math.sqrt(20000)
        X[~keep[t][:, use]] = 0
        vals[1942 + 2 * t] = X
    return loc, vals


def moments(loc, vals):
    n = len(loc)
    ii, jj = np.triu_indices(n, 1)
    dc = np.column_stack([pdist(loc[:, [a]]) for a in range(2)])
    assert np.max(dc) < H / 2
    hi = dc.max(axis=1)
    lo = dc.min(axis=1)
    # Derive the estimator from the piecewise flat-top response.
    s = 1600
    a, b = hi / s, lo / s
    g = np.select(
        [a <= 1, a <= 2, a <= 3], [1.0, 1.0 + (a - 1) * (1 - b) / 2, (3 - a) * (3 - b) / 2], 0.0
    )
    tri = 1 + (g - 1) / (1 - 25 * s * s / H**2)
    diagL = 0.0
    Lw = np.zeros(len(ii))
    for b in [300, 1200, 4800]:
        diagL += 1 - (b / H) ** 2
        Lw += (np.maximum(0, b - hi) * np.maximum(0, b - lo)) / (b * b) - (b / H) ** 2
    result = {}
    for year, A in vals.items():
        w = math.fsum(float(np.sum(t)) ** 2 for t in A) / (12 * n)
        c = (A.T @ A) / (12 * n)
        pairs = 2 * c[ii, jj]
        diag = np.trace(c)
        close(w, diag + pairs.sum())
        result[year] = (w, diag + tri @ pairs, diagL * diag + Lw @ pairs)
    return result


def run():
    blocks = {}
    summaries = {}
    for name, loader, cut in [("Temperature", noaa, 1980), ("Unemployment", bls, 2004)]:
        values = moments(*loader())
        training = [(w - t) / scale for year, (w, t, scale) in values.items() if year <= cut]
        coef = math.fsum(training) / len(training)
        use = sorted(values)[-10:]
        for year, (w, t, scale) in values.items():
            role = "test" if year in use else "train" if year <= cut else "unused"
            blocks[name, str(year)] = dict(
                W=w,
                T1600=t,
                L=scale,
                role=role,
                corrected=t + scale * coef if year in use else "",
            )
        for condition, years in [("all", use), ("exclude_2020", [i for i in use if i != 2020])]:
            if condition == "exclude_2020" and name == "Temperature":
                continue
            denom = math.fsum(values[i][0] for i in years)

            def error(c):
                return (
                    100
                    * math.fsum(
                        abs(values[i][0] - values[i][1] - c * values[i][2]) for i in years
                    )
                    / denom
                )

            share = 100 * values[2020][0] / denom if 2020 in years else 0.0
            summaries[name, condition] = dict(
                blocks=len(years),
                sum_W=denom,
                coefficient=coef,
                raw_pct=error(0),
                corrected_pct=error(coef),
                share_2020_pct=share if name == "Unemployment" else "",
            )
    checkcsv("blocks", ["panel", "end"], blocks)
    checkcsv("historical", ["panel", "sample"], summaries)
    print(
        "PASS 1,092 station and 48 state records, 88 blocks and three historical comparisons",
        flush=True,
    )
