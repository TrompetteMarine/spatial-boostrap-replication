"""Check every CFM reading by integrating the exact window membership sets.

Usage: python tools/check_cfm.py 10582_data_and_programs_0.zip
Uses only the Python standard library. Run with assertions enabled."""

import csv
import math
import struct
import sys
import zipfile
from bisect import bisect_left as lb
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2 or not __debug__:
    raise SystemExit(__doc__)
source = Path(sys.argv[1])
D = ROOT / "data"


def records(path):
    with (D / path).open(encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


# STATECENSUS mapping by groups in March 1983 Census codebook
blocks = [
    "Maine,New Hampshire,Vermont,Massachusetts,Rhode Island,Connecticut",
    "New York,New Jersey,Pennsylvania",
    "Ohio,Indiana,Illinois,Michigan,Wisconsin",
    "Minnesota,Iowa,Missouri,North Dakota,South Dakota,Nebraska,Kansas",
    "Delaware,Maryland,District of Columbia,Virginia,West Virginia,North Carolina,South Carolina,Georgia,Florida",
    "Kentucky,Tennessee,Alabama,Mississippi",
    "Arkansas,Louisiana,Oklahoma,Texas",
    "Montana,Idaho,Wyoming,Colorado,New Mexico,Arizona,Utah,Nevada",
    "Washington,Oregon,California,Alaska,Hawaii",
]
code = {
    state: i * 10 + j
    for i, names in enumerate(blocks, 1)
    for j, state in enumerate(names.split(","), 1)
}
locations = {}


def proj(lat, lon):
    r = 6371
    p = math.radians(lat)
    level = math.radians(lon + 96)
    a = math.radians(39)
    # Rotate to a new north pole and use the chord length as projected radius.
    z = math.cos(p) * math.cos(level) * math.cos(a) + math.sin(p) * math.sin(a)
    az = math.atan2(
        math.cos(p) * math.sin(level),
        math.sin(p) * math.cos(a) - math.cos(p) * math.cos(level) * math.sin(a),
    )
    d = r * math.sqrt(2 - 2 * z)
    return round(d * math.sin(az)), round(d * math.cos(az))


for r in records("CenPop2020_Mean_ST.txt"):
    if r["STNAME"] in code:
        locations[code[r["STNAME"]]] = proj(float(r["LATITUDE"]), float(r["LONGITUDE"]))
assert len(locations) == 51
ds = sorted(
    {max(abs(a - x), abs(b - y)) for a, b in locations.values() for x, y in locations.values()}
)
print("Geometry", ds[:4], ds[-1])


def parse(raw):
    k, n = struct.unpack_from("<Hi", raw, 4)
    assert raw[:4] == bytes([110, 2, 1, 0])
    names = [
        raw[109 + k + i * 33 : 109 + k + (i + 1) * 33].rstrip(b"\0").decode() for i in range(k)
    ]
    types = raw[109 : 109 + k].decode().replace("i", "h").replace("l", "i")
    stride = struct.calcsize("<" + types)
    start = len(raw) - n * stride
    assert start == 109 + 162 * k + 7 and raw[start - 5 : start] == bytes(5)
    a, b, c, d = [names.index(s) for s in ("female", "state", "wage", "eweight")]
    for row in struct.iter_unpack("<" + types, raw[start:]):
        yield row[a], row[b], row[c], row[d]


def mass(z, idx, sex):
    path = ["Data/un79rw.dta", "Data/cps88.dta"][idx]
    x = defaultdict(Counter)
    for gender, state, wage, w in parse(z.read(path)):
        if gender != sex:
            continue
        if idx:
            wage = struct.unpack("<f", struct.pack("<f", wage * 0.631))[0]
        assert wage > 0 and w > 0 and state in locations
        assert (w * 262144).is_integer()
        x[math.log(wage)][state] += int(w * 262144)
    return x


def masses(x):
    return Counter({level: sum(w.values()) for level, w in x.items()})


def pooled(p):
    levels = sorted(p)
    ticks = list(accumulate(1000 * p[level] for level in levels))
    return sorted(set(levels[lb(ticks, i * sum(p.values()))] for i in range(10, 991)))


H = 50400


def partitions(b, axis):
    # Positions t on [0,H) at which membership in [t,t+b) changes
    edges = sorted(
        {0, H}
        | {c[axis] % H for c in locations.values()}
        | {(c[axis] - b) % H for c in locations.values()}
    )
    return [
        (t - s, set(k for k, c in locations.items() if 0 < (2 * c[axis] - s - t) % (2 * H) < 2 * b))
        for s, t in zip(edges, edges[1:])
    ]


def pieces(b):
    # Aggregate the exact areas of distinct sets of states in the window.
    out = Counter()
    for dx, A in partitions(b, 0):
        for dy, B in partitions(b, 1):
            out[tuple(sorted(A & B))] += dx * dy
    assert sum(out.values()) == H**2
    return out


widths = [32, 40, 48, 56, 4200, 8400, 12600, 16800, 25200]
sets = {b: pieces(b) for b in widths}
print("Number of unique window contents (incl empty)", [len(sets[b]) for b in widths], flush=True)


def exact(buf, den, b):
    mu = sum(buf.values())
    second = sum(area * sum(buf[k] for k in states) ** 2 for states, area in sets[b].items())
    return Fraction(second * H**2 - (mu * b * b) ** 2, (H * b * den) ** 2)


def match(rows, group, year, truth):
    # integer common denominators, single pass first-crossing algorithm
    for name, bs, weights, den in [
        ("wide", [8400, 16800, 25200], [18, -144, 162], 11),
        ("intermediate", [4200, 8400, 12600], [72, -576, 648], 119),
        (
            "local",
            [32, 40, 48, 56],
            [H**2 * w**2 * sgn for w, sgn in zip([32, 40, 48, 56], [1, -3, 3, -1])],
            6 * 8**3 * (4 * 32 + 6 * 8),
        ),
    ]:
        for d in [4, 6, 8, 10, 12, 14, 16]:
            unit = 10 ** (16 - d)
            score = [
                sum(w * ((int(row["q" + str(b)]) + unit // 2) // unit) for w, b in zip(weights, bs))
                for row in rows
            ]
            risks = sum(abs(w) for w in weights) * (unit + (unit != 1))
            thr = [2 * j * j * 10**10 * den for j in range(20, 981)]

            def solve(s):
                out = []
                for i, v in enumerate(score, 1):
                    while len(out) < 961 and 2 * v * unit + s >= thr[len(out)]:
                        out.append(i)
                return out + [None] * (961 - len(out))

            pred = solve(0)
            nl, nr = solve(risks), solve(-risks)
            certify = (
                0
                if name == "intermediate"
                else sum(level is not None and level == r for level, r in zip(nl, nr))
            )
            hits = sum(a == b for a, b in zip(pred, truth))
            check = tab[group, str(year), name, str(d)]
            assert (hits, certify, pred.count(None)) == tuple(
                int(check[key]) for key in ["matched", "certified", "no_crossing"]
            ), [name, d, hits, certify, pred.count(None)]
            total[name, d][0] += hits
            total[name, d][1] += certify


tab = {
    (r["group"], r["year"], r["design"], r["decimals"]): r for r in records("../results/wages.csv")
}
total = defaultdict(lambda: [0, 0])
verified = 0
raw_support = 0
assert (
    sha256(source.read_bytes()).hexdigest()
    == "fc23624fb148cdfd8f061a1bf0fbc0d38ccae645ebd789341187ac5d0cc89107"
)
with zipfile.ZipFile(source) as archive:
    for sex, group in enumerate(["men", "women"]):
        waves = [mass(archive, i, sex) for i in (0, 1)]
        union = masses(waves[0]) + masses(waves[1])
        grid = pooled(union)
        assert len(grid) == len(records("cfm_" + group + "_grid.csv"))
        assert all(
            abs(v - float(r["log_wage"])) < 5.1e-13
            for v, r in zip(grid, records("cfm_" + group + "_grid.csv"))
        )
        print(group, "thresholds", len(grid), "joint raw wage support", len(union))
        ata = archive.read("Results/" + group + "_logit")
        refs = list(struct.iter_unpack("<5d", ata[63 : 63 + 961 * 40]))
        for i, yr in enumerate([1979, 1988]):
            statebuf = Counter()
            yrrows = waves[i]
            levels = sorted(yrrows)
            grouped = masses(yrrows)
            norm = sum(grouped.values())
            raw = []
            rows = records(f"cfm_{group}_{yr}.csv")
            assert len(rows) == len(grid)
            off_grid = list(accumulate(1000 * grouped[t] for t in levels))
            offset = 0
            for j, level in enumerate(grid):
                while offset < len(levels) and levels[offset] <= level:
                    statebuf.update(yrrows[levels[offset]])
                    offset += 1
                raw.append(1000 * sum(statebuf.values()))

                for b in widths:
                    read = int(rows[j]["q" + str(b)])
                    assert round(exact(statebuf, norm, b) * 10**16) == read
                    verified += 1
            truth = [lb(raw, j * norm) + 1 for j in range(20, 981)]
            reference_rows = records(f"cfm_{group}_reference.csv")
            assert all(
                int(r["rank" + str(yr)]) == t for r, t in zip(reference_rows, truth, strict=True)
            )
            assert all(abs(r[i] - grid[t - 1]) < 1e-14 for r, t in zip(refs, truth, strict=True))
            genuine = [levels[lb(off_grid, j * norm)] for j in range(20, 981)]
            real = sum(g == grid[t - 1] for g, t in zip(genuine, truth))
            raw_support += real
            print(
                group,
                yr,
                "unrestricted matches on CFM grid",
                real,
                "of 961",
                "vs matching stored CFM ranks",
                len(truth),
                flush=True,
            )
            match(rows, group, yr, truth)
print("Unrestricted quantiles matching the archive", raw_support)
print("Verified summary cells", verified)
print("Verified result rows", len(tab))
for key, val in total.items():
    print(key, val)

assert verified == 16830 and len(tab) == 84 and raw_support == 2725
