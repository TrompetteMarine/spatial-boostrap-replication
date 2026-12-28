"""Independent replay of all 360 moment designs from the original panels."""

import csv
import hashlib
import importlib.util
import math
import sys

import numpy as np
from scipy.optimize import brentq
from scipy.special import beta, gammainc

sys.dont_write_bytecode = True
NAN = float("nan")
INF = float("inf")
NREP = 50000
ALPHA = 0.05
PANELS = ("NOAA", "BLS", "BLS_ex2020")


def close(x, y, context):
    if math.isnan(x):
        assert math.isnan(y), (context, x, y)
    else:
        assert math.isclose(x, y, rel_tol=1e-8, abs_tol=1e-10), (context, x, y)


def baseline(root):
    reader = root / "tests/raw_panels.py"
    assert (
        hashlib.sha256(reader.read_bytes()).hexdigest()
        == "0e65564637bdc5ee9cea1797bad7f5adb2604937d9a710335556e25c0514490a"
    )
    spec = importlib.util.spec_from_file_location("independent_panels", reader)
    raw = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(raw)
    with (root / "results/audit_fixed.csv").open() as f:
        ref = {r["panel"]: float(r["theta"]) for r in csv.DictReader(f)}
    for number, (fetch, cut, scale2, coef) in enumerate(
        [(raw.noaa, 1980, 20000, 5.555), (raw.bls, 2004, 100, 4.443)]
    ):
        xy, years = fetch()
        n = len(xy)

        # Reconstruct each squared total using integer input units.
        def squares(matrix):
            units = np.rint(matrix * math.sqrt(scale2)).astype(np.int64)
            assert np.max(abs(units / math.sqrt(scale2) - matrix)) < 1e-10
            return np.array([sum(int(i) for i in row) ** 2 for row in units], float) / (n * scale2)

        arch = squares(np.concatenate([years[y] for y in sorted(years) if y <= cut]))
        archive_B = len(arch) * math.fsum(t * t for t in arch) / math.fsum(arch) ** 2
        diff = abs(xy[:, None] - xy[None, :])
        overlap = np.prod(np.maximum(0, 4800 - np.minimum(diff, 12000 - diff)), axis=2)
        for i in [0] if not number else [1, 2]:
            panel = PANELS[i]
            rows = np.concatenate(
                [years[y] for y in sorted(years)[-10:] if not (i == 2 and y == 2020)]
            )
            W = squares(rows)
            theta = math.fsum(W) / len(W)
            close(theta, ref[panel], panel)
            Z = W / theta
            # Compute the second moment over window origins, then remove the squared mean.
            second = ((rows @ overlap) * rows).sum(axis=1) / (12000**2 * n)
            caps = coef * (second / 0.16 - 0.16 * W) / theta
            assert np.all(caps >= 0) and np.all(caps + 1e-9 * Z >= Z)
            B2 = math.fsum(x * x for x in Z) / len(Z)
            B15 = (math.fsum(x * math.sqrt(x) for x in Z) / len(Z)) ** 2
            print(
                panel,
                "theta, B2, B1.5, archive, mean cap ratio",
                theta,
                B2,
                B15,
                archive_B,
                caps.mean(),
                flush=True,
            )
            yield panel, theta, B2, B15, archive_B, Z, caps, 8202710 + i
    yield "normal", 1.0, 3.0, 8 / math.pi, None, None, None, 8202720
    # T = sqrt(nu)*tan(angle). The density in angle is proportional to cos(angle)^(nu-1).
    nu = 3.5
    B15 = (nu - 2) ** 3 * (beta(2.0, (nu - 3) / 2) / beta(0.5, nu / 2)) ** 2
    yield "student", 1.0, INF, B15, None, None, None, 8202721
    yield "spike", 1.0, 100.0, 100.0, None, None, None, None


def budgets(panel, B2, B15, archive_B, N):
    for k in (12, 24, 48, 72, 96, N, 300, 480, 1200):
        yield k, "gaussian", NAN, NAN, NAN, int(panel == "normal")
        for method, p, B in [
            ("fixed4", 2, 4.0),
            ("fixed100", 2, 100.0),
            ("oracle2", 2, B2),
            ("archive2", 2, archive_B),
            ("oracle15", 1.5, B15),
            ("fixed20", 1.5, 20.0),
            ("windows2", 2, B2),
        ]:
            if B is None or B == INF or (method == "windows2" and (archive_B is None or k > N)):
                continue
            true = B2 if p == 2 else B15
            yield k, method, p, B, true, int(B >= true)


def endpoints(method, j, B):
    if method == "gaussian":
        vals = [
            brentq(lambda x: gammainc(j / 2, x * j / 2) - u, 0, 10, xtol=1e-15)
            for u in (0.025, 0.975)
        ]
        return 1, 0.025, 0.025, *vals
    q = 1 - 1 / B
    first = 1
    while q**first >= ALPHA:
        first += 1
    assert q**first < ALPHA <= q ** (first - 1)
    if j < first:
        return first, NAN, NAN, 0.0, INF
    s = q**j
    d = 0.04 + 0.2 * s
    e = 0.01 - 0.2 * s
    L = -math.log(d)
    if method in ("oracle15", "fixed20"):
        a = max(B / (3 * j) * (1 - s / d), 1 - math.cbrt(3 * B * L / j))
        b = min(1 / e, 1 + math.cbrt((1 + math.sqrt(B)) ** 2 / (j * e * e)))
    else:
        # Tilt t enforces x = e^{-t}/(B-1+e^{-t}), x = a/B, rather than inverting KL directly.
        def excess(t):
            weight = math.exp(-t)
            return -j * (math.log1p(math.expm1(-t) / B) + t * weight / (B - 1 + weight)) - L

        t = brentq(excess, 0, 100, xtol=1e-15)
        u = math.exp(-t)
        a = B * u / (B - 1 + u)
        b = 1 + math.sqrt((B - 1) * (1 / e - 1) / j)
        assert (
            abs(j * ((a / B) * math.log(a) + (1 - a / B) * math.log((B - a) / (B - 1))) - L) < 1e-9
        )
    assert 0 < a < 1 < b
    return first, d, e, a, b


def replay(root):
    for panel, theta, B2, B15, archive_B, Z, caps, seed in baseline(root):
        N = len(Z) if Z is not None else 120
        # Run one independent replay on every k using a second reduction order.
        totals = {}
        if seed is not None:
            rng = np.random.Generator(np.random.PCG64(seed))
            pairs = {k: [] for k in (12, 24, 48, 72, 96, N, 300, 480, 1200)}
            for _ in range(NREP // 500):
                shape = (500, 1200)
                if panel == "normal":
                    obs = rng.normal(size=shape) ** 2
                elif panel == "student":
                    obs = rng.standard_t(3.5, size=shape) ** 2 * (3 / 7)
                else:
                    indices = rng.integers(N, size=shape)
                    obs = Z[indices]
                    cap = caps[indices[:, :N]]
                for k, parts in pairs.items():
                    lo = obs[:, :k].sum(axis=1)
                    extra = cap[:, k:].sum(axis=1) if Z is not None and k < N else np.zeros(len(lo))
                    parts.append(np.stack([lo, extra]))
            totals = {k: np.hstack(parts) for k, parts in pairs.items()}
        for k, method, p, B, B_true, valid in budgets(panel, B2, B15, archive_B, N):
            side = method == "windows2"
            j = N if side else k
            k_min, delta, epsilon, a, b = endpoints(method, j, B)
            finite = int(a > 0)
            hits = -1
            runs = 0 if panel == "spike" else NREP
            coverage = se = NAN
            relative_length = expected_length = INF
            if finite:
                capped_mass = 0 if not side else (N - k) * math.fsum(caps) / N
                expected_length = ((k + capped_mass) / a - k / b) / j
                if panel == "spike":
                    # Integer sum of binomial probabilities at P(Z=100)=1/100.
                    count = sum(
                        math.comb(k, h) * 99 ** (k - h)
                        for h in range(k + 1)
                        if a * k <= 100 * h <= b * k
                    )
                    coverage = count / (100**k)
                    relative_length = expected_length
                    se = 0.0
                else:
                    low, extra = totals[k]
                    high = low + extra if side else low
                    hits = int(np.count_nonzero((low <= j * b) & (high >= j * a)))
                    coverage = hits / NREP
                    se = math.sqrt(hits * (NREP - hits) / NREP**3)
                    relative_length = (math.fsum(high) / a - math.fsum(low) / b) / (j * NREP)
                if valid:
                    assert coverage >= 0.95 - 4 * math.sqrt(0.95 * 0.05 / NREP), (
                        panel,
                        k,
                        method,
                        coverage,
                    )
            yield dict(
                panel=panel,
                method=method,
                k=k,
                N=N,
                theta=theta,
                p=p,
                B=B,
                B_true=B_true,
                valid=valid,
                j=j,
                k_min=k_min,
                delta=delta,
                epsilon=epsilon,
                a=a,
                b=b,
                finite=finite,
                hits=hits,
                runs=runs,
                coverage=coverage,
                se=se,
                relative_length=relative_length,
                expected_length=expected_length,
            )


def load(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def compare(expected, output):
    assert len(expected) == len(output), (len(expected), len(output))

    def key(r):
        return r["panel"], r["method"], int(r["k"])

    index = {key(r): r for r in output}
    failures = []
    assert len(index) == len(output)
    for row in expected:
        name = key(row)
        got = index.pop(name)
        for field in (
            "N",
            "theta",
            "valid",
            "j",
            "finite",
            "k_min",
            "p",
            "B",
            "B_true",
            "delta",
            "epsilon",
            "a",
            "b",
            "hits",
            "runs",
            "coverage",
            "se",
            "relative_length",
            "expected_length",
        ):
            x = float(row[field] if row[field] != "" else NAN)
            y = float(got[field] or NAN)
            try:
                close(x, y, (name, field))
            except AssertionError as issue:
                failures.append(issue.args[0])
    assert not index
    if failures:
        for fail in failures[:20]:
            print("DIFFERENCE", fail)
        raise ValueError(f"{len(failures)} differences")
    print(
        "PASS all",
        len(expected),
        "rows including",
        sum(int(r["finite"]) for r in expected),
        "finite designs. Authenticated raw reader, moments, thresholds, cutoff inversion, fixed draws and exact binomial probabilities.",
    )


def run(folder):
    compare(list(replay(folder.parent.resolve())), load(folder / "moments.csv"))
