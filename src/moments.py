"""Moment-class population coverage. See docs/moments.md for calibration."""

import math

import numpy as np
import pandas as pd
from scipy.special import rel_entr
from scipy.stats import binom, chi2

ALPHA = 0.05
RUNS, CHUNK = 50000, 500
NU = 3.5


def budget(n):
    return [12, 24, 48, 72, 96, n, 300, 480, 1200]


def relative_bound(w, p):
    return float(np.mean((w / w.mean()) ** p) ** (1 / (p - 1)))


def reference_bound(name, p):
    if name == "spike":
        return 100.0
    if name == "student":
        if NU <= 2 * p:
            return np.inf
        moment = (
            (NU - 2) ** p
            * math.gamma(p + 0.5)
            * math.gamma(NU / 2 - p)
            / (math.sqrt(math.pi) * math.gamma(NU / 2))
        )
    else:
        moment = 2**p * math.gamma(p + 0.5) / math.sqrt(math.pi)
    return moment ** (1 / (p - 1))


def binary(a, B):
    return float(rel_entr(a / B, 1 / B) + rel_entr(1 - a / B, 1 - 1 / B))


def calibrate(j, p, B):
    assert B > 1 and math.isfinite(B)
    logq = math.log1p(-1 / B)
    kmin = math.floor(math.log(ALPHA) / logq) + 1
    s = math.exp(j * logq)
    assert (j >= kmin) == (s < ALPHA)
    if s >= ALPHA:
        return kmin, np.nan, np.nan, 0.0, np.inf
    delta = s + 0.8 * (ALPHA - s)
    eps = ALPHA - delta
    if p == 2:
        # Keep the more conservative side. Guard against roundoff at the root.
        left, right = 0.0, 1.0
        for _ in range(70):
            mid = (left + right) / 2
            if j * binary(mid, B) >= -math.log(delta):
                left = mid
            else:
                right = mid
        a = left * (1 - 2e-12)
        assert abs(j * binary(a, B) + math.log(delta)) < 1e-9
        b = 1 + math.sqrt((B - 1) * (1 - eps) / (j * eps))
    else:
        a = max(
            (1 - s / delta) * B * (p - 1) / (p * j),
            1 - (p * B * math.log(1 / delta) / ((p - 1) * j)) ** ((p - 1) / p),
        )
        b = min(1 / eps, 1 + ((1 + B ** (p - 1)) / (eps * j ** (p - 1))) ** (1 / p))
    assert 0 < a < 1 < b
    return kmin, delta, eps, a, b


def draw(name, n, seed, w=None, caps=None):
    rng = np.random.Generator(np.random.PCG64(seed))
    kk = np.array(budget(n))
    cols = np.flatnonzero(kk <= n)
    sums = np.empty((RUNS, len(kk)))
    aux = np.empty((RUNS, len(cols))) if caps is not None else None
    for i in range(0, RUNS, CHUNK):
        dims = (CHUNK, int(kk.max()))
        if name == "normal":
            a = rng.standard_normal(dims) ** 2
        elif name == "student":
            a = rng.standard_t(NU, dims) ** 2 * ((NU - 2) / NU)
        else:
            ids = rng.integers(0, n, size=dims)
            a = w[ids] / w.mean()
            cap_sums = np.cumsum(caps[ids[:, :n]] / w.mean(), axis=1)
        total = np.cumsum(a, axis=1)
        sums[i : i + CHUNK, :] = total[:, kk - 1]
        if aux is not None:
            aux[i : i + CHUNK, :] = (
                cap_sums[:, [-1]] - cap_sums[:, kk[cols] - 1] + sums[i : i + CHUNK, cols]
            )
            assert np.all(aux[i : i + CHUNK, :] >= total[:, [n - 1]] - 1e-8)
    return sums, aux


def evaluate(name, seed, n, w=None, wa=None, caps=None):
    theta = 1.0 if w is None else float(w.mean())
    spike = name == "spike"
    if not spike:
        sums, aux = draw(name, n, seed, w, caps)
    true = {
        p: relative_bound(w, p) if w is not None else reference_bound(name, p) for p in (1.5, 2.0)
    }
    methods = [
        ("gaussian", np.nan, np.nan),
        ("fixed4", 2.0, 4.0),
        ("fixed100", 2.0, 100.0),
        ("oracle15", 1.5, true[1.5]),
        ("fixed20", 1.5, 20.0),
    ]
    if np.isfinite(true[2.0]):
        methods.append(("oracle2", 2.0, true[2.0]))
    if w is not None:
        methods.extend([("archive2", 2.0, relative_bound(wa, 2.0)), ("windows2", 2.0, true[2.0])])
    print(
        name,
        "means",
        theta,
        "B",
        true,
        "archive",
        None if wa is None else relative_bound(wa, 2.0),
        flush=True,
    )
    for col, k in enumerate(budget(n)):
        if spike:
            S = np.arange(k + 1) * 100.0
            prob = binom.pmf(np.arange(k + 1), k, 0.01)
            assert abs(sum(prob) - 1) < 1e-11
        else:
            S = sums[:, col]
        for method, p, B in methods:
            side = method == "windows2"
            if side and k > n:
                continue
            j = n if side else k
            if method == "gaussian":
                valid = name == "normal"
                Bt = np.nan
                delta = epsilon = 0.025
                k_min = 1
                a, b = chi2.ppf([0.025, 0.975], k) / k
            else:
                Bt = true[p]
                valid = B >= Bt
                k_min, delta, epsilon, a, b = calibrate(j, p, B)
            finite = a > 0
            hits = -1
            runs = 0 if spike else RUNS
            if not finite:
                coverage = se = np.nan
                relative_length = expected_length = np.inf
            else:
                lo = S / (j * b)
                hi = (aux[:, col] if side else S) / (j * a)
                inside = (lo <= 1) & (1 <= hi)
                assert np.all(hi >= lo)
                if side:
                    expected_length = (k + (n - k) * caps.mean() / theta) / (n * a) - k / (n * b)
                else:
                    expected_length = 1 / a - 1 / b
                if spike:
                    coverage = float(prob[inside].sum())
                    se = 0.0
                    relative_length = float(prob @ (hi - lo))
                    assert np.isclose(relative_length, expected_length, rtol=1e-10)
                else:
                    hits = int(inside.sum())
                    coverage = hits / RUNS
                    se = math.sqrt(coverage * (1 - coverage) / RUNS)
                    relative_length = float(np.mean(hi - lo))
                if valid and coverage < 0.95 - 4 * math.sqrt(0.95 * 0.05 / max(runs, 1)) * (
                    not spike
                ):
                    raise AssertionError((name, k, method, coverage))
            yield dict(
                panel=name,
                method=method,
                k=k,
                N=n,
                theta=theta,
                p=p,
                B=B,
                B_true=Bt,
                valid=int(valid),
                j=j,
                k_min=k_min,
                delta=delta,
                epsilon=epsilon,
                a=a,
                b=b,
                finite=int(finite),
                hits=hits,
                runs=runs,
                coverage=coverage,
                se=se,
                relative_length=relative_length,
                expected_length=expected_length,
            )


def run(folder):
    assert __debug__
    out = folder / "moments.csv"
    import audits

    prior = pd.read_csv(folder / "audit_fixed.csv")
    rows = []
    for i, train, test, dates, g, q in audits.designs():
        name = audits.PANELS[i]
        w, wa = [(x.sum(axis=1) ** 2) / x.shape[1] for x in (test, train)]
        caps = audits.FACTORS[i] * np.einsum("ij,ij->i", test @ q, test)
        assert np.all(caps + 1e-9 * w.mean() >= w)
        assert np.isclose(
            w.mean(), prior.loc[prior.panel == name, "theta"].iloc[0], rtol=1e-8, atol=0.0
        )
        rows.extend(evaluate(name, 8202710 + i, len(test), w, wa, caps))
    for label, seed in [("normal", 8202720), ("student", 8202721), ("spike", None)]:
        rows.extend(evaluate(label, seed, 120))
    table = pd.DataFrame(rows)
    assert not table.duplicated(["panel", "method", "k"]).any()
    print(
        len(table),
        "rows,",
        int(sum(table.finite == 0)),
        "unbounded;",
        int(sum(table.valid == 0)),
        "outside assumptions",
    )
    table.to_csv(out, index=False, float_format="%.15g")
