"""Target-subsample audits for fixed panels and two explicit sampling laws."""

from itertools import combinations

import numpy as np
import pandas as pd
from scipy.stats import beta, chi2

from methods import geometry, kernel, paired, triple
from panels import temperature, unemployment

REPS = 100_000
JOINT = 4_000
PANELS = ("NOAA", "BLS", "BLS_ex2020")
FACTORS = (5.555, 4.443, 4.443)


def budgets(n):
    return np.array(sorted({1, 2, 4, 8, n - 1, n, *range(12, n + 1, 12)}))


def stream(seed):
    return np.random.Generator(np.random.PCG64(seed))


def designs():
    for index, loader in enumerate((temperature, unemployment)):
        frame, fields, ends = loader()
        u, v, _ = geometry(frame)
        g = triple(u, v, 1600) / len(frame)
        q = kernel(u, v, 4800) / len(frame)
        train = fields[: 20 if index == 0 else 28].reshape(-1, len(frame))
        target = fields[-10:].reshape(-1, len(frame))
        dates = np.array([f"{y}-{m:02}" for y in ends[-10:] for m in range(1, 13)])
        yield index, train, target, dates, g, q
        if index == 1:
            keep = np.array([not d.startswith("2020-") for d in dates])
            yield 2, train, target[keep], dates[keep], g, q


def wt(x, g):
    return x.sum(1) ** 2 / x.shape[1], np.einsum("ij,ij->i", x @ g, x)


def pivot(v, k, error=0.05):
    return v / chi2.isf(error / 2, k), v / chi2.ppf(error / 2, k)


def measure(v, k, theta):
    lo, hi = pivot(v, k)
    hit = (lo <= theta) & (theta <= hi)
    length = hi - lo
    return hit, length


def summarize(v, k, theta):
    hit, length = measure(v, k, theta)
    out = []
    for j in range(len(k)):
        m = length[:, j].mean()
        a, b, c = np.quantile(length[:, j], [0.05, 0.50, 0.95])
        p = hit[:, j].mean()
        out.append(
            dict(
                hits=int(hit[:, j].sum()),
                runs=len(hit),
                coverage=p,
                se_coverage=np.sqrt(p * (1 - p) / len(hit)),
                mean_length=m,
                relative_length=m / theta,
                se_length=length[:, j].std(ddof=1) / np.sqrt(len(hit)),
                lo_length=a,
                median_length=b,
                hi_length=c,
            )
        )
    return out, hit


def block_audit(name, w):
    """Enumerate sampling whole calendar years or complete NOAA year pairs."""
    sums = w.reshape(-1, 12).sum(axis=1)
    for r in range(1, len(sums) + 1):
        ids = np.array(list(combinations(range(len(sums)), r)))
        hit, length = measure(sums[ids].sum(axis=1), 12 * r, w.mean())
        yield dict(
            panel=name,
            k=12 * r,
            blocks=r,
            subsets=len(ids),
            hits=hit.sum(),
            coverage=hit.mean(),
            mean_length=length.mean(),
            relative_length=length.mean() / w.mean(),
            median_length=np.median(length),
        )


def overlap(n, k):
    if k == n:
        return 1.0
    low, high = chi2.ppf([0.025, 0.975], k) / n
    return beta.cdf(high, k / 2, (n - k) / 2) - beta.cdf(low, k / 2, (n - k) / 2)


def fixed(i, w, calendar, q, z):
    n, theta, top = len(w), w.mean(), w.argmax()
    k = budgets(n)
    # A row is a uniform random ordering. Budgets share its prefixes.
    order = stream(27012600 + i).random((REPS, n)).argsort(axis=1)
    v = np.cumsum(w[order], axis=1)[:, k - 1]
    included = (order == top).argmax(1)[:, None] < k
    summary, hit = summarize(v, k, theta)
    low, high = pivot(v, k)
    # Here z is fixed and fully observed for the historical mean.
    upper = np.maximum(abs(low - z), abs(high - z))
    # A separate deterministic strategy. It never uses the chi-square pivot.
    ranks = np.argsort(-q, kind="stable")
    assert np.all(w <= FACTORS[i] * q + 1e-10)
    for j, b in enumerate(k):
        audited = ranks[:b]
        lower = w[audited].sum() / n
        length = FACTORS[i] * q[ranks[b:]].sum() / n
        rr = b * (1 / chi2.ppf(0.025, b) - 1 / chi2.isf(0.025, b))
        assert lower - 1e-9 <= theta <= lower + length + 1e-9
        yield dict(
            panel=PANELS[i],
            k=b,
            n=n,
            theta=theta,
            z=z,
            drift=abs(theta - z),
            **summary[j],
            gaussian_overlap=overlap(n, b),
            pivot_ratio=rr,
            largest=calendar[top],
            top_share=w[top] / w.sum(),
            hits_top=(included[:, j] & hit[:, j]).sum(),
            draws_top=included[:, j].sum(),
            drift_hits=(upper[:, j] >= abs(theta - z)).sum(),
            mean_upper=upper[:, j].mean(),
            priority_lower=lower,
            priority_length=length,
            priority_upper=lower + length,
            priority_drift=max(abs(lower - z), abs(lower + length - z)),
        )


def priority(i, w, calendar, q):
    """Fixed-panel brackets at every budget, chosen from the window releases alone."""
    order = np.argsort(-q, kind="stable")
    caps = FACTORS[i] * q[order]
    n = len(w)
    left = np.r_[0.0, w[order].cumsum()] / n
    widths = np.r_[caps[::-1].cumsum()[::-1], 0.0] / n
    for b in range(n + 1):
        yield dict(
            panel=PANELS[i],
            k=b,
            added=calendar[order[b - 1]] if b else "none",
            lower=left[b],
            upper=left[b] + widths[b],
            length=widths[b],
            relative_length=widths[b] / w.mean(),
            uniform_mean_length=widths[0] * (1 - b / n),
        )


def gaussian_samples(x, g, rng):
    """Joint W and T under N(0, x.T @ x / m), including singular covariance."""
    m, n = x.shape
    f = x.T / np.sqrt(m)
    # Use a smaller Cholesky factor for the full-rank state covariance.
    # The NOAA second moments are singular. Their rectangular factor works as is.
    if n < m:
        f = np.linalg.cholesky(f @ f.T)
    form = f.T @ g @ f
    totals = f.sum(axis=0) / np.sqrt(n)
    w, t = wt(x, g)
    np.testing.assert_allclose([totals @ totals, form.trace()], [w.mean(), t.mean()], atol=1e-10)
    W = np.empty((JOINT, m))
    T = np.empty_like(W)
    for j in range(0, JOINT, 40):
        a = rng.standard_normal((min(JOINT - j, 40), m, len(totals)))
        W[j : j + len(a)] = (a @ totals) ** 2
        T[j : j + len(a)] = np.einsum("ijk,ijk->ij", a @ form, a)
    return W, T


def drift_audit(i, law, train, test, g, theta, z):
    """One prespecified scale. Redraw both samples. No historical fitted coefficient."""
    if law == "gaussian":
        wa, ta = gaussian_samples(train, g, stream(27013000 + i))
        w, t = gaussian_samples(test, g, stream(27013100 + i))
    else:

        def empirical(x, seed):
            a, b = wt(x, g)
            ids = stream(seed + i).integers(len(x), size=(JOINT, len(x)))
            return a[ids], b[ids]

        wa, ta = empirical(train, 27013200)
        w, t = empirical(test, 27013300)
    center_a, ra = paired((wa - ta)[:, :, None], alpha=0.025)
    center_t, rt = paired(t[:, :, None], alpha=0.025)
    center = center_a + center_t
    r = ra + rt
    k = budgets(len(test))
    v = w.cumsum(axis=1)[:, k - 1]
    lo, hi = pivot(v, k, error=0.025)
    d = abs(theta - z)
    upper = np.maximum(abs(lo - center - r), abs(hi - center + r))
    event = (lo <= theta) & (theta <= hi) & (abs(center - z) <= r)
    assert np.all((upper + 1e-9 >= d) | ~event)
    assert np.all(center - r - upper <= lo + 1e-9) and np.all(center + r + upper >= hi - 1e-9)
    for j, b in enumerate(k):
        excess = np.maximum(upper[:, j] - d, 0)
        yield dict(
            panel=PANELS[i],
            law=law,
            k=b,
            n=len(test),
            archive=len(train),
            theta=theta,
            z=z,
            drift=d,
            runs=JOINT,
            joint_hits=event[:, j].sum(),
            upper_hits=(upper[:, j] >= d).sum(),
            mean_upper=upper[:, j].mean(),
            mean_excess=excess.mean(),
            se_excess=excess.std(ddof=1) / np.sqrt(JOINT),
            median_upper=np.median(upper[:, j]),
            mean_radius_z=r.mean(),
            mean_pivot_length=(hi[:, j] - lo[:, j]).mean(),
            mean_recycled_length=(
                center[:, 0]
                + r[:, 0]
                + upper[:, j]
                - np.maximum(0, center[:, 0] - r[:, 0] - upper[:, j])
            ).mean(),
        )


def models(i, law, w):
    n, theta = len(w), w.mean()
    k = budgets(n)
    if law == "gaussian":
        a = stream(27012800 + i).standard_normal((REPS, n)) ** 2 * theta
    else:
        # Random signs make the score vectors centred and leave W and T unchanged.
        a = w[stream(27012700 + i).integers(0, n, size=(REPS, n))]
    a.cumsum(axis=1, out=a)
    rows, _ = summarize(a[:, k - 1], k, theta)
    for b, row in zip(k, rows, strict=True):
        yield dict(panel=PANELS[i], law=law, n=n, k=b, theta=theta, **row)


def run(out):
    data = {x: [] for x in ["fixed", "blocks", "models", "drift", "priority"]}
    for i, train, test, dates, g, q in designs():
        w, t = wt(test, g)
        wa, ta = wt(train, g)
        z = t.mean() + (wa - ta).mean()
        q4800 = np.einsum("ij,ij->i", test @ q, test)
        data["fixed"].extend(fixed(i, w, dates, q4800, z))
        data["blocks"].extend(block_audit(PANELS[i], w))
        data["priority"].extend(priority(i, w, dates, q4800))
        for law in ["gaussian", "empirical"]:
            data["models"].extend(models(i, law, w))
            data["drift"].extend(drift_audit(i, law, train, test, g, w.mean(), z))
        print("Audited", PANELS[i], "over", len(budgets(len(w))), "budgets", flush=True)
    for key, rows in data.items():
        pd.DataFrame(rows).to_csv(out / f"audit_{key}.csv", index=False, float_format="%.11g")
