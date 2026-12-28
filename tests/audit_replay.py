"""Audit replay from integer score totals, piecewise weights and independent pivots."""

import csv
from functools import lru_cache

import numpy as np
import raw_panels
from scipy.optimize import brentq
from scipy.spatial.distance import pdist, squareform
from scipy.special import fdtr, gammainc


def fields(loader, denominator):
    """Use the independent raw-panel decoder and integer totals before squaring."""
    locations, values = loader()
    years = sorted(values)
    x = np.concatenate([values[year] for year in years])
    n = len(locations)
    integer = np.rint(x * np.sqrt(denominator)).astype(np.int64)
    np.testing.assert_allclose(integer / np.sqrt(denominator), x, rtol=0, atol=1e-12)
    w = np.square(integer.sum(1)) / (denominator * n)
    # Compute the piecewise flat-top form via a dense matrix on integer scores.
    d = np.stack([pdist(locations[:, [j]]) for j in (0, 1)]) / 1600
    assert np.max(d) < 12000 / (2 * 1600)
    hi, lo = d.max(0), d.min(0)
    piece = np.select(
        [hi <= 1, hi <= 2, hi <= 3],
        [1.0, 1 + (hi - 1) * (1 - lo) / 2, (3 - hi) * (3 - lo) / 2],
        0.0,
    )
    weight = 1 + squareform(piece - 1) * 9 / 5
    t = np.sum((integer @ weight) * integer, axis=1) / (denominator * n)
    # The 4,800 km variance uses the overlap area of the two rectangles.
    area = np.prod(4800 - d * 1600, axis=0)
    assert np.max(d) < 3
    overlap = squareform(area) + 4800**2 * np.eye(n)
    q = (
        np.sum((integer @ overlap) * integer, axis=1) / (denominator * n * 4800**2)
        - (4 / 10) ** 2 * w
    )
    return np.repeat(years, 12), w, t, q, x, weight


@lru_cache(None)
def critical(k, alpha=0.05):
    """Invert the regularized lower incomplete gamma function by bracketing."""

    def solve(p):
        return brentq(lambda x: gammainc(k / 2, x / 2) - p, 0.0, 25 * k, xtol=1e-14)

    return solve(alpha / 2), solve(1 - alpha / 2)


def overlap_rate(n, k):
    """Use the F law for the ratio of audited to unaudited Gaussian mean squares."""
    if k == n:
        return 1.0

    def cdf(x):
        if x >= n:
            return 1.0
        return fdtr(k, n - k, (n - k) * x / (k * (n - x)))

    lo, hi = critical(k)
    return cdf(hi) - cdf(lo)


def infeasible(squares):
    """Check all sizes, including feasible witnesses outside the impossible range."""
    x = np.sort(squares)[::-1] / np.sum(squares)
    n = len(x)
    assert n == 120 and np.argmax(squares) == 5 * 12 + 3  # April 2020
    impossible = []
    for k in range(1, n + 1):
        a, b = np.divide(critical(k), n)
        max_without = x[1 : k + 1].sum() if k < n else 0
        min_with = x[0] + x[n - k + 1 :].sum()
        if max_without < a and b < min_with:
            # Even the cruder bound from the single April share suffices.
            assert 1 - x[0] < a and b < x[0]
            impossible.append(k)
        else:
            # Explicit subset of size k that hits. A non-forbidden share alone
            # would not prove feasibility for a discrete subset sum.
            if k <= 25:
                start = 2 if k <= 4 else 1
                chosen = x[start : start + k]
            else:
                chosen = np.r_[x[0], x[n - k + 1 :]]
            assert chosen.size == k and a <= chosen.sum() <= b
    assert impossible == list(range(26, 81))


def replacement_bounds(squares):
    """Bound hit probability for 120 independent draws from the BLS panel."""
    n = len(squares)
    assert n == 120
    x = np.sort(squares)[::-1] / np.sum(squares)
    a, b = np.divide(critical(n), n)
    assert a < x[0] < b < 2 * x[0]

    # Two or more April 2020 draws must miss. Condition on zero or one.
    def chernoff(t, draws, threshold):
        return np.mean(np.exp(t * x[1:])) ** draws * np.exp(-t * threshold)

    # Given zero April draws, hitting requires a sum at least a.
    err0 = chernoff(72, n, a)
    # Given one, missing requires a remaining sum above b - x[0].
    err1 = chernoff(47, n - 1, b - x[0])
    assert err0 < 4.5e-14 and err1 < 0.00048
    p0, p1 = (1 - 1 / n) ** n, (1 - 1 / n) ** (n - 1)
    assert 0.36924 < p1 * (1 - err1) < p1 + p0 * err0 < 0.36942


def blocks(label, w):
    """Check all nonempty subsets of complete 12-field groups via binary masks."""
    group = w.reshape(-1, 12).sum(axis=1)
    indices = np.arange(1, 2 ** len(group))
    bits = (indices[:, None] >> np.arange(len(group))) % 2
    v = bits @ group
    for m in range(1, len(group) + 1):
        k = 12 * m
        values = v[bits.sum(axis=1) == m]
        a, b = critical(k)
        hit = (a * w.mean() <= values) & (values <= b * w.mean())
        lengths = values * (1 / a - 1 / b)
        yield (
            (label, k),
            dict(
                blocks=m,
                subsets=len(values),
                hits=int(hit.sum()),
                coverage=hit.mean(),
                mean_length=lengths.mean(),
                relative_length=lengths.mean() / w.mean(),
                median_length=np.median(lengths),
            ),
        )


def ordered_sums(w, sizes, seed, law, runs):
    """Share only the PCG64 stream with the production implementation."""
    n = len(w)
    rng = np.random.Generator(np.random.PCG64(seed))
    totals = np.empty((runs, len(sizes)))
    rank = np.empty(runs, int)
    for start in range(0, runs, 2000):
        batch = slice(start, min(start + 2000, runs))
        shape = (batch.stop - start, n)
        if law == "fixed":
            keys = rng.random(shape)
            pos = np.argmax(w)
            rank[batch] = np.sum(keys < keys[:, pos, None], axis=1) + 1
            index = np.argsort(keys, axis=1, kind="stable")
            draws = w[index]
        elif law == "gaussian":
            draws = np.square(np.sqrt(w.mean()) * rng.standard_normal(shape))
        else:
            draws = w[rng.integers(n, size=shape)]
        # Sum disjoint groups before combining them to form each prefix.
        chunk = np.add.reduceat(draws, np.r_[0, sizes[:-1]], axis=1)
        totals[batch] = chunk.cumsum(1)
    return totals, rank


def quantile(sorted_x, p):
    """Linear interpolation between consecutive order statistics."""
    index = (len(sorted_x) - 1) * p
    j = int(index)
    return sorted_x[j] + (index - j) * (sorted_x[j + 1] - sorted_x[j])


def summaries(w, sizes, seed, law, z=None):
    runs = 100000
    theta = w.mean()
    totals, rank = ordered_sums(w, sizes, seed, law, runs)
    for k, v in zip(sizes, totals.T, strict=True):
        a, b = critical(k)
        hits = (a * theta <= v) & (v <= b * theta)
        factor = (b - a) / (a * b)
        widths = np.sort(v) * factor
        entry = dict(
            n=len(w),
            theta=theta,
            hits=int(hits.sum()),
            runs=runs,
            coverage=hits.mean(),
            se_coverage=hits.std() / np.sqrt(runs),
            se_length=widths.std(ddof=1) / np.sqrt(runs),
            mean_length=widths.mean(),
            relative_length=widths.mean() / theta,
            lo_length=quantile(widths, 0.05),
            median_length=quantile(widths, 0.50),
            hi_length=quantile(widths, 0.95),
        )
        if law == "fixed":
            upper = np.maximum(z - v / b, v / a - z)
            entry.update(
                mean_upper=upper.mean(),
                drift_hits=int(np.count_nonzero(upper >= abs(theta - z))),
                gaussian_overlap=overlap_rate(len(w), k),
                pivot_ratio=k * factor,
                top_share=w.max() / w.sum(),
                hits_top=int(np.count_nonzero(hits & (rank <= k))),
                draws_top=int(np.count_nonzero(rank <= k)),
            )
        yield k, entry


def priority(label, dates, w, caps):
    """Update bounds by replacing each fully unknown term with its audited value."""
    n = len(w)
    order = sorted(range(n), key=caps.__getitem__, reverse=True)
    for k in range(n + 1):
        lower = w[order[:k]].sum() / n
        width = caps[order[k:]].sum() / n
        yield (
            (label, k),
            dict(
                added=dates[order[k - 1]] if k else "none",
                lower=lower,
                upper=lower + width,
                length=width,
                relative_length=width / w.mean(),
                uniform_mean_length=caps.mean() * ((n - k) / n),
            ),
        )


def drift_draws(seed, law, scores, weight, w, t):
    """Redraw 4,000 panels using the independently decoded fields."""
    m, n = scores.shape
    rng = np.random.default_rng(seed)
    if law == "empirical":
        take = rng.integers(m, size=(4000, m))
        return w[take], t[take]

    # BLS uses alphabetical state order, also FIPS order for these 48 states.
    # NOAA uses month coordinates, so permutations of the sites do not matter.
    if n < m:
        root = np.linalg.cholesky(scores.T @ scores / m)
    else:
        root = scores.T / np.sqrt(m)
    linear = np.sum(root, axis=0) / np.sqrt(n)
    quadratic = root.T @ weight @ root / n
    np.testing.assert_allclose([linear @ linear, np.trace(quadratic)], [w.mean(), t.mean()])
    squares = np.empty((4000, m))
    window = np.empty_like(squares)
    for start in range(0, 4000, 50):
        a = rng.standard_normal((50 * m, len(linear)))
        squares[start : start + 50] = np.square(a @ linear).reshape(50, m)
        window[start : start + 50] = ((a @ quadratic) * a).sum(1).reshape(50, m)
    return squares, window


def drift_rows(i, law, sizes, x, weight, w, t, train, test):
    from replay import scale

    def mean_band(y):
        # The second argument 2 gives beta=.05/(4*2)=.00625 for a single scale.
        gap = y[:, 1::2] - y[:, ::2]
        return y.mean(1), np.sqrt(np.mean(gap**2, axis=1)) * scale(y.shape[1], 2)

    seed = (27013000 if law == "gaussian" else 27013200) + i
    wa, ta = drift_draws(seed, law, x[train], weight, w[train], t[train])
    wt, tt = drift_draws(seed + 100, law, x[test], weight, w[test], t[test])
    theta = w[test].mean()
    z = t[test].mean() + (w[train] - t[train]).mean()
    d = abs(theta - z)
    a, ra = mean_band(wa - ta)
    b, rb = mean_band(tt)
    center, radius = a + b, ra + rb
    for k in sizes:
        c, h = critical(k, alpha=0.025)
        v = wt[:, :k].sum(1)
        low, high = v / h, v / c
        # Maximal distance between intervals equals centre distance plus radii.
        half = (high - low) / 2
        upper = np.abs(center - (high + low) / 2) + radius + half
        gap = np.maximum(0.0, upper - d)
        event = (c * theta <= v) & (v <= h * theta) & (abs(center - z) <= radius)
        total = radius + upper
        recycled = np.minimum(2 * total, center + total)
        assert np.all(recycled >= 2 * half - 1e-8)
        yield (
            k,
            dict(
                n=len(w[test]),
                archive=len(w[train]),
                theta=theta,
                z=z,
                drift=d,
                runs=len(gap),
                joint_hits=int(event.sum()),
                upper_hits=int((upper >= d).sum()),
                mean_upper=upper.mean(),
                mean_excess=gap.mean(),
                se_excess=gap.std(ddof=1) / np.sqrt(len(gap)),
                median_upper=np.median(upper),
                mean_radius_z=radius.mean(),
                mean_pivot_length=2 * half.mean(),
                mean_recycled_length=recycled.mean(),
            ),
        )


def check_rows(out, filename, reference, law=None):
    with (out / filename).open(newline="") as src:
        actual = list(csv.DictReader(src))
    seen = set()
    for row in actual:
        if law is not None and row["law"] != law:
            continue
        key = (row["panel"], int(row["k"]))
        assert key in reference and key not in seen, key
        seen.add(key)
        for column, value in reference[key].items():
            if isinstance(value, str):
                assert value == row[column], (key, column, value, row[column])
            elif isinstance(value, int):
                assert int(row[column]) == value, (key, column, value, row[column])
            else:
                np.testing.assert_allclose(
                    float(row[column]),
                    value,
                    atol=1e-10,
                    rtol=2e-10,
                    err_msg=f"{key} {column}",
                )
    assert seen == reference.keys()
    return len(seen)


def run(out):
    fixed, grouped, bounds = {}, {}, {}
    streams = {"gaussian": 27012800, "empirical": 27012700}
    models = {law: {} for law in streams}
    drift = {law: {} for law in streams}
    samples = [("NOAA", raw_panels.noaa, 20000, 1980), ("BLS", raw_panels.bls, 100, 2004)]
    for name, loader, scale, cut in samples:
        years, w, t, q, x, weight = fields(loader, scale)
        train = years <= cut
        correction = np.mean((w - t)[train])
        test = years >= (2002 if name == "NOAA" else 2015)
        for label in [name] if name == "NOAA" else [name, "BLS_ex2020"]:
            use = test & (years != 2020) if label == "BLS_ex2020" else test
            y = w[use]
            n = len(y)
            assert n == (108 if label == "BLS_ex2020" else 120)
            if label == "BLS":
                infeasible(y)
                replacement_bounds(y)
            grouped.update(blocks(label, y))
            z = t[use].mean() + correction
            caps = q[use] * (5.555 if label == "NOAA" else 4.443)
            assert (caps >= y).all()
            dates = [f"{yr}-{j % 12 + 1:02}" for j, yr in enumerate(years[use])]
            bounds.update(priority(label, dates, y, caps))
            sizes = sorted({1, 2, 4, 8, n - 1, *range(12, n + 1, 12)})
            index = ["NOAA", "BLS", "BLS_ex2020"].index(label)
            for k, entry in summaries(y, sizes, 27012600 + index, "fixed", z):
                bound = bounds[label, k]
                entry.update(
                    z=z,
                    drift=abs(y.mean() - z),
                    largest=dates[np.argmax(y)],
                    priority_length=bound["length"],
                    priority_lower=bound["lower"],
                    priority_upper=bound["upper"],
                    priority_drift=max(bound["upper"] - z, z - bound["lower"]),
                )
                fixed[label, k] = entry
            for law, seed in streams.items():
                for k, entry in summaries(y, sizes, seed + index, law):
                    models[law][label, k] = entry
                for k, entry in drift_rows(index, law, sizes, x, weight, w, t, train, use):
                    drift[law][label, k] = entry
    nb = check_rows(out, "audit_blocks.csv", grouped)
    nf = check_rows(out, "audit_fixed.csv", fixed)
    npanel = check_rows(out, "audit_priority.csv", bounds)
    nm = sum(check_rows(out, "audit_models.csv", models[law], law) for law in streams)
    nd = sum(check_rows(out, "audit_drift.csv", drift[law], law) for law in streams)
    print(
        f"PASS {nf} fixed-panel, {nb} block, {npanel} priority, {nm} model and "
        f"{nd} drift audit cells. BLS fixed-panel misses forced exactly for k=26 through 80.",
        flush=True,
    )
