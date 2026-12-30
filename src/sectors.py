"""Simulate honest intervals for aggregate exposure to eight sector shocks."""

import csv
from pathlib import Path

import numpy as np
from scipy.stats import chi2

OUT = Path(__file__).resolve().parents[1] / "results"
SEED = 271828
TRIALS = 2_000
M = 512
N = 8
LEVEL = 0.95
SCENARIOS = (
    ("stable", 1, 1, 0),
    ("sector", 3, 1, 0),
    ("common", 1, 3, 0),
    ("common", 1, 3, 2),
)


def sector_field(draws, v, u):
    return np.sqrt(v) * draws[..., :N] + np.sqrt(u / N) * draws[..., N:]


def reading(y):
    """Rescale the conditional variance of a uniformly chosen sector."""
    return N * y.var(axis=-1, ddof=0) / (N - 1)


def pivot(means, dof, level):
    """Equal-tail confidence limits when dof * mean / parameter is chi-squared."""
    tail = (1 - level) / 2
    low, high = chi2.ppf([tail, 1 - tail], dof)
    return dof * means / high, dof * means / low


def endpoints():
    rng = np.random.Generator(np.random.PCG64(SEED))
    archive_w = np.empty(TRIALS)
    archive_t = np.empty(TRIALS)
    target_t = {key: np.empty(TRIALS) for key in ("stable", "sector")}
    batch = 20
    for start in range(0, TRIALS, batch):
        sl = slice(start, min(start + batch, TRIALS))
        draws = rng.standard_normal((sl.stop - start, 2, M, N + 1))
        archive = sector_field(draws[:, 0], 1, 1)
        archive_w[sl] = (archive.sum(axis=-1) ** 2 / N).mean(axis=-1)
        archive_t[sl] = reading(archive).mean(axis=-1)

        # The same target innovations isolate the effect of each variance change.
        stable = reading(sector_field(draws[:, 1], 1, 1))
        common = reading(sector_field(draws[:, 1], 1, 3))
        np.testing.assert_allclose(stable, common, rtol=1e-12, atol=1e-13)
        target_t["stable"][sl] = stable.mean(axis=-1)
        target_t["sector"][sl] = reading(sector_field(draws[:, 1], 3, 1)).mean(axis=-1)
    target_t["common"] = target_t["stable"]

    baseline = pivot(archive_w, M, LEVEL)
    marginal = LEVEL ** (1 / 3)
    df = M * (N - 1)
    wl, wh = pivot(archive_w, M, marginal)
    al, ah = pivot(archive_t, df, marginal)
    for name, v, u, b in SCENARIOS:
        tl, th = pivot(target_t[name], df, marginal)
        lo = np.maximum(0, wl + tl - ah - b)
        hi = wh + th - al + b
        yield name, v, u, b, "archive", *baseline
        yield name, v, u, b, "corrected", lo, hi


def summary(name, v, u, b, method, lo, hi):
    truth = v + u
    hit = (lo <= truth) & (truth <= hi)
    length = np.maximum(0, hi - lo)
    proportion = hit.mean()
    return {
        "scenario": name,
        "v": v,
        "u": u,
        "drift_bound": b,
        "truth": truth,
        "method": method,
        "trials": len(hit),
        "hits": hit.sum(),
        "coverage_pct": f"{100 * proportion:.6f}",
        "mcse_coverage_pp": f"{100 * np.sqrt(proportion * (1 - proportion) / len(hit)):.6f}",
        "mean_length": f"{length.mean():.9f}",
        "mcse_length": f"{length.std(ddof=1) / np.sqrt(len(hit)):.9f}",
        "empty": (hi < lo).sum(),
    }


def run(out=OUT):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    records = [summary(*args) for args in endpoints()]
    with (out / "sectors.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=records[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


if __name__ == "__main__":
    run()
