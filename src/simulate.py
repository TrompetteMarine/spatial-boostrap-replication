"""Regenerate the grid table and the simulation on the 48-state layout."""

import numpy as np
import pandas as pd
from scipy.stats import chi2

from methods import BASE, SIDE, envelope, geometry, intersection, paired, triple


def record(scenario, method, truth, start, lo, hi, **extra):
    return pd.DataFrame(
        dict(
            scenario=scenario,
            method=method,
            truth=truth,
            draw=start + np.arange(len(lo)),
            lower=lo,
            upper=hi,
            hit=(lo <= truth) & (truth <= hi),
            length=np.maximum(0, hi - lo),
            empty=lo > hi,
            **extra,
        )
    )


def save(data, out, stem):
    df = pd.concat(data, ignore_index=True)
    df.to_csv(
        out / (stem + "_draws.csv.gz"),
        index=False,
        float_format="%.12g",
        compression={"method": "gzip", "mtime": 0},
    )
    summary = (
        df.groupby(["scenario", "method", "truth"], sort=False)
        .agg(
            runs=("hit", "size"),
            hits=("hit", "sum"),
            coverage=("hit", "mean"),
            length=("length", "mean"),
            se_length=("length", "sem"),
            empty=("empty", "sum"),
        )
        .reset_index()
    )
    return summary


def spectrum():
    """Eigenvalues of G_s on the periodic 12 by 12 grid."""
    u, v = np.indices((12, 12))
    u, v = np.minimum(u, 12 - u), np.minimum(v, 12 - v)
    eig = np.stack([np.fft.fft2(triple(u, v, s, 12) / 144).ravel() for s in (1, 2)])
    assert np.abs(eig.imag).max() < 1e-14 and np.abs(eig[:, 0]).max() < 1e-14
    eig[:, 0] = 0
    return eig.real


def grid_summary(x, weights):
    energy = np.abs(np.fft.fft2(x, norm="ortho")) ** 2
    return energy.reshape(*x.shape[:2], 144) @ weights.T


def grid(out):
    m = 512
    rng = np.random.Generator(np.random.PCG64(260326))
    # Preserve the published stream. Its first 2,000 trials with 128 fields per sample
    # consumed 144+1 normals per sample and 36 tile normals per field.
    for _ in range(100):
        rng.standard_normal(20 * 128 * (2 * 145 + 36))
    assert rng.bit_generator.state["state"]["state"] == 239504371647144279110410003391892656361
    weights = spectrum()
    rows = []

    def sample():
        return rng.normal(size=(20, m, 12, 12)) * np.sqrt(0.5) + rng.normal(size=(20, m, 1, 1)) * (
            np.sqrt(1.5) / 12
        )

    for start in range(0, 2000, 20):
        x = sample()
        w = (x.sum(axis=(-2, -1)) / 12) ** 2
        a, ra = paired(w[:, :, None] - grid_summary(x, weights))
        sums = w.sum(axis=1)
        al, au = (sums / chi2.ppf(prob, m) for prob in (0.975, 0.025))
        target = sample()
        tiles = rng.normal(size=(20, m, 6, 6)).repeat(2, 2).repeat(2, 3)
        stable = paired(grid_summary(target, weights))
        local = paired(grid_summary(target + tiles, weights))
        # A constant shift is annihilated exactly, so the two shock cases
        # and the stable case share all target readings.
        for label, obs, truth, drift in [
            ("stable", stable, 2, 0),
            ("tiles", local, 6, 0),
            ("common_zero", stable, 5, 0),
            ("common_three", stable, 5, 3),
        ]:
            t, rt = obs
            lo, hi = intersection(a + t, ra + rt + drift)
            rows.append(record(label, "archive", truth, start, al, au))
            rows.append(record(label, "signed", truth, start, lo, hi))
    return save(rows, out, "grid")


def quadratic(fields, matrices):
    return np.stack([((fields @ b) * fields).sum(axis=2) for b in matrices], axis=-1)


def irregular(states, out):
    n = len(states)
    u, v, distance = geometry(states)
    cov = 0.5 * np.eye(n) + 0.5 * np.exp(-(u + v) / 900)
    root = np.linalg.cholesky(cov)
    truth = cov.sum() / n
    tau = np.array([abs(cov[distance > s]).sum() / n for s in BASE])
    g = np.stack([triple(u, v, s) / n for s in BASE])
    h = 1 / n - g
    den = 1 - 25 * (BASE / SIDE) ** 2
    assert np.all(abs(np.einsum("ijk,jk->i", h, cov)) <= tau / den + 1e-10)
    rng = np.random.Generator(np.random.PCG64(26122603))
    rows = []
    for start in range(0, 1500, 25):
        x = rng.normal(size=(25, 96, n)) @ root.T
        y = rng.normal(size=(25, 512, n)) @ root.T
        upper = np.stack([envelope(field, distance, BASE, np.zeros(len(BASE))) for field in x])
        a, ra = paired(quadratic(x, h))
        t, rt = paired(quadratic(y, g))
        for method, center, radius in [
            ("absolute", t, rt + upper / den),
            ("signed", a + t, ra + rt),
            ("omit_archive_radius", a + t, rt),
        ]:
            lo, hi = intersection(center, radius)
            rows.append(
                record(
                    "state_decay",
                    method,
                    truth,
                    start,
                    lo,
                    hi,
                    tail1600=tau[-1],
                    bound1600=upper[:, -1],
                )
            )
    return save(rows, out, "irregular")


def run(states, out):
    summary = pd.concat([grid(out), irregular(states, out)], ignore_index=True)
    summary.to_csv(out / "simulations.csv", index=False, float_format="%.12g")
    print(summary.round(5).to_string(index=False), flush=True)
