"""Fixed-layout replication experiment for the transfer rate.

The simulation unit is one independent archive and target pair. Random signs
cancel from all readings. No historical month is treated as an iid trial.
"""

import numpy as np
import pandas as pd

from methods import geometry, triple
from panels import temperature, unemployment

WIDTHS = (400, 1600)
SIZES = (32, 128, 512, 2048, 8192)
EXTENDED = (32768, 131072, 524288, 2097152, 8388608)
RUNS = 32768


def op(x):
    """Spectral norm of real symmetric two-score matrices packed 11,12,22."""
    u, v, w = x.T
    return np.abs((u + w) / 2) + np.hypot((u - w) / 2, v)


def form(frame, s):
    u, v, _ = geometry(frame)
    return triple(u, v, s) / len(frame)


def readings(x, frame, s):
    g = form(frame, s)
    axis = np.asarray(frame.x)
    y = x * np.where(axis >= np.median(axis), 1.0, -1.0)
    a, b = x.sum(1), y.sum(1)
    w = np.column_stack((a * a, a * b, b * b)) / x.shape[1]
    gx, gy = x @ g, y @ g
    t = np.column_stack(((gx * x).sum(1), (gx * y).sum(1), (gy * y).sum(1)))
    return w, t


def panels():
    for i, load in enumerate((temperature, unemployment)):
        frame, hist, dates = load()
        x = hist[-10:].reshape(-1, len(frame))
        yield i, ("NOAA", "BLS")[i], frame, x
        if i:
            mask = np.repeat(np.array(list(dates)[-10:]) != 2020, 12)
            yield 2, "BLS_ex2020", frame, x[mask]


def block(rng, x, m, count):
    """Joint ordinary and rare averages from shared empirical draws.

    Conditionally allocate active and inactive fields separately. An active
    field carries the original reading in both laws plus the rare increment.
    """
    prob = np.full(len(x), 1 / len(x))
    j = rng.binomial(count, 1 / m, RUNS)
    active = rng.multinomial(j, prob) @ x
    total = rng.multinomial(count - j, prob) @ x + active
    return total / count, (total + m ** (2 / 3) * active) / (count * (1 + m ** (-1 / 3)))


def radius(values, m, count, rare, error):
    """Oracle central moment at a single prespecified width."""
    mu = values.mean()
    if rare:
        nu = 1.5
        z = 1 / (1 + m ** (-1 / 3))
        moment = (1 - 1 / m) * np.mean(np.abs(z * values - mu) ** nu)
        moment += np.mean(np.abs(z * (1 + m ** (2 / 3)) * values - mu) ** nu) / m
    else:
        nu, moment = 2.0, np.mean((values - mu) ** 2)
    return (2 * moment / error) ** (1 / nu) / count ** (1 - 1 / nu)


def sample(i, name, frame, x, sizes):
    wt = [readings(x, frame, s) for s in WIDTHS]
    w = wt[0][0]
    target = np.hstack([w, *[t for _, t in wt]])
    archive = np.hstack([w - t for _, t in wt])
    norms = []
    for s in WIDTHS:
        g = form(frame, s)
        norms.append((np.linalg.norm(g), np.linalg.norm(1 / len(g) - g)))
    omega = w.mean(0, keepdims=True)
    theta = omega[0, 0]
    for m in sizes:
        seed = 28122026 + 100 * i + m
        rng = np.random.Generator(np.random.PCG64(seed))
        k = m // 2
        audit = block(rng, target, m, k)
        rest = block(rng, target, m, m - k)
        aux = block(rng, archive, m, m)
        for rare, law in enumerate(("rows", "rare")):
            release = (audit[rare] + rest[rare]) / 2
            direct = audit[rare][:, 0]
            for j, s in enumerate(WIDTHS):
                t = wt[j][1]
                a = release[:, 3 * (j + 1) : 3 * (j + 2)] - t.mean(0)
                b = aux[rare][:, 3 * j : 3 * (j + 1)] - (w - t).mean(0)
                for p in (1, 2):
                    # For two equal blocks the midpoint directional median
                    # is the full mean in every direction. No fit error.
                    norm = theta if p == 1 else op(omega)[0]
                    loss = (lambda z: np.abs(z[:, 0])) if p == 1 else op
                    err = loss(a + b) / norm
                    result = dict(
                        panel=name,
                        law=law,
                        s=s,
                        m=m,
                        p=p,
                        runs=RUNS,
                        theta=theta,
                        norm=norm,
                        risk=err.mean(),
                        se=err.std(ddof=1) / np.sqrt(RUNS),
                        target_error=loss(a).mean() / norm,
                        archive_error=loss(b).mean() / norm,
                        g_fro=norms[j][0],
                        h_fro=norms[j][1],
                        seed=seed,
                    )
                    if p == 1:
                        terms = [(t[:, 0], m), ((w - t)[:, 0], m), (w[:, 0], k)]
                        r = sum(radius(y, m, count, rare, 0.025) for y, count in terms[:2])
                        ta, tb, td = [radius(y, m, count, rare, 0.05 / 3) for y, count in terms]
                        joint = (
                            (np.abs(a[:, 0]) <= ta)
                            & (np.abs(b[:, 0]) <= tb)
                            & (np.abs(direct - theta) <= td)
                        )
                        excess = (np.abs(a[:, 0] + b[:, 0] + theta - direct) + ta + tb + td) / theta
                        result.update(
                            length=2 * r / theta,
                            coverage=np.mean(err <= r / theta),
                            drift_excess=excess.mean(),
                            joint=joint.mean(),
                        )
                    yield result


def summarize(df, sizes):
    keys = ["panel", "law", "s", "p"]
    for key, sub in df.groupby(keys, sort=False):
        sub = sub.sort_values("m")
        assert tuple(sub.m) == sizes
        x = np.log(sub.m.to_numpy())
        x -= x.mean()
        weights = x / np.dot(x, x)
        risk = sub.risk.to_numpy()
        yield dict(
            zip(keys, key),
            slope=weights @ np.log(risk),
            se=np.linalg.norm(weights * sub.se.to_numpy() / risk),
            ratio=risk[-1] / risk[0],
        )


def run(out, studies=(("", SIZES), ("_extended", EXTENDED))):
    for suffix, sizes in studies:
        df = pd.DataFrame(r for args in panels() for r in sample(*args, sizes))
        assert len(df) == 120
        df.to_csv(out / f"rates{suffix}.csv", index=False, float_format="%.15g")
        pd.DataFrame(summarize(df, sizes)).to_csv(
            out / f"rate_slopes{suffix}.csv", index=False, float_format="%.15g"
        )
