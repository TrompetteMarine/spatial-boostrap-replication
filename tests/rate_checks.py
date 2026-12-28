"""Independent geometry, row, moment and saved-statistic checks for the rate study."""

import itertools
from math import sqrt

import numpy as np
import pandas as pd
import raw_panels
from scipy.spatial.distance import pdist, squareform

SIZES = (32, 128, 512, 2048, 8192)
PANELS = ("NOAA", "BLS", "BLS_ex2020")
WIDTHS = (400, 1600)


def match(a, b):
    np.testing.assert_allclose(a, b, atol=1e-9, rtol=1e-8, equal_nan=False)


def probes():
    """Reconstruct released scores from the independent raw parser."""
    for name, load in zip(PANELS[:2], (raw_panels.noaa, raw_panels.bls)):
        coords, history = load()
        years = sorted(history)[-10:]
        yield name, coords, np.vstack([history[y] for y in years])
        if name == "BLS":
            yield PANELS[2], coords, np.vstack([history[y] for y in years if y != 2020])


def compute(coords, x, s):
    """Use a piecewise flat-top weight and polarization instead of three windows."""
    n = len(coords)
    dx, dy = [pdist(coords[:, [j]]) for j in (0, 1)]
    assert max(dx.max(), dy.max()) < 6000
    a, b = np.maximum(dx, dy) / s, np.minimum(dx, dy) / s
    flat = np.select(
        [a <= 1, a <= 2, a <= 3],
        [1.0, 1 + (a - 1) * (1 - b) / 2, (3 - a) * (3 - b) / 2],
        0.0,
    )
    h = squareform((1 - flat) / (n * (1 - (5 * s / 12000) ** 2)))
    g = 1.0 / n - h
    y = x * np.where(coords[:, 0] >= np.median(coords[:, 0]), 1.0, -1.0)
    z = np.vstack([x, y, x + y, x - y])

    def polar(vals):
        aa, bb, plus, minus = np.split(vals, 4)
        match(plus + minus, 2 * (aa + bb))
        return np.column_stack([aa, (plus - minus) / 4, bb])

    w = polar(np.square(z.sum(axis=1)) / n)
    t = w - polar(np.sum((z @ h) * z, axis=1))
    return w, t, np.linalg.norm(g), np.linalg.norm(h)


def exact_radius(x, m, law, count, budget):
    """Integrate over the row and switch distribution before applying vBE."""
    level = x.mean()
    nu = 2 if law == "rows" else 1.5
    scale = ((1, 1),)
    if law == "rare":
        low = 1 / (1 + m ** (-1 / 3))
        scale = ((low, 1 - 1 / m), (low * (1 + m ** (2 / 3)), 1 / m))
        match(sum(z * prob for z, prob in scale), 1)
    moment = sum(prob * np.mean(abs(z * x - level) ** nu) for z, prob in scale)
    return (2 * count * moment / budget) ** (1 / nu) / count


def op(triples):
    """Explicit singular values of symmetric score matrices."""
    return np.linalg.svd(triples[:, [0, 1, 1, 2]].reshape(-1, 2, 2), compute_uv=False)[:, 0]


def run(out):
    verify(out, SIZES, "")
    verify(out, (32768, 131072, 524288, 2097152, 8388608), "_extended")


def verify(out, sizes, suffix):
    import rates

    key = ["panel", "law", "s", "p"]
    index = list(itertools.product(PANELS, ("rows", "rare"), WIDTHS, (1, 2)))
    values = pd.read_csv(out / f"rates{suffix}.csv").set_index(key + ["m"], verify_integrity=True)
    slopes = pd.read_csv(out / f"rate_slopes{suffix}.csv").set_index(key, verify_integrity=True)
    assert set(values.index) == {(*k, m) for k in index for m in sizes}
    assert set(slopes.index) == set(index)

    for name, coords, x in probes():
        for s in WIDTHS:
            w, t, fg, fh = compute(coords, x, s)
            actual = rates.readings(x, pd.DataFrame(coords, columns=["x", "y"]), s)
            match(actual[0], w)
            match(actual[1], t)
            # Distinct archives and targets in the finite calculation, including
            # indefinite errors and both signs of their traces.
            err = t + np.roll(w - t, 1, axis=0) - w.mean(axis=0)
            match(rates.op(err), op(err))
            assert np.std(t[:, 0]) > 0
            for law, p in itertools.product(("rows", "rare"), (1, 2)):
                k = (name, law, s, p)
                theta = w[:, 0].mean()
                norm = theta if p == 1 else op(w.mean(axis=0, keepdims=True))[0]
                errors, ses = [], []
                for m in sizes:
                    z = values.loc[(*k, m)]
                    match([z.theta, z.norm, z.g_fro, z.h_fro], [theta, norm, fg, fh])
                    assert z.seed == 28122026 + 100 * PANELS.index(name) + m
                    assert z.runs == 32768 and z.risk > 0 and z.se > 0
                    assert abs(z.target_error - z.archive_error) - 1e-9 <= z.risk
                    assert z.risk <= z.target_error + z.archive_error + 1e-9
                    if law == "rare":
                        bound = (1 - 1 / m) ** (2 * m) / (1 + m ** (1 / 3))
                        assert z.risk + 5 * z.se >= bound, (k, m, "no-shock diagnostic")
                    if p == 1:
                        length = 2 * sum(
                            exact_radius(y, m, law, m, 0.025) for y in (t[:, 0], w[:, 0] - t[:, 0])
                        )
                        match(z.length, length / theta)
                        widths = sum(
                            exact_radius(y, m, law, count, 0.05 / 3)
                            for y, count in (
                                (t[:, 0], m),
                                (w[:, 0] - t[:, 0], m),
                                (w[:, 0], m // 2),
                            )
                        )
                        assert (
                            np.isfinite(z.drift_excess) and z.drift_excess >= widths / theta - 1e-8
                        )
                        for hit in (z.coverage, z.joint):
                            assert 0 <= hit <= 1
                            match(hit, round(hit * z.runs) / z.runs)
                            assert hit >= 0.95 - 4 * sqrt(0.95 * 0.05 / z.runs), (k, m, hit)
                    else:
                        assert z[["length", "coverage", "drift_excess", "joint"]].isna().all()
                    errors.append(z.risk)
                    ses.append(z.se)
                # Independent five-point OLS via an explicit design inverse.
                design = np.column_stack([np.ones(len(sizes)), np.log(sizes)])
                weights = np.linalg.pinv(design)[1]
                row = slopes.loc[k]
                match(
                    [row.slope, row.se, row.ratio],
                    [
                        weights @ np.log(errors),
                        np.linalg.norm(weights * ses / errors),
                        errors[-1] / errors[0],
                    ],
                )
    # Compare against the manuscript separately from the internal regression checks.
    benchmark = {
        "": ((-0.501, -0.496, -0.498), (-0.318, -0.419, -0.345)),
        "_extended": ((-0.500, -0.500, -0.501), (-0.330, -0.382, -0.332)),
    }
    for i, law in enumerate(("rows", "rare")):
        for name, reported in zip(PANELS, benchmark[suffix][i], strict=True):
            actual = slopes.loc[(name, law, 1600, 1)]
            assert round(actual.slope, 3) == reported
            if name == "BLS" and law == "rare" and suffix:
                assert round(actual.se, 3) == 0.006
    print(
        "PASS 120 rate cells and 24 slopes, including raw rows, kernels, "
        "operator errors on fixtures, scalar radii and slope uncertainty"
    )
