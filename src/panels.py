"""Data construction and retrospective reconstruction of block second moments."""

from pathlib import Path
import tarfile

import numpy as np
import pandas as pd

from methods import geometry, kernel, triple

DATA = Path(__file__).resolve().parents[1] / "data"


def project(frame, lat, lon):
    """Lambert azimuthal equal-area coordinates, kilometres from 39 N, 96 W."""
    phi, lam = np.radians(frame[lat].to_numpy()), np.radians(frame[lon].to_numpy() + 96)
    a = np.radians(39.0)
    k = 6371 * np.sqrt(
        2 / (1 + np.sin(a) * np.sin(phi) + np.cos(a) * np.cos(phi) * np.cos(lam))
    )
    frame["x"] = k * np.cos(phi) * np.sin(lam)
    frame["y"] = k * (np.cos(a) * np.sin(phi) - np.sin(a) * np.cos(phi) * np.cos(lam))
    return frame


def unemployment():
    states = pd.read_csv(DATA / "CenPop2020_Mean_ST.txt", encoding="utf-8-sig")
    states = states[(states.STATEFP <= 56) & ~states.STATEFP.isin([2, 11, 15])].copy()
    assert len(states) == 48 and states.STATEFP.is_unique
    states["series"] = ["LASST%02d" % k + "0" * 12 + "3" for k in states.STATEFP]
    raw = pd.read_csv(DATA / "la.data.3.AllStatesS", sep="\t", dtype=str)
    raw.columns = raw.columns.str.strip()
    raw["series"] = raw.series_id.str.strip()
    raw = raw.loc[
        raw.series.isin(states.series)
        & raw.period.str.strip().isin(["M%02d" % j for j in range(1, 13)])
    ].copy()
    raw["ym"] = raw.year.astype(int) * 100 + raw.period.str.strip().str[1:].astype(int)
    a = raw.pivot(index="ym", columns="series", values="value").loc[
        197612:202412, states.series
    ]
    assert len(a) == 577 and a.iloc[0, 0].strip() == "7.1"
    scores = np.diff(a.to_numpy(float), axis=0).reshape(48, 12, 48)
    assert np.isfinite(scores).all()
    return project(states, "LATITUDE", "LONGITUDE"), scores, range(1977, 2025)


def temperature():
    rows = (DATA / "ushcn-v2.5-stations.txt").read_text(encoding="latin-1").splitlines()
    frame = pd.DataFrame(
        [[s[:11], float(s[12:20]), float(s[21:30]), s[38:40]] for s in rows],
        columns=["station", "lat", "lon", "state"],
    )
    index = {k: i for i, k in enumerate(frame.station)}
    assert len(index) == len(rows) == 1218
    raw = np.full((2, len(frame), 80, 12), np.nan)
    # Precipitation availability is part of the frozen network definition.
    for channel, name in enumerate(["tavg", "prcp"]):
        used = set()
        with tarfile.open(DATA / (name + ".tar.gz"), "r:gz") as f:
            for file in f:
                if not file.isfile():
                    continue
                assert file.name.startswith("./ushcn.v2.5.5.20261225/")
                sid = Path(file.name).name[:11]
                assert sid in index and sid not in used
                used.add(sid)
                for line in f.extractfile(file):
                    assert len(line.rstrip(b"\n\r")) == 124 and line[:11].decode() == sid
                    t = int(line[12:16]) - 1941
                    if not 0 <= t < 80:
                        continue
                    for m in range(12):
                        j = 16 + 9 * m
                        v = int(line[j : j + 6])
                        if (
                            v == -9999
                            or line[j + 6 : j + 7] == b"E"
                            or line[j + 7 : j + 8] != b" "
                            or (channel and v < 0)
                        ):
                            continue
                        raw[channel, index[sid], t, m] = v
        assert used == set(index)
    valid = np.isfinite(raw.reshape(2, len(frame), 40, 2, 12)).all(axis=(0, 3))
    scores = (raw[0, :, 1::2] / 100 - raw[0, :, ::2] / 100) / np.sqrt(2.0)
    scores[~valid] = 0.0
    frame["complete_training_pairs"] = valid[:, :20].sum(axis=(1, 2))
    eligible = frame.complete_training_pairs >= 216
    assert eligible.sum() == 1092
    frame = project(frame, "lat", "lon")
    return frame.loc[eligible], scores[eligible].transpose(1, 2, 0), range(1942, 2021, 2)


def moments(frame, fields, years, name, train_end, first_test):
    u, v, d = geometry(frame)
    weights = triple(u, v, 1600)
    scale = sum(kernel(u, v, b) for b in (300, 1200, 4800))
    np.testing.assert_allclose(weights[d <= 1600], 1, rtol=0, atol=2e-14)
    rows = []
    for year, x in zip(years, fields, strict=True):
        assert x.shape == (12, len(frame))
        second = x.T @ x / x.size
        w = np.sum(x.sum(axis=1) ** 2) / x.size
        t = (weights * second).sum()
        ell = (scale * second).sum()
        # The numerical floor from the original protocol never binds.
        assert ell > 1e-10
        np.testing.assert_allclose(second.sum(), w, atol=1.0e-10)
        role = "train" if year <= train_end else ("test" if year >= first_test else "unused")
        rows.append((name, year, role, w, t, ell))
    return pd.DataFrame(rows, columns=["panel", "end", "role", "W", "T1600", "L"])


def evaluate(blocks):
    training = blocks[blocks.role == "train"]
    test = blocks[blocks.role == "test"].copy()
    assert len(test) == 10
    coefficient = ((training.W - training.T1600) / training.L).mean()
    test["corrected"] = test.T1600 + coefficient * test.L
    return test, coefficient


def summarize(test, coefficient, sample):
    denominator = test.W.sum()
    return dict(
        panel=test.panel.iloc[0],
        sample=sample,
        blocks=len(test),
        coefficient=coefficient,
        sum_W=denominator,
        raw_pct=100 * (test.W - test.T1600).abs().sum() / denominator,
        corrected_pct=100 * (test.W - test.corrected).abs().sum() / denominator,
        share_2020_pct=(
            100 * test.loc[test.end == 2020, "W"].sum() / denominator
            if test.panel.iloc[0] == "Unemployment"
            else np.nan
        ),
    )


def run(out):
    stations, x, years = temperature()
    stations.to_csv(out / "network.csv", index=False)
    weather = moments(stations, x, years, "Temperature", 1980, 2002)
    states, x, years = unemployment()
    states.to_csv(out / "states.csv", index=False)
    economy = moments(states, x, years, "Unemployment", 2004, 2015)
    summaries = []
    for blocks in [weather, economy]:
        test, coef = evaluate(blocks)
        summaries.append(summarize(test, coef, "all"))
        if blocks is economy:
            summaries.append(summarize(test[test.end != 2020], coef, "exclude_2020"))
        blocks.loc[test.index, "corrected"] = test.corrected
    pd.concat([weather, economy]).to_csv(out / "blocks.csv", index=False, float_format="%.13g")
    frame = pd.DataFrame(summaries)
    frame.to_csv(out / "historical.csv", index=False, float_format="%.13g")
    print(frame.to_string(index=False), flush=True)
    return states
