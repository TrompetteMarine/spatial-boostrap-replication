"""Chronological calibration of released US inflation standard errors."""

from pathlib import Path

import numpy as np
import pandas as pd

DATA = Path(__file__).resolve().parents[1] / "data"


def run(out):
    x = pd.read_csv(DATA / "cpi.csv")
    b = x.bootstrap_se.to_numpy() ** 2
    r = x.regular_se.to_numpy() ** 2
    pc = 100 * (x.cpi_u / x.cpi_u_lag12 - 1)
    summary = []
    held = []
    for year, start in [(2006, 0), (2007, 0), (2007, 12)]:
        split = 12 * (year - 2005)
        arch = slice(start, split)
        test = slice(split, split + 12)
        adj = (r[arch] - b[arch]).mean()
        forecasts = {
            "area": b[test],
            "corrected": b[test] + adj,
            "historical": np.repeat(r[arch].mean(), 12),
        }
        for j, t in enumerate(range(split, split + 12)):
            held.append(
                [
                    2005 + start // 12,
                    x.month[t],
                    pc[t],
                    pc[t] ** 2,
                    r[t],
                    *(a[j] for a in forecasts.values()),
                ]
            )
        for method, p in forecasts.items():
            error = p - r[test]
            summary.append(
                [
                    2005 + start // 12,
                    year,
                    method,
                    adj if method == "corrected" else 0.0,
                    np.abs(error).mean(),
                    error.mean(),
                    np.mean(error**2) ** 0.5,
                ]
            )
    for name, rows, cols in [
        (
            "cpi_holdout",
            held,
            "archive_start month cpi_change_pp squared_change regular_variance area corrected historical",
        ),
        ("cpi_errors", summary, "archive_start test_year method adjustment mae mean_error rmse"),
    ]:
        pd.DataFrame(rows, columns=cols.split()).to_csv(
            out / f"{name}.csv", index=False, float_format="%.10f"
        )
