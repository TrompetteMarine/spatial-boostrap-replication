"""Verify the transmitted finite p=2 entropy cutoffs in higher precision."""

import csv
from decimal import Decimal as D
from decimal import localcontext


def run(folder):
    with localcontext() as ctx:
        ctx.prec = 75
        verify(folder)


def verify(folder):
    with (folder / "moments.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 360
    assert len({(r["panel"], r["k"], r["method"]) for r in rows}) == len(rows)
    assert sum(int(r["finite"]) for r in rows) == 269
    for r in rows:
        if r["finite"] == "1" and r["runs"] != "0":
            assert abs(float(r["coverage"]) - int(r["hits"]) / int(r["runs"])) < 1e-10
    for name, kmin, hits, reference in [
        ("NOAA", 8, 47019, 49857),
        ("BLS", 284, 1, -1),
        ("BLS_ex2020", 18, 38031, 49949),
    ]:
        table = {r["method"]: r for r in rows if r["panel"] == name and r["k"] == "48"}
        assert int(table["oracle2"]["k_min"]) == kmin
        assert int(table["gaussian"]["hits"]) == hits
        assert int(table["oracle2"]["hits"]) == reference
        if name == "BLS":
            assert int(table["archive2"]["hits"]) == 13844
    residuals = []
    for r in rows:
        if r["finite"] == "1" and r["p"] == "2":
            j, a, b, d = [D(r[z]) for z in ("j", "a", "B", "delta")]
            value = j * (a / b * a.ln() + (1 - a / b) * ((b - a) / (b - 1)).ln()) + d.ln()
            residuals.append((float(value), r["panel"], r["method"], j))
    print("75-digit decimal entropy residual extrema", min(residuals), max(residuals))
    assert 0 < min(residuals)[0] and max(residuals)[0] < 1e-9
    print("PASS strict conservative signs at the transmitted digits on", len(residuals), "cutoffs")
