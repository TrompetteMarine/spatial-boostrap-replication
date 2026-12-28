"""Reproduce the observed wage comparisons in Table 1 from archived summaries."""

import csv
from math import exp, expm1

import numpy as np

from wages import DATA, decode

DESIGNS = ("cfm", "local", "intermediate", "wide")
GROUPS = ("men", "women")


def changes(group):
    # Decode both releases before loading the reference or numerical threshold labels.
    waves = []
    for year in (1979, 1988):
        waves.append(
            {
                name: r
                for name, d, r, valid, _, _ in decode(DATA / f"cfm_{group}_{year}.csv")
                if d == 8 and valid.all()
            }
        )
    reference = np.loadtxt(
        DATA / f"cfm_{group}_reference.csv", skiprows=1, delimiter=",", dtype=int
    )
    grid = np.loadtxt(DATA / f"cfm_{group}_grid.csv", skiprows=1, delimiter=",", usecols=1)
    for j, wave in enumerate(waves):
        wave["cfm"] = reference[:, j + 1]
    result = {}
    for key in DESIGNS:
        y0, y1 = [grid[wave[key] - 1] for wave in waves]
        result[key] = [100 * expm1(b - a) for a, b in zip(y0, y1, strict=True)]
    assert result["wide"] == result["cfm"]
    amounts = [[exp(y) for y in grid[wave["cfm"] - 1]] for wave in waves]
    return amounts, result


def plot(lines):
    ink, muted, teal, orange, rule = "#14314a", "#41556a", "#00716a", "#b14516", "#d8e3e7"
    nodes = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 462" role="img" aria-labelledby="title desc">',
        '<title id="title">Real hourly wage changes, 1979 to 1988</title>',
        '<desc id="desc">The wide release matches the CFM benchmark at all 961 probabilities for each sex. With eight decimals, the local recovery formula even reverses the direction of the female median wage change.</desc>',
        '<rect width="1100" height="462" fill="white"/><g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def label(x, y, t, col=ink, size=15, weight=400, anchor="start"):
        nodes.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{col}">{t}</text>'
        )

    def path(d, color=rule, width=1, extra=""):
        nodes.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" {extra}/>')

    label(30, 40, "Real hourly wage changes, 1979 to 1988", size=24, weight=700)
    label(
        30,
        68,
        "Change at the same percentile, using spatial variances rounded to eight decimals",
        muted,
        16,
    )
    path("M32 98h37", teal, 3)
    label(79, 103, "CFM and wide windows", teal, 15, 700)
    path("M340 98h37", orange, 2.5, 'stroke-dasharray="7 3"')
    label(386, 103, "Local windows", orange, 15, 700)
    for group, left in zip(GROUPS, [84, 619], strict=True):
        label(left, 144, group.capitalize(), ink, 19, 700)

        def x(p):
            return left + 4.5 * p

        def y(delta):
            return 230 - 2.25 * delta

        for pct in [-60, -40, -20, 0, 20]:
            path(f"M{left} {y(pct)}h450", rule if pct else muted)
            label(left - 9, y(pct) + 5, f"{pct}%", muted, 14, 400, "end")
        for p in (10, 30, 50, 70, 90):
            label(x(p), 390, p, muted, 14, 400, "middle")
        path(f"M{x(50)} 160V365", muted, 1, 'stroke-dasharray="2 4"')
        for k, c, attr in [("local", orange, 'stroke-dasharray="7 3"'), ("cfm", teal, "")]:
            data = lines[group][k]
            d = f"M{x(2)} {y(data[0]):.2f}"
            for i, v in enumerate(data[1:], 1):
                if v != data[i - 1]:
                    d += f"H{x(2 + i / 10):.2f}V{y(v):.2f}"
            path(d + f"H{x(98)}", c, 2, attr)
            nodes.append(
                f'<circle cx="{x(50)}" cy="{y(data[480]):.2f}" r="5" stroke="white" fill="{c}"/>'
            )
        label(left + 225, 417, "Wage percentile", muted, 15, 400, "middle")
    label(
        30,
        449,
        "Observed CPS quantiles on the original pooled grids. Dots mark medians. Curves use consecutive grid ranks without smoothing.",
        muted,
        14,
    )
    return "\n".join(nodes + ["</g></svg>"]) + "\n"


def run(out):
    curves = {}
    with (out / "wage_comparison.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            ["group", "percentile", "cfm_1979", "cfm_1988", *[k + "_pct" for k in DESIGNS]]
        )
        for group in GROUPS:
            (a, b), c = changes(group)
            curves[group] = c
            for pct in [10, 50, 90]:
                j = 10 * pct - 20
                writer.writerow(
                    [
                        group,
                        pct,
                        f"{a[j]:.6f}",
                        f"{b[j]:.6f}",
                        *[f"{c[key][j]:.6f}" for key in DESIGNS],
                    ]
                )
    (out / "wage_comparison.svg").write_text(plot(curves), encoding="utf-8")
