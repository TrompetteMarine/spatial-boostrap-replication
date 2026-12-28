"""Generate an accessible SVG comparing release precision and CPI holdouts."""

from collections import defaultdict
from csv import DictReader


def svg(out):
    base = "#172f45"
    teal = "#00716a"
    orange = "#b14317"
    gray = "#506273"
    line = "#dbe4e9"
    f = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 390" role="img" aria-labelledby="title desc">',
        '<title id="title">Wage recovery and annual inflation calibration</title>',
        '<desc id="desc">Wider windows recover all wage quantiles at eight decimals. Narrow local windows need sixteen. CPI correction worsens mean absolute error in 2006 and improves it in 2007.</desc>',
        '<rect width="1100" height="390" fill="white"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def text(x, y, t, col=base, size=15, weight=400, anchor="start"):
        f.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-weight="{weight}" font-size="{size}" fill="{col}">{t}</text>'
        )

    def path(d, color=line, width=1):
        f.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{width}"/>')

    path("M578 25 V362")
    text(32, 42, "US wage quantiles", size=23, weight=700)
    text(32, 72, "Matches among 3,844 published grid entries", gray, 16)
    text(614, 42, "US inflation variance", size=23, weight=700)
    text(614, 72, "Mean absolute error against BLS estimates", gray, 16)
    with (out / "wages.csv").open() as f1:
        counts = defaultdict(int)
        for row in DictReader(f1):
            counts[row["design"], int(row["decimals"])] += int(row["matched"])
    for j in (0, 25, 50, 75, 100):
        y = 301 - 1.6 * j
        path(f"M85 {y} H527")
        text(74, y + 5, f"{j}%", gray, 14, anchor="end")
    for i, d in enumerate(range(4, 17, 2)):
        text(88 + 72 * i, 326, d, gray, 14, anchor="middle")
    for name, color, start, label in [
        ("wide", teal, 36, "Wide"),
        ("intermediate", gray, 164, "Intermediate"),
        ("local", orange, 364, "Local"),
    ]:
        path(f"M{start} 105 h24", color, 3)
        text(start + 31, 110, label, color, 15, 700)
        p = [
            (88 + 72 * i, 301 - 160 * counts[name, d] / 3844) for i, d in enumerate(range(4, 17, 2))
        ]
        path("M" + " L".join(f"{x} {y:.2f}" for x, y in p), color, 2.7)
        for x, y in p:
            f.append(
                f'<circle cx="{x}" cy="{y:.2f}" r="4" fill="white" stroke="{color}" stroke-width="2.5"/>'
            )
    text(300, 362, "Decimal places in released variances", gray, 15, anchor="middle")
    with (out / "cpi_errors.csv").open() as f2:
        e = {
            (r["test_year"], r["method"]): float(r["mae"])
            for r in DictReader(f2)
            if r["archive_start"] == "2005"
        }
    for i, yr in enumerate(("2006", "2007")):
        y = 107 + 125 * i
        text(614, y, yr, size=17, weight=700)
        for j, (k, c, title) in enumerate(
            [
                ("area", gray, "Area"),
                ("corrected", teal, "Corrected"),
                ("historical", orange, "Historical"),
            ]
        ):
            level = e[yr, k] * 1000
            width = level * 19
            top = y + 13 + j * 28
            text(615, top + 14, title, gray, 14)
            f.append(f'<rect x="714" y="{top}" width="{width:.2f}" height="16" fill="{c}"/>')
            text(724 + width, top + 14, f"{level:.2f}", c, 14, 700)
    text(614, 362, "Units of 0.001 squared percentage points", gray, 15)
    f.extend(["</g>", "</svg>"])
    return "\n".join(f) + "\n"


def run(out):
    (out / "economics.svg").write_text(svg(out), encoding="utf-8")
