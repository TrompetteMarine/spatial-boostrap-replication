"""Generate the three-panel web figure directly from the audit CSV files."""

import csv
from html import escape
from math import exp, factorial, fsum
from pathlib import Path

SERIES = {
    "NOAA": ("NOAA", "#18599b", "circle"),
    "BLS_ex2020": ("BLS excluding 2020", "#007660", "diamond"),
    "BLS": ("BLS", "#cc421d", "square"),
}
INK = "#162c40"
GRAY = "#495e70"


def read(out, key):
    with (out / f"audit_{key}.csv").open(newline="", encoding="utf-8") as file:
        return {
            (r["panel"], int(r["k"])): r
            for r in csv.DictReader(file)
            if r.get("law", "empirical") == "empirical" and int(r["k"]) % 12 == 0
        }


def check_region(row):
    # For even k, the chi-square survival function is a finite Poisson sum.
    # Both quantiles increase with k. Excluding the largest month fails the
    # lower cutoff from k=26. Including it fails the upper cutoff through k=80.
    def survival(k, x):
        return exp(-x / 2) * fsum((x / 2) ** j / factorial(j) for j in range(k // 2))

    n, p = int(row["n"]), float(row["top_share"])
    assert survival(26, n * (1 - p)) > 0.975 and survival(80, n * p) < 0.025


def run(out):
    fixed = read(out, "fixed")
    models = read(out, "models")
    check_region(fixed["BLS", 12])
    assert fixed.keys() == models.keys()
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="452" '
        'viewBox="0 0 1120 452" role="img" aria-labelledby="title desc">',
        '<title id="title">Inclusion, coverage and relative length by audit size</title>',
        '<desc id="desc">The fixed BLS panel has zero inclusion for every audit size '
        "from 26 to 80. Independent empirical draws have low coverage even at k = 120. "
        "The priority bounds apply only to the fixed panels.</desc>",
        '<rect width="1120" height="452" fill="white"/>',
        '<g font-family="DejaVu Sans, Arial, sans-serif" font-size="15">',
    ]
    add = svg.append

    def text(x, y, label, size=15, color=GRAY, anchor="start", bold=400):
        add(
            f'<text x="{x:g}" y="{y:g}" font-size="{size}" fill="{color}" '
            f'text-anchor="{anchor}" font-weight="{bold}">{escape(label)}</text>'
        )

    def line(x1, y1, x2, y2, color="#dce4ea", width=1, dash="none"):
        add(
            f'<path d="M{x1:g},{y1:g} L{x2:g},{y2:g}" stroke="{color}" '
            f'stroke-width="{width}" stroke-dasharray="{dash}"/>'
        )

    def marker(x, y, name):
        _, color, shape = SERIES[name]
        if shape == "circle":
            mark = '<circle r="3.9"/>'
        elif shape == "square":
            mark = '<rect x="-3.6" y="-3.6" width="7.2" height="7.2"/>'
        else:
            mark = '<path d="M0,-5 L5,0 0,5 -5,0Z"/>'
        add(f'<g transform="translate({x:.2f} {y:.2f})" fill="{color}">{mark}</g>')

    for pos, name in [(64, "NOAA"), (208, "BLS"), (330, "BLS_ex2020")]:
        line(pos, 27, pos + 28, 27, SERIES[name][1], 2.8)
        marker(pos + 14, 27, name)
        text(pos + 39, 33, SERIES[name][0], 17, INK)
    line(644, 27, 676, 27, INK, 2.6, "6 4")
    text(686, 33, "Expected pivot length (right panel)", 17, INK)
    line(22, 52, 1098, 52)

    titles = [
        ("Fixed-panel inclusion", "Uniform audits without replacement"),
        ("Empirical-law coverage", "Independent draws with replacement"),
        ("Length / target mean", "Priority bounds for fixed panels"),
    ]
    for j, (title, subtitle) in enumerate(titles):
        left, width, top, base = 62 + 366 * j, 295, 139, 359
        right = left + width
        span = 2.4 if j == 2 else 1

        def x(k):
            return left + (k - 12) * width / 108

        def y(v):
            return base - v * (base - top) / span

        text(left - 40, 84, title, 20, INK, bold=700)
        text(left - 40, 108, subtitle)
        if j == 0:
            add(
                f'<rect x="{x(26):.2f}" y="{top}" width="{x(80) - x(26):.2f}" '
                f'height="{base - top}" fill="#fdf0e8"/>'
            )
        for q in range(5):
            a = span * q / 4
            line(left, y(a), right, y(a), "#bbc8d3" if q == 0 else "#dce4ea")
            label = f"{a:.1f}" if j == 2 else f"{a:.0%}"
            text(left - 9, y(a) + 5, label, anchor="end")
        for k in (12, 36, 60, 84, 108, 120):
            line(x(k), base + 5, x(k), base + 10, "#879dad")
            text(x(k), base + 29, str(k), 14, anchor="middle")
        if j == 0:
            text(x(53), 261, "BLS inclusion", 15, "#9d3216", "middle", 700)
            text(x(53), 282, "0% at k = 26–80", 15, "#9d3216", "middle")
        if j == 1:
            line(left, y(0.95), right, y(0.95), "#80909f", 1.6, "4 4")
            text(right, 130, "95% Gaussian reference", 13, GRAY, "end")

        def plot(points, color, name=None):
            marked = points
            if j == 0 and name == "BLS":
                # Keep the line on the baseline throughout the proven zero region.
                points = sorted(points + [(x(26), y(0)), (x(80), y(0))])
            coords = " ".join(f"{a:.2f},{b:.2f}" for a, b in points)
            dash = ' stroke-dasharray="6 4"' if name is None else ""
            add(
                f'<polyline points="{coords}" fill="none" stroke="{color}" '
                f'stroke-linejoin="round" stroke-width="2.8"{dash}/>'
            )
            if name:
                for a, b in marked:
                    marker(a, b, name)

        if j == 2:
            plot(
                [(x(k), y(float(fixed["NOAA", k]["pivot_ratio"]))) for k in range(12, 121, 12)], INK
            )
        for name, (_, color, _) in SERIES.items():
            points = []
            rows = models if j == 1 else fixed
            for (panel, k), row in sorted(rows.items()):
                if panel != name:
                    continue
                value = (
                    float(row["priority_length"]) / float(row["theta"])
                    if j == 2
                    else float(row["coverage"])
                )
                assert 12 <= k <= 120 and 0 <= value <= span
                points.append((x(k), y(value)))
            plot(points, color, name)

    text(560, 428, "Number of audited fields, k", 17, INK, "middle", 700)
    add("</g></svg>")
    (out / "audit.svg").write_bytes(("\n".join(svg) + "\n").encode("utf-8"))


if __name__ == "__main__":
    run(Path(__file__).resolve().parents[1] / "results")
