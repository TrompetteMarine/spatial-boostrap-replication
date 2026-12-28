"""Draw population coverage and analytic relative length from moments.csv."""

import csv
from html import escape
from math import floor, isclose, isinf, log, log1p, log10
from xml.etree import ElementTree

PANELS = (
    ("NOAA", "NOAA temperature"),
    ("BLS", "BLS unemployment"),
    ("BLS_ex2020", "BLS excluding 2020"),
)
INK, GRAY, LINE = "#142C44", "#42596D", "#D5DFE5"
MOMENT, PIVOT = "#006D70", "#AE4614"
WIDTH = 308


def records(out):
    """Select the two interval constructions in the paper, without substitution."""
    series = {}
    with (out / "moments.csv").open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["panel"] in dict(PANELS) and row["method"] in {"oracle2", "gaussian"}:
                key = row["panel"], row["method"], int(row["k"])
                assert key not in series
                series[key] = row
    return series


def figure(out):
    rows = records(out)
    nodes = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="800" '
        'viewBox="0 0 1200 800" role="img" aria-labelledby="title desc">',
        '<title id="title">Coverage and length as the audit grows</title>',
        '<desc id="desc">Independent draws with replacement from signed monthly records. '
        "The Gaussian pivot covers only once in 50,000 trials for BLS unemployment at "
        "48 draws. The moment interval for this population requires at least 284 draws "
        "for finite expected length. At 300 draws its expected length is about 130 times "
        "the population variance.</desc>",
        '<rect width="1200" height="800" fill="white"/>',
        '<g font-family="DejaVu Sans, Arial, sans-serif">',
    ]
    add = nodes.append

    def text(x, y, label, size=15, color=GRAY, anchor="start", bold=400):
        add(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" '
            f'text-anchor="{anchor}" font-weight="{bold}">{escape(str(label))}</text>'
        )

    def line(points, color=LINE, weight=1, dash="none"):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        add(
            f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="{weight}" '
            f'stroke-dasharray="{dash}" stroke-linejoin="round"/>'
        )

    def mark(x, y, method, infinite=False):
        if method == "gaussian":
            add(
                f'<rect x="{x - 4:.2f}" y="{y - 4:.2f}" width="8" height="8" '
                f'fill="{PIVOT}" stroke="white" stroke-width="1"/>'
            )
        else:
            fill, border = ("white", MOMENT) if infinite else (MOMENT, "white")
            add(
                f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.3" fill="{fill}" '
                f'stroke="{border}" stroke-width="{2 if infinite else 1}"/>'
            )

    text(32, 38, "Coverage and length as the audit grows", 26, INK, bold=700)
    text(32, 68, "Independent draws with replacement from signed monthly records", 17)
    text(1168, 68, "50,000 trials per budget", 17, anchor="end")
    line([(34, 99), (76, 99)], MOMENT, 2.5)
    mark(55, 99, "oracle2")
    text(85, 104, "Moment interval, known kurtosis", 16, INK)
    line([(405, 99), (447, 99)], PIVOT, 2.5, "6 4")
    mark(426, 99, "gaussian")
    text(456, 104, "Gaussian pivot", 16, INK)
    line([(636, 99), (678, 99)], GRAY, 1.8, "2 4")
    text(689, 104, "95% target", 16, INK)
    mark(890, 99, "oracle2", True)
    text(906, 104, "Unbounded moment interval", 16, INK)
    line([(32, 123), (1168, 123)])

    for y, title in ((286, "Coverage (%)"), (575, "Expected length / θ")):
        add(f'<g transform="translate(30 {y}) rotate(-90)">')
        text(0, 0, title, 17, INK, "middle", 700)
        add("</g>")

    def coverage(probability):
        return 386 - 190 * probability

    def length(ratio):
        return 666 - 65 * (1 + log10(ratio))

    for idx, (panel, title) in enumerate(PANELS):
        left = 96 + 381 * idx
        right = left + WIDTH
        budgets = sorted(k for p, m, k in rows if p == panel and m == "oracle2")
        sample = rows[panel, "oracle2", 48]
        n, threshold = int(sample["N"]), int(sample["k_min"])

        def xpos(k):
            return left + WIDTH * log10(k / 12) / 2

        text(left + WIDTH / 2, 150, title, 19, INK, "middle", 700)
        for y, height in ((186, 200), (450, 216)):
            add(
                f'<rect x="{xpos(n):.2f}" y="{y}" width="{right - xpos(n):.2f}" '
                f'height="{height}" fill="#EFF3F6"/>'
            )
        for pct in (0, 25, 50, 75, 100):
            y = coverage(pct / 100)
            line([(left, y), (right, y)])
            text(left - 12, y + 5, pct, 14, anchor="end")
        line([(left, coverage(0.95)), (right, coverage(0.95))], GRAY, 1.6, "2 4")
        for value in (0.1, 1, 10, 100):
            y = length(value)
            line([(left, y), (right, y)])
            text(left - 12, y + 5, value, 14, anchor="end")
        text(left - 12, 432, "∞", 20, MOMENT, "end", 700)
        line([(left, 426), (right, 426)], LINE, 1, "3 4")
        for k in (12, 48, n, 300, 1200):
            for y in (386, 666):
                line([(xpos(k), y), (xpos(k), y + 5)], GRAY)
            text(xpos(k), 691, f"{k:,}", 14, anchor="middle")
        for method, color, stroke in (("oracle2", MOMENT, "none"), ("gaussian", PIVOT, "6 4")):
            points = [[], []]
            for k in budgets:
                row = rows[panel, method, k]
                if row["finite"] == "0":
                    mark(xpos(k), 426, method, True)
                    continue
                points[0].append((xpos(k), coverage(float(row["coverage"]))))
                points[1].append((xpos(k), length(float(row["expected_length"]))))
            for pts in points:
                line(pts, color, 2.5, stroke)
                for x, y in pts:
                    mark(x, y, method)
        text(
            left + WIDTH / 2,
            175,
            f"First finite moment interval at k = {threshold}",
            14,
            MOMENT,
            "middle",
        )
        y = coverage(float(rows[panel, "gaussian", 48]["coverage"]))
        if panel == "BLS":
            line([(xpos(48), y - 7), (xpos(48), y - 52)], PIVOT)
            text(left + 65, y - 62, "1 hit in 50,000", 14, PIVOT, "middle", 700)
            ratio = float(rows[panel, "oracle2", 300]["expected_length"])
            text(
                xpos(300) - 13, length(ratio) + 1, f"{ratio:.2f} at k = 300", 14, MOMENT, "end", 700
            )
        else:
            p = float(rows[panel, "gaussian", 48]["coverage"])
            line([(xpos(48), y + 7), (xpos(48), y + 51)], PIVOT)
            text(xpos(48), y + 69, f"{100 * p:.2f}% at k = 48", 15, PIVOT, "middle", 700)

    text(630, 722, "Number of audited fields, k", 17, INK, "middle", 700)
    line([(32, 738), (1168, 738)])
    text(
        32,
        761,
        "Audit size and relative length use log scales. Shading marks draws beyond the original panel size.",
    )
    text(
        32,
        785,
        "Length is divided by the population variance θ. Open circles denote infinite length. Their trivial coverage is omitted.",
    )
    return "\n".join([*nodes, "</g>", "</svg>", ""])


def run(out):
    (out / "coverage.svg").write_text(figure(out), encoding="utf-8")


def check(out):
    rows = records(out)
    assert len(rows) == 54
    for (panel, method, k), row in rows.items():
        assert int(row["runs"]) == 50000 and int(row["j"]) == k
        if method == "oracle2":
            threshold = 1 + floor(log(0.05) / log1p(-1 / float(row["B"])))
            assert threshold == int(row["k_min"])
            assert (k >= threshold) == (row["finite"] == "1")
        if row["finite"] == "1":
            assert isclose(float(row["coverage"]), int(row["hits"]) / 50000)
            width = 1 / float(row["a"]) - 1 / float(row["b"])
            assert isclose(float(row["expected_length"]), width)
        else:
            assert (
                method == "oracle2" and not row["coverage"] and isinf(float(row["expected_length"]))
            )
    assert rows["BLS", "gaussian", 48]["hits"] == "1"
    rendered = (out / "coverage.svg").read_text(encoding="utf-8")
    ElementTree.fromstring(rendered)
    assert rendered == figure(out)
