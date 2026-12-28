"""Log-log Monte Carlo risk curves from the two fixed replication grids."""

import csv
from math import log2, log10
from xml.etree import ElementTree

PANELS = (("NOAA", "NOAA"), ("BLS", "BLS"), ("BLS_ex2020", "BLS excluding 2020"))
LAWS = (("rows", "#16588f", "Ordinary rows"), ("rare", "#bf4616", "Rare shocks"))
INK, GRAY = "#162c40", "#495e70"


def figure(out):
    data = {}
    for j, suffix in enumerate(("", "_extended")):
        with (out / f"rates{suffix}.csv").open(encoding="utf-8", newline="") as file:
            for row in csv.DictReader(file):
                if (row["p"], row["s"]) != ("1", "1600"):
                    continue
                m = int(row["m"])
                key = row["panel"], row["law"], m
                assert m in [2 ** (5 + 2 * i + 10 * j) for i in range(5)]
                assert key not in data and 0.0002 < float(row["risk"]) < 2
                data[key] = float(row["risk"])
    assert len(data) == 60

    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="486" '
        'viewBox="0 0 1160 486" role="img" aria-labelledby="title desc">',
        '<title id="title">Relative mean absolute error at 1,600 km</title>',
        '<desc id="desc">Scalar estimates from independent archive and target samples. '
        "On logarithmic scales the ordinary row risk declines faster than the rare shock "
        "risk. Filled points show the initial experiment and open points the follow-up.</desc>",
        '<rect width="1160" height="486" fill="white"/>',
        '<g font-family="DejaVu Sans, Arial, sans-serif">',
    ]
    add = svg.append

    def text(x, y, label, size=15, color=GRAY, anchor="middle", weight=400):
        add(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
            f'font-weight="{weight}" fill="{color}">{label}</text>'
        )

    def dot(x, y, color, hollow):
        fill = "white" if hollow else color
        # At m=32 the two BLS means almost coincide. Preserve both colours.
        r = 2.4 if color == LAWS[1][1] and not hollow else 3.9
        add(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" '
            f'stroke="{color}" stroke-width="2"/>'
        )

    def line(points, color, dashed):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        dash = ' stroke-dasharray="6 4"' if dashed else ""
        add(
            f'<polyline points="{coords}" fill="none" stroke="{color}" '
            f'stroke-width="2.6" stroke-linejoin="round"{dash}/>'
        )

    text(24, 35, "Relative mean absolute error", 21, INK, "start", 700)
    for i, (_, color, label) in enumerate(LAWS):
        x = 420 + 190 * i
        line([(x, 29), (x + 38, 29)], color, i == 1)
        text(x + 46, 35, label, 16, INK, "start")
    for j, label in enumerate(("Initial grid", "Follow-up")):
        x = 853 + 143 * j
        dot(x, 29, INK, j)
        text(x + 14, 35, label, 16, INK, "start")
    add('<path d="M24,56 H1136" stroke="#cbd6df"/>')

    def y(risk):
        return 132 - 70 * log10(risk)

    for index, (panel, label) in enumerate(PANELS):
        left = 84 + 361 * index

        def x(m):
            return left + 16 * (log2(m) - 5)

        text(left + 144, 91, label, 20, INK, weight=700)
        for risk in (1, 0.1, 0.01, 0.001):
            add(f'<path d="M{left - 8},{y(risk)} h304" stroke="#d4dee6"/>')
            if index == 0:
                text(left - 16, y(risk) + 5, f"{risk:g}", anchor="end")
        add(f'<path d="M{left - 8},391 h304" stroke="#879dad"/>')
        for power in (5, 11, 17, 23):
            m = 2**power
            add(f'<path d="M{x(m)},391 v6" stroke="#879dad"/>')
            text(x(m), 417, f"{m:,}", 14)
        for law, color, _ in LAWS:
            for j in (0, 1):
                grid = [2 ** (5 + 2 * i + 10 * j) for i in range(5)]
                points = [(x(m), y(data[panel, law, m])) for m in grid]
                line(points, color, law == "rare")
                for a, b in points:
                    dot(a, b, color, j)

    text(580, 459, "Fields per sample, m   ·   Both axes logarithmic   ·   Width 1,600 km", 17, INK)
    add("</g></svg>")
    return ("\n".join(svg) + "\n").encode("utf-8")


def run(out):
    (out / "rates.svg").write_bytes(figure(out))


def check(out):
    content = (out / "rates.svg").read_bytes()
    assert content == figure(out)
    root = ElementTree.fromstring(content)
    traces = root.findall(".//{*}polyline")
    assert sum(len(t.attrib["points"].split()) == 5 for t in traces) == 12
    dots = root.findall(".//{*}circle")
    assert len(dots) == 62 and sum(d.attrib["fill"] == "white" for d in dots) == 31
