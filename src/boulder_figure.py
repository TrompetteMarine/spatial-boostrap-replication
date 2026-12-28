"""Draw the released seasonal variances and the two compatible annual records."""

from csv import DictReader


def figure(out):
    with (out / "boulder.csv").open() as f:
        rows = list(DictReader(f))
    navy, blue, amber, gray, line = "#142C44", "#006A71", "#AA4A11", "#42596D", "#D8E0E7"
    nodes = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1040 354" role="img" aria-labelledby="title desc">',
        '<title id="title">Thirty variance summaries leave annual dispersion undetermined</title>',
        '<desc id="desc">The same Boulder variance column is compatible with synthetic annual totals that are constant or that vary by plus or minus 0.56 around 9.056. Only variances are matched.</desc>',
        '<rect width="1040" height="354" fill="white"/>',
        '<g font-family="DejaVu Sans, sans-serif">',
    ]

    def label(x, y, t, size=13, c=gray, weight=400, anchor="start"):
        nodes.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{c}" font-weight="{weight}">{t}</text>'
        )

    def path(points, color, width=1, dash="none"):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        nodes.append(
            f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}" stroke-linejoin="round"/>'
        )

    def dot(x, y, c, r=4):
        nodes.append(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="white" stroke-width="1"/>'
        )

    label(26, 32, "A   Published block variances", 18, navy, 700)
    label(566, 32, "B   Two compatible annual records", 18, navy, 700)
    label(26, 54, "Boulder solar reflector, one point per block length")
    label(566, 54, "Synthetic totals in percentage points, four full years")
    path([(542, 20), (542, 311)], line)
    for i, v in enumerate(["0.16", "0.12", "0.08", "0.04"]):
        y = 86 + 55 * i
        path([(76, y), (516, y)], line)
        label(62, y + 4, v, 12, anchor="end")
    pts = [
        (76 + 440 * (int(r["days"]) - 1) / 29, 86 + (0.16 - float(r["printed"])) * 1375)
        for r in rows
    ]
    path(pts, blue, 2)
    for x, y in pts:
        dot(x, y, blue)
    for k in (1, 5, 10, 15, 20, 25, 30):
        label(pts[k - 1][0], 275, k, 12, anchor="middle")
    label(296, 301, "Block length in days", 13, navy, anchor="middle")
    xs = [636, 719, 802, 885]
    for i, v in enumerate(("9.616", "9.056", "8.496")):
        y = 90 + 78 * i
        path([(628, y), (900, y)], line)
        label(616, y + 5, v, 12, anchor="end")
    path(list(zip(xs, [90, 90, 246, 246])), amber, 2.8)
    path([(x, 168) for x in xs], navy, 2.5, "6 4")
    for x, y, t in zip(xs, [90, 90, 246, 246], range(1996, 2000), strict=True):
        dot(x, y, amber, 5)
        nodes.append(f'<rect x="{x - 4}" y="164" width="8" height="8" fill="{navy}"/>')
        label(x, 275, t, 12, anchor="middle")
    label(920, 146, "Dispersion", 12, gray)
    label(920, 173, "0", 15, navy, 700)
    label(920, 251, "0.3136", 15, amber, 700)
    label(761, 301, "Calendar year", 13, navy, anchor="middle")
    label(
        26,
        337,
        "Both records match the 30 variances after rounding. The reported bootstrap means are outside this comparison.",
        13,
        navy,
    )
    return "\n".join(nodes + ["</g>", "</svg>", ""])


def run(out):
    (out / "boulder.svg").write_text(figure(out), encoding="utf-8")


def check(out):
    assert (out / "boulder.svg").read_text(encoding="utf-8") == figure(out)
