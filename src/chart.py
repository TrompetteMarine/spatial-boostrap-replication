"""Draw the README chart from the wage comparison counts, using only Python."""

import argparse
import csv
from pathlib import Path
from xml.sax.saxutils import escape

PROBABILITIES = ("1/3", "1/100")
PRECISIONS = (3, 4, 5, 6, 8)
BLUE, TEAL = "#2851a3", "#007769"
INK, MUTED, GRID = "#162e44", "#4b6072", "#dce4ec"


def render(out: Path) -> None:
    """Read wage_summary.csv and write wage_precision.svg in the same directory."""
    counts = {}
    with (out / "wage_summary.csv").open(newline="", encoding="utf-8") as source:
        for row in csv.DictReader(source):
            if row["decimals"] == "exact":
                continue
            key = row["p"], int(row["decimals"])
            total, matched, certified = (int(row[k]) for k in ("total", "matched", "certified"))
            if not 0 <= certified <= matched <= total or total <= 0 or key in counts:
                raise ValueError(f"Invalid or duplicate row for {key}")
            counts[key] = total, matched, certified
    if set(counts) != {(p, d) for p in PROBABILITIES for d in PRECISIONS}:
        raise ValueError("Unexpected wage design or precision")
    (total,) = {entry[0] for entry in counts.values()}

    title = "How rounding affects wage quantile recovery"
    desc = (
        f"Each pair of bars shows the percentage of {total:,} wage quantile ranks matching "
        "the CFM benchmark and the percentage certified by the rounding bound."
    )
    svg = [
        (
            '<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="520" '
            'viewBox="0 0 1000 520" role="img" aria-labelledby="title description">'
        ),
        f'<title id="title">{title}</title>',
        f'<desc id="description">{desc}</desc>',
        '<rect width="1000" height="520" fill="#ffffff"/>',
        '<g font-family="Arial, Liberation Sans, sans-serif">',
    ]

    def text(x, y, label, size, color=INK, weight=400, anchor="start"):
        svg.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
            f'font-weight="{weight}" fill="{color}">{escape(str(label))}</text>'
        )

    def line(x1, y1, x2, y2):
        svg.append(f'<path d="M{x1} {y1}L{x2} {y2}" stroke="{GRID}" fill="none"/>')

    def bar(x, y, width, color):
        if width:
            svg.append(f'<rect x="{x}" y="{y}" width="{width:.3f}" height="12" fill="{color}"/>')

    text(32, 40, title, 28, weight=700)
    bar(33, 61, 26, BLUE)
    text(69, 74, "Matched the CFM benchmark", 19, BLUE, 700)
    bar(404, 61, 26, TEAL)
    text(440, 74, "Certified by the rounding bound", 19, TEAL, 700)
    line(32, 97, 968, 97)
    line(500, 119, 500, 451)
    for i, p in enumerate(PROBABILITIES):
        left = 32 + 492 * i
        x = left + 104
        width = 244
        text(left, 134, f"Probability of both groups  p = {p}", 21, weight=700)
        text(left, 171, "Decimals", 16, MUTED, 700)
        for tick in (0, 25, 50, 75, 100):
            tx = x + width * tick // 100
            text(tx, 171, f"{tick}%", 16, MUTED, anchor="middle")
            line(tx, 182, tx, 451)
        for j, d in enumerate(PRECISIONS):
            _, matched, certified = counts[p, d]
            y = 206 + 55 * j
            text(left + 34, y + 7, d, 21, weight=700, anchor="middle")
            svg.append(
                f"<g><title>{d} decimals at p = {p}. "
                f"{matched:,} matched and {certified:,} certified.</title>"
            )
            for n, offset, color in [(matched, -16, BLUE), (certified, 4, TEAL)]:
                bar(x, y + offset, width * n / total, color)
                text(left + 442, y + offset + 12, f"{n / total:.2%}", 17, color, 700, "end")
            svg.append("</g>")
    line(32, 469, 968, 469)
    text(
        32,
        500,
        f"Each comparison uses {total:,} wage quantile ranks. Every certified rank also matched the benchmark.",
        17,
        MUTED,
    )
    svg.extend(["</g>", "</svg>"])
    (out / "wage_precision.svg").write_bytes(("\n".join(svg) + "\n").encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="directory containing wage_summary.csv")
    render(parser.parse_args().out)
