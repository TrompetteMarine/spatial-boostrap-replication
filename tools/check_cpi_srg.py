"""Cross-check 36 monthly SRG standard errors against a separate BLS publication.

Usage: python tools/check_cpi_srg.py SOURCE_DIRECTORY data/cpi.csv
Optional dependency: PyMuPDF==1.26.6. Source PDF: Shoemaker (2011), Fig. 1,
https://www.bls.gov/osmr/research-papers/2011/pdf/st110080.pdf .
The two panels show January 2002 through December 2009, with C for current
official SRG and A for the alternative. The two releases share underlying
survey data. This checks transcription and calibration, not sampling accuracy.
"""

import argparse
import csv
import hashlib
from pathlib import Path
from statistics import linear_regression, mean, median

import pymupdf

DIGEST = "3045414df00ea2b32b1ce4c1dc75cd1edc4bb4ad67626aed804c5ad7485dbee0"


def figure_one(page):
    """Digitize the two panels using only the 2011 figure."""
    ticks = sorted(
        path["rect"].y0
        for path in page.get_drawings()
        if 159 < path["rect"].x0 < 160 and 3.9 < path["rect"].width < 4.1
    )
    markers = [
        (char["origin"][0], mean(char["bbox"][1::2]))
        for block in page.get_text("rawdict")["blocks"]
        for line in block["lines"]
        for span in line["spans"]
        if round(span["size"]) == 7 and span["color"] == 0
        for char in span["chars"]
        if char["c"] == "C" and 180 < char["origin"][1] < 606
    ]
    if len(ticks) != 13 or len(markers) != 96:
        raise ValueError("Unexpected tick or marker count in 2011 Figure 1")
    raw, slopes = [], []
    for upper, step in [(True, 0.01), (False, 0.02)]:
        ys = sorted([y for y in ticks if (y < 400) == upper], reverse=True)
        xy = sorted((x, y) for x, y in markers if (y < 400) == upper)
        if len(ys) != (7 if upper else 6) or len(xy) != 48:
            raise ValueError("Unexpected panel size in Figure 1")
        slope, intercept = linear_regression(ys, [0.08 + i * step for i in range(len(ys))])
        for i, (x, y) in enumerate(xy):
            if abs(x - (172 + 5.9 * i)) > 0.15:
                raise ValueError("Unexpected placement of a monthly C marker")
            raw.append(intercept + slope * y)
            slopes.append(slope)
    # A glyph bounding-box centre can be displaced from the plotted data point.
    # Calibrate one common vertical shift on the 96-month mean printed in Fig. 1.
    # This does not use a value from the 2009 study or the archived annual tables.
    shift = (0.1149 - mean(raw)) / mean(slopes)
    adjusted = [se + slope * shift for se, slope in zip(raw, slopes, strict=True)]
    return raw[36:72], adjusted[36:72]


def check(directory, csv_file):
    data = (directory / "st110080.pdf").read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected 2011 source PDF")
    with pymupdf.open(stream=data, filetype="pdf") as document:
        raw, adjusted = figure_one(document[2])
    with csv_file.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    months = [f"{2005 + i // 12}-{1 + i % 12:02d}" for i in range(36)]
    if [row["month"] for row in rows] != months:
        raise ValueError("Expected January 2005 through December 2007")
    regular = [float(row["regular_se"]) for row in rows]
    for label, series, limit in [
        ("raw", raw, 0.00051),
        ("adjusted", adjusted, 0.00013),
    ]:
        difference = max(abs(a - b) for a, b in zip(series, regular, strict=True))
        print(f"Maximum {label} discrepancy across 36 months = {difference:.8f} pp")
        if not difference < limit:
            raise ValueError("SRG cross-check failed")
    for start, target in [(0, 0.10), (12, 0.16), (24, 0.11)]:
        value = median(adjusted[start : start + 12])
        if round(value, 2) != target:
            raise ValueError("Mismatch with archived Table 1V")
        print(f"Median for {months[start][:4]} = {value:.6f} pp, published {target:.2f} pp")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("csv_file", type=Path)
    args = parser.parse_args()
    check(args.directory, args.csv_file)
