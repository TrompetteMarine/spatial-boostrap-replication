"""Recover the geographic CPI bootstrap, its comparators and the national index.

Usage: python tools/extract_cpi.py SOURCE_DIRECTORY cpi.csv
Optional source-extraction dependency: PyMuPDF==1.26.6.
Run offline with five BLS PDFs named as in SOURCES. The output must be new.
"""

import argparse
import csv
import hashlib
import re
from pathlib import Path
from statistics import linear_regression, mean, median

import pymupdf

SOURCES = {
    "st090280.pdf": "3cd8ceb7d33d365e4ca69bfbc3e1857f4996813043d178d82deca3a1f058dece",
    "historical-cpi-u-202312.pdf": "5988814d6ff15bbff303244e7ca6327b87fab06ccc2ab59fc3827e9a34e46752",
    "2005.pdf": "bd11613602ca69f9f1f6a87bf744450341adab7e55ce6496283d5a53f8d321f2",
    "2006.pdf": "9ebc9c5e4c44f8777bbf983629a4c5f7b0ff1353765d0dd6cb88b39cb4629f79",
    "2007.pdf": "62654ea2259d3162a1c44ed7f6502da2383f9bd06bf9ff082ef57ba2c9e23beb",
}


def source(directory, name):
    data = (directory / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCES[name]:
        raise ValueError(f"Unexpected source digest for {name}")
    return pymupdf.open(stream=data, filetype="pdf")


def scale(paths, labels):
    # The PDF coordinate system has y increasing downwards.
    ticks = sorted(
        (
            p["rect"].y0
            for p in paths
            if p["type"] == "s" and 2 < p["rect"].width < 8 and p["rect"].height < 0.001
        ),
        reverse=True,
    )
    if len(ticks) != len(labels):
        raise ValueError("Unexpected vertical scale")
    return linear_regression(ticks, labels)


def regular(page):
    # January 2000 to December 2008, identified by four Bezier curves per circle.
    paths = page.get_drawings()
    slope, intercept = scale(paths, [0.08, 0.10, 0.12, 0.14, 0.16, 0.18])
    circles = sorted(
        (p["rect"].x0, (p["rect"].y0 + p["rect"].y1) / 2)
        for p in paths
        if len(p["items"]) == 4 and all(piece[0] == "c" for piece in p["items"])
    )
    if len(circles) != 108:
        raise ValueError("Expected 108 regular standard errors on page 2")
    return [slope * y + intercept for _, y in circles[60:96]]


def markers(page, ref):
    paths = page.get_drawings()
    slope, intercept = scale(paths, [0.10, 0.15, 0.20])
    ticks = sorted(
        p["rect"].x0
        for p in paths
        if p["type"] == "s" and p["rect"].width < 0.001 and 649 < p["rect"].y0 < 650
    )
    if len(ticks) != 36:
        raise ValueError("Expected 36 monthly ticks on page 8")
    series = {k: {} for k in "BRJ"}
    for block in page.get_text("rawdict")["blocks"]:
        for line in block["lines"]:
            for span in line["spans"]:
                for char in span["chars"]:
                    key = char["c"]
                    y = char["origin"][1]
                    if key not in series or not 430 < y < 650:
                        continue
                    x = (char["bbox"][0] + char["bbox"][2]) / 2
                    # Matching monthly ticks discards the legend.
                    for idx, tick in enumerate(ticks):
                        if abs(x - tick) < 0.25:
                            if idx in series[key]:
                                raise ValueError("Duplicate chart marker")
                            series[key][idx] = y
    if any(len(values) != 36 for values in series.values()):
        raise ValueError("Missing chart marker")
    # Calibrate the common letter baseline on 2005 only. Round the offset to
    # a multiple of the chart's 0.12-point drawing grid.
    offsets = [series["R"][i] - (ref[i] - intercept) / slope for i in range(12)]
    shift = round(mean(offsets) / 0.12) * 0.12
    values = {
        key: [slope * (s[i] - shift) + intercept for i in range(36)] for key, s in series.items()
    }
    error = max(abs(x - y) for x, y in zip(values["R"], ref, strict=True))
    if error > 0.00009:
        raise ValueError(f"Charts disagree by {error:.6f} percentage points")
    print(f"Marker shift {shift:.2f} pt, maximum regular SE discrepancy {error:.8f} pp")
    return values["B"], values["J"]


def levels(page):
    text = page.get_text()
    out = []
    for year in range(2004, 2008):
        line = re.search(rf"^{year}\.+((?:\s+\d+\.\d+){{12}})", text, re.MULTILINE)
        if not line:
            raise ValueError(f"Missing CPI-U row for {year}")
        out.extend(line.group(1).split())
    return out


def extract(directory, output):
    with source(directory, "st090280.pdf") as document:
        reg = regular(document[1])
        boot, jack = markers(document[7], reg)
    with source(directory, "historical-cpi-u-202312.pdf") as document:
        price = levels(document[1])
    for i, year in enumerate((2005, 2006, 2007)):
        with source(directory, f"{year}.pdf") as document:
            table = document[5].get_text()
            row = re.search(r"All items[^a-zA-Z]{40,}", table)
            if "Table 1V" not in table or not row:
                raise ValueError(f"Missing all-items Table 1V for {year}")
            target = float(row.group().split()[-1])
            if round(median(reg[12 * i : 12 * (i + 1)]), 2) != target:
                raise ValueError(f"Annual median comparison failed in {year}")
    with output.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(
            [
                "month",
                "bootstrap_se",
                "regular_se",
                "jackknife_se",
                "cpi_u",
                "cpi_u_lag12",
            ]
        )
        for t in range(36):
            writer.writerow(
                [
                    f"{2005 + t // 12}-{t % 12 + 1:02d}",
                    f"{boot[t]:.6f}",
                    f"{reg[t]:.6f}",
                    f"{jack[t]:.6f}",
                    price[t + 12],
                    price[t],
                ]
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    extract(args.directory, args.output)
