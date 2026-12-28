"""Recreate the frozen LFS extract from Statistics Canada table 14-10-0287-01.

Usage: python extract_lfs.py 14100287-eng.zip lfs_july.csv
The second argument must be a new path. No network access is required.
"""

import argparse
import csv
import hashlib
import zipfile
from pathlib import Path

SOURCE_SHA256 = "64764d24b7f0bd6e00cb22b652794ca591051cb4afbde5ae21755f453787cd7c"
DATES = [f"{year}-07" for year in range(2016, 2026)]
OUTCOMES = ("Employment", "Unemployment", "Labour force")
MEASURES = {
    "Standard error of estimate": "level",
    "Standard error of month-to-month change": "month_change",
    "Standard error of year-over-year change": "year_change",
}
AREAS = {
    "Canada": "CA",
    "Newfoundland and Labrador": "NL",
    "Prince Edward Island": "PE",
    "Nova Scotia": "NS",
    "New Brunswick": "NB",
    "Quebec": "QC",
    "Ontario": "ON",
    "Manitoba": "MB",
    "Saskatchewan": "SK",
    "Alberta": "AB",
    "British Columbia": "BC",
}


def extract(source, destination):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != SOURCE_SHA256:
        raise ValueError(f"Different source vintage, SHA-256 {digest}. Use the frozen subset.")
    cells = {}
    vectors = {}
    with zipfile.ZipFile(source) as cube, cube.open("14100287.csv") as data:
        header = next(csv.reader([next(data).decode("utf-8-sig")]))
        dates = {f'"{date}"'.encode() for date in DATES}
        for line in data:
            # Skip unneeded dates before decoding the gigabyte-size source.
            if line[:9] not in dates:
                continue
            row = dict(zip(header, next(csv.reader([line.decode("utf-8")])), strict=True))
            outcome = row["Labour force characteristics"]
            stat = row["Statistics"]
            if (
                outcome not in OUTCOMES
                or stat not in MEASURES
                or row["Data type"] != "Seasonally adjusted"
                or row["Gender"] != "Total - Gender"
                or row["Age group"] != "15 years and over"
            ):
                continue
            if (
                row["UOM"] != "Persons in thousands"
                or row["DECIMALS"] != "1"
                or row["STATUS"]
                or row["SYMBOL"]
                or row["TERMINATED"]
            ):
                raise ValueError(f"Unexpected units, precision or flag for {row['VECTOR']}")
            key = outcome, MEASURES[stat], AREAS[row["GEO"]]
            cell = row["REF_DATE"], *key
            if cell in cells or vectors.setdefault(key, row["VECTOR"]) != row["VECTOR"]:
                raise ValueError(f"Duplicate or changed identifier for {cell}")
            cells[cell] = row["VALUE"]
    if len(cells) != 990 or len(set(vectors.values())) != 99:
        raise ValueError("Missing or repeated source observations")
    with destination.open("x", encoding="utf-8", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["date", "outcome", "measure", *AREAS.values()])
        for date in DATES:
            for outcome in OUTCOMES:
                for measure in MEASURES.values():
                    values = [cells[date, outcome, measure, geo] for geo in AREAS.values()]
                    writer.writerow([date, outcome.lower().replace(" ", "_"), measure, *values])
    print(hashlib.sha256(destination.read_bytes()).hexdigest(), destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    extract(args.source, args.destination)
