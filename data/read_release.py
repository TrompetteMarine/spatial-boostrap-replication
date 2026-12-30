"""Re-extract the working paper's two short decomposition panels using Poppler."""

import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path

SOURCE = "https://www.bostonfed.org/-/media/Documents/Workingpapers/PDF/2017/wp1715.pdf"
SHA256 = "e03b8903c1e993c3553b19dcdf61465ed98daa8e6cdeac041b0a7e524d0bb1fd"


def panels(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError(
            "Different source edition. Inspect the PDF and table labels before continuing."
        )
    for table in [2, 3]:
        page = str(table + 37)
        data = subprocess.check_output(
            ["pdftotext", "-layout", "-f", page, "-l", page, str(path), "-"], encoding="utf-8"
        )
        data = data.replace("\u2212", "-")
        assert f"Table {table}:" in data and "92 observations" in data
        rows = re.search(r"Observations([^\n]+)", data)[1].replace(",", "").split()[-3:]
        lines = data.split("Panel B. Decomposition")[1]
        cols = []
        for name in ["Direct", "Indirect", "Total"]:
            pts, errs = lines.split(name + " Effect", 1)[1].splitlines()[:2]
            cols.extend([re.findall(r"-\d+\.\d\d", pts), re.findall(r"\((\d+\.\d\d)\)", errs)])
        assert all(len(col) == 3 for col in cols) and len(rows) == 3
        for k, vals in enumerate(zip(*cols)):
            yield [
                table,
                k + (2 if table == 2 else 1),
                page,
                rows[k],
                "1992" if table == 2 else ["1997", "2002", "Varying"][k],
                ["Equal", "Month", "Day"][k] if table == 2 else "Month",
                *vals,
            ]


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("python read_release.py wp1715.pdf extracted.csv")
    data = list(panels(Path(sys.argv[1])))
    with open(sys.argv[2], "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            "table column page observations network cap_weights direct sD indirect sI total sT".split()
        )
        w.writerows(data)
