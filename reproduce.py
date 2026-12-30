"""Reproduce the two data examples, the sector experiment and the rounding figure."""

import argparse
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

from src import chart, sectors, treasury, wages
from tests import sector_checks, treasury_checks, wage_checks

ROOT = Path(__file__).resolve().parent


def check_digest(directory, label):
    saved = ROOT / ("SHA256" + label.upper())
    expected = {}
    for line in saved.read_text().splitlines():
        digest, filename = line.split("  ")
        expected[Path(filename).relative_to(label)] = digest
    actual = {
        file.relative_to(directory): hashlib.sha256(file.read_bytes()).hexdigest()
        for file in directory.rglob("*")
        if file.is_file()
    }
    errors = sorted(k for k in actual.keys() | expected if actual.get(k) != expected.get(k))
    if not expected or errors:
        raise RuntimeError(f"Digest mismatch in {label}: {errors}")
    print(f"PASS all {len(expected)} {label} files agree byte for byte with {saved.name}")


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the saved files in place")
    parser.add_argument("--audit", action="store_true", help="also run independent calculations")
    parser.add_argument("--wage-source", type=Path, help="rebuild wage inputs from the CFM ZIP")
    args = parser.parse_args()
    check_digest(ROOT / "data", "data")
    check_digest(ROOT / "results", "results")
    with TemporaryDirectory(prefix="field-total-") as tmp:
        inputs = ROOT / "data" / "wages"
        if args.wage_source:
            from tools import wage_release

            rebuilt = Path(tmp) / "wages"
            wage_release.build(args.wage_source, rebuilt)
            for name in ("grid.csv", "release.csv", "reference.csv"):
                if (rebuilt / name).read_bytes() != (inputs / name).read_bytes():
                    raise RuntimeError(f"CFM input does not match {name}")
            inputs = rebuilt
            print("PASS all three wage inputs regenerated from the original CFM ZIP")
        if args.check:
            out = ROOT / "results"
        else:
            out = Path(tmp) / "results"
            out.mkdir()
            treasury.run(out)
            wages.evaluate(inputs, out)
            sectors.run(out)
            chart.render(out)
            check_digest(out, "results")
        if args.audit:
            treasury_checks.run(out)
            wage_checks.run(out)
            sector_checks.check(out)


if __name__ == "__main__":
    main()
