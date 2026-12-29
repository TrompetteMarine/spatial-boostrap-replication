"""Reproduce the study or check the archived results without rewriting them."""

import argparse
import hashlib
import os
import sys
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"


def validate(manifest):
    """Check all published bytes before processing archived files."""
    files = set()
    for line in (ROOT / manifest).read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name in files or hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{manifest} mismatch for {name}")
        files.add(name)
    if manifest == "SHA256RESULTS":
        actual = {
            p.relative_to(ROOT).as_posix()
            for p in OUT.iterdir()
            if p.suffix in {".csv", ".gz", ".svg"}
        }
        if files != actual:
            raise ValueError(f"Unmatched outputs: {sorted(files ^ actual)}")
    print(f"PASS {manifest} ({len(files)} files)", flush=True)


def regenerate():
    import applications
    import audit_figure
    import audits
    import boulder_figure
    import coverage_figure
    import economics_figure
    import inflation
    import moments
    import panels
    import rate_figure
    import rates
    import simulate
    import treasury
    import wage_comparison
    import wages

    OUT.mkdir(exist_ok=True)
    treasury.run(OUT)
    wages.run(OUT)
    wage_comparison.run(OUT)
    inflation.run(OUT)
    economics_figure.run(OUT)
    applications.run(OUT)
    boulder_figure.run(OUT)
    states = panels.run(OUT)
    simulate.run(states, OUT)
    audits.run(OUT)
    moments.run(OUT)
    coverage_figure.run(OUT)
    rates.run(OUT)
    rate_figure.run(OUT)
    audit_figure.run(OUT)


def verify(audit):
    import application_checks
    import audit_checks
    import checks
    import economics_checks
    import moment_checks
    import rate_checks
    import raw_panels
    import treasury_checks
    import wage_shape

    import boulder_figure
    import coverage_figure
    import layout
    import rate_figure

    treasury_checks.run(OUT)
    economics_checks.run(OUT)
    wage_shape.run()
    application_checks.run(OUT)
    boulder_figure.check(OUT)
    checks.run(OUT)
    raw_panels.run()
    layout.run(OUT)
    audit_checks.run(OUT)
    moment_checks.run(OUT)
    coverage_figure.check(OUT)
    rate_checks.run(OUT)
    rate_figure.check(OUT)
    if audit:
        import audit_replay
        import moment_replay
        import replay

        replay.run(OUT)
        audit_replay.run(OUT)
        moment_replay.run(OUT)


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify the archived checksums and results without regeneration",
    )
    parser.add_argument(
        "--audit",
        action="store_true",
        help="Independently replay the baseline, target and moment experiments",
    )
    args = parser.parse_args()
    for key in ["OPENBLAS", "MKL", "OMP", "BLIS"]:
        os.environ[key + "_NUM_THREADS"] = "1"
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    start = monotonic()
    validate("SHA256DATA")
    if args.check:
        validate("SHA256RESULTS")
    else:
        regenerate()
    verify(args.audit)
    print(f"PASS in {monotonic() - start:.1f} seconds")


if __name__ == "__main__":
    main()
