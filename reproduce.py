"""Regenerate the paper's results, verify the archived outputs or run independent replays."""

import argparse
import hashlib
import os
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="Use existing results without writing files"
    )
    parser.add_argument(
        "--audit", action="store_true", help="Run independent checks on the baseline, target and moment experiments"
    )
    args = parser.parse_args()
    for key in ["OPENBLAS", "MKL", "OMP", "BLIS"]:
        os.environ[key + "_NUM_THREADS"] = "1"
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
    start = monotonic()
    for line in (ROOT / "SHA256DATA").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Input digest mismatch for {name}")
    print("PASS frozen inputs", flush=True)
    import audit_checks, checks, layout, raw_panels

    import rate_figure

    if not args.check:
        import audit_figure, audits, panels, simulate

        OUT.mkdir(exist_ok=True)
        states = panels.run(OUT)
        simulate.run(states, OUT)
        audits.run(OUT)
        import moments, rates
        moments.run(OUT)
        rates.run(OUT)
        rate_figure.run(OUT)
        audit_figure.run(OUT)
    checks.run(OUT)
    raw_panels.run()
    layout.run(OUT)
    audit_checks.run(OUT)
    import moment_checks, rate_checks
    moment_checks.run(OUT)
    rate_checks.run(OUT)
    rate_figure.check(OUT)
    if args.audit:
        import audit_replay, replay

        replay.run(OUT)
        audit_replay.run(OUT)
        import moment_replay
        moment_replay.run(OUT)
    print(f"PASS in {monotonic()-start:.1f} seconds")


if __name__ == "__main__":
    main()
