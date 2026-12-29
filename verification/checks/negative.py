"""Small adversarial fixtures, isolated from the article's source directories."""

import os
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
cases = [
    (
        "exact",
        "theorem one : 1 = 1 := rfl",
        "theorem expect_one : 1 = 1 := one",
        0,
        "VERIFIED localConstants=2 pairs=1",
    ),
    (
        "other type",
        "theorem one : 1 = 1 := rfl",
        "theorem expect_one : 2 = 2 := rfl",
        1,
        "type mismatch",
    ),
    (
        "local axiom",
        "axiom assumed : False\ntheorem one : 1 = 1 := rfl",
        "theorem expect_one : 1 = 1 := one",
        1,
        "local axiom forbidden",
    ),
    (
        "missing proof",
        "theorem one : 1 = 1 := by sorry",
        "theorem expect_one : 1 = 1 := one",
        1,
        "forbidden axiom in closure sorryAx",
    ),
    (
        "unsafe",
        "unsafe def empty : Nat := 0\ntheorem one : 1 = 1 := rfl",
        "theorem expect_one : 1 = 1 := one",
        1,
        "skipped declaration forbidden",
    ),
]
if not __debug__:
    raise RuntimeError("Assertions required")
for label, actual, spec, status, token in cases:
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        (p / "lean-toolchain").write_bytes((root / "lean-toolchain").read_bytes())
        env = dict(os.environ, LEAN_PATH=d)
        for n, s in [("Mini", actual), ("MiniTypes", "import Mini\n" + spec)]:
            (p / (n + ".lean")).write_text(s + "\n")
            b = subprocess.run(
                ["lean", "-o", n + ".olean", n + ".lean"],
                cwd=p,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            assert b.returncode == 0, b.stdout
        c = subprocess.run(
            ["lean", "--run", str(root / "checks/ReplayCheck.lean"), "Mini"],
            cwd=p,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        assert (c.returncode != 0) == bool(status) and token in c.stdout, (label, c.stdout)
        print("PASS", label, "accepted" if status == 0 else "rejected", token, flush=True)
