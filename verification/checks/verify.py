"""Rebuild the selected proof modules, then check their exports with Lean.Replay."""

import argparse
import concurrent.futures
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
SOURCE = ROOT / "Proofs"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def plan(profile):
    targets = [tuple(row.split("\t")) for row in (CHECKS / "targets.tsv").read_text().splitlines()]
    owners = {m for m, _ in targets}
    expected = {m + end for m in owners for end in ("", "Types")}
    require(len(targets) == len(set(targets)), "Duplicate declaration in targets.tsv")
    require({p.stem for p in SOURCE.glob("*.lean")} == expected, "Source inventory mismatch")
    pins = dict(
        line.split("  ") for line in (CHECKS / "statements.sha256").read_text().splitlines()
    )
    require(set(pins.values()) == {m + "Types.lean" for m in owners}, "Type inventory mismatch")
    for digest, name in pins.items():
        require(
            hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() == digest, name + " changed"
        )

    order, deps, imports = [], {}, set()

    def visit(m):
        if m in order:
            return
        require(m in owners and m not in deps, "Unknown or cyclic dependency " + m)
        deps[m] = []
        for mod in (m, m + "Types"):
            path = SOURCE / (mod + ".lean")
            require(not path.is_symlink(), "Unexpected symlink " + str(path))
            names = re.findall(r"^import\s+(\S+)", path.read_text(), re.M)
            if mod != m:
                require(names == [m], "Unexpected companion imports for " + m)
                continue
            for name in names:
                if name.startswith("Mathlib."):
                    imports.add(name)
                else:
                    visit(name)
                    deps[m].append(name)
        order.append(m)

    core = (CHECKS / "core.txt").read_text().split()
    if profile == "core":
        roots = core
    elif profile == "all":
        roots = sorted(owners)
    else:
        require(profile in owners, "Choose core, all, or a proof module from checks/targets.tsv")
        roots = [profile]
    require(roots, "Empty selection")
    for root in roots:
        visit(root)
    return order, deps, sorted(imports), {(m, n) for m, n in targets if m in order}


def compile_modules(folder, modules, deps, env):
    jobs = {}

    def compile_one(name, needs):
        for dependency in needs:
            jobs[dependency].result()
        subprocess.run(
            ["lean", "-o", name + ".olean", name + ".lean"], check=True, cwd=folder, env=env
        )
        print("Compiled", name, flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv("WORKERS", "3"))) as pool:
        for name in modules:
            jobs[name] = pool.submit(compile_one, name, deps[name])
        for name in modules:
            jobs[name + "Types"] = pool.submit(compile_one, name + "Types", [name])
        for job in jobs.values():
            job.result()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", nargs="?", default="core")
    parser.add_argument("--imports", action="store_true", help="list required mathlib modules")
    args = parser.parse_args()
    modules, deps, imports, targets = plan(args.profile)
    if args.imports:
        print(" ".join(imports))
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version, flush=True)
    print(f"{args.profile} | {len(modules)} proof modules | {len(targets)} comparisons", flush=True)
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    paths = [p for p in paths if not p.is_relative_to(ROOT / ".lake/build")]
    require(
        all(
            any((p / (imp.replace(".", "/") + ".olean")).is_file() for p in paths)
            for imp in imports
        ),
        "Load the pinned mathlib cache first.",
    )
    output = ROOT / ".lake" / ("replay-" + args.profile + ".log")
    output.parent.mkdir(exist_ok=True)
    output.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
        folder = Path(temp)
        for m in modules:
            for suffix in (".lean", "Types.lean"):
                shutil.copyfile(SOURCE / (m + suffix), folder / (m + suffix))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, *paths])))
        env.setdefault("LEAN_NUM_THREADS", "1")
        compile_modules(folder, modules, deps, env)
        run = subprocess.run(
            ["lean", "--run", str(CHECKS / "ReplayCheck.lean"), *modules],
            env=env,
            cwd=folder,
            text=True,
            stdout=subprocess.PIPE,
        )
        if run.returncode:
            raise SystemExit(run.stdout[-1800:] or "Kernel replay failed")
        lines = run.stdout.splitlines()
        checked = [tuple(line.split()[1:3]) for line in lines if line.startswith("TYPE_OK ")]
        require(
            len(checked) == len(targets) and set(checked) == targets, "Theorem inventory mismatch"
        )
        replayed = [line.split()[1] for line in lines if line.startswith("REPLAY_OK ")]
        require(replayed == modules + [m + "Types" for m in modules], "Incomplete replay")
        require(any(line.startswith("BASE trust=0 ") for line in lines), "Unexpected trust level")
        require(
            lines[-1].startswith("VERIFIED ") and lines[-1].endswith(f" pairs={len(targets)}"),
            "No final verification receipt",
        )
        output.write_text(run.stdout)
        print(*lines[-2:], sep="\n")
        print("Verified", args.profile, "profile. Receipt:", output.relative_to(ROOT))


if __name__ == "__main__":
    main()
