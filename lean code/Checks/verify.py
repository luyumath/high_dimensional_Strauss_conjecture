"""Build the project, check the proofs and replay the imported Lean modules."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake" / "joint"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {"Strauss.High.weakMany", "Strauss.Ten.tenGlobal", "Strauss.High.weightedMany"}
FILES = ["Check.lean", "Checks/High.lean", "Checks/Ten.lean", "Checks/Joint.lean"]


def inputs():
    """Identify a source tree even when it is distributed without Git history."""
    paths = set(Path(".").glob("*.lean"))
    for folder in ("Strauss", "Checks", "vendor"):
        paths.update(Path(folder).rglob("*.lean"))
    paths.update(Path("Checks").glob("*.py"))
    paths.update(map(Path, ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]))
    h = hashlib.sha256()
    for path in sorted(paths, key=lambda p: p.as_posix()):
        h.update(path.as_posix().encode("utf-8") + b"\0")
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def output(*args):
    return subprocess.check_output(args, encoding="utf-8").strip()


def run(name, *args):
    log = OUT / (name + ".log")
    print("Running", " ".join(map(str, args)), flush=True)
    with log.open("wb") as stream:
        proc = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"{name} failed. See {log}")
    return log.read_text(encoding="utf-8")


def audit(file):
    text = run(file.stem, "lake", "env", "lean", str(file))
    matches = re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        text)
    expected = re.findall(r"(?m)^#print axioms (\S+)", file.read_text(encoding="utf-8"))
    if not matches or len(matches) != len(expected):
        raise ValueError((file, len(matches), len(expected)))
    axioms = {}
    for name, deps in matches:
        used = {a.strip() for a in deps.split(",") if a.strip()}
        if not used.issubset(AXIOMS):
            raise ValueError((name, used))
        axioms[name] = sorted(used)
    if file.stem == "Joint":
        if not THEOREMS.issubset(axioms):
            raise ValueError(THEOREMS.difference(axioms))
        for test in ("unweighted", "ten", "weighted"):
            if not any(n.endswith("Strauss.Joint." + test) for n in axioms):
                raise ValueError(f"Missing joint check for {test}")
    print(file, len(matches), "axiom reports", flush=True)
    return {"reports": len(matches), "main": {n: axioms[n] for n in sorted(THEOREMS & axioms.keys())}}


def versions():
    lean = output("lean", "--version")
    if "version 4.36.0," not in lean:
        raise RuntimeError(lean)
    packages = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    revs = {p["name"]: p["rev"] for p in packages}
    if revs["mathlib"] != MATHLIB:
        raise RuntimeError("Unexpected Mathlib revision")
    for name, rev in revs.items():
        pkg = Path(".lake/packages") / name
        if (pkg / ".git").exists() and output("git", "-C", str(pkg), "rev-parse", "HEAD") != rev:
            raise RuntimeError(f"{name} differs from the lockfile")
    return {"source_sha256": inputs(), "lean": lean, "dependencies": revs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isolated-all", action="store_true",
                        help="also replay every module separately against its own imports")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    OUT.mkdir(exist_ok=True, parents=True)
    summary = OUT / "result.json"
    summary.unlink(missing_ok=True)
    result = versions()
    run("build", "lake", "build")
    result["checks"] = {f.stem: audit(f) for f in map(Path, FILES)}
    options = ["--isolated-all"] if args.isolated_all else []
    run("replay", sys.executable, "Checks/replay.py", *options)
    records = OUT / "replay" / "records.tsv"
    with records.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    result["modules"] = len(rows)
    for key in ("checked", "shared", "runtime", "isolated"):
        result[key] = sum(int(row[key]) for row in rows)
    result["replay_digest"] = hashlib.sha256(records.read_bytes()).hexdigest()
    if versions() != {key: result[key] for key in ("source_sha256", "lean", "dependencies")}:
        raise RuntimeError("The checked inputs changed during verification")
    summary.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("Verified", len(rows), "modules. See", summary.relative_to(ROOT))


if __name__ == "__main__":
    main()
