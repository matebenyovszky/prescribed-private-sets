"""Verify exact file hashes and check the coverage of the archived Lean run."""

import hashlib
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = {
    "Deletion.GridCover.prescribedAt",
    "Deletion.GridCover.prescribed",
    "Deletion.GridCover.firstParameters",
    "Deletion.GridCover.fixedFamily",
    "Deletion.GridCover.freshSplit",
    "Deletion.GridCover.Prescribed.fibreSizes",
    "Deletion.GridCover.fixedRange",
    "Deletion.GridCover.compositeExcess",
    "Residues.Split.count",
    "Residues.Split.liftCount",
    "Residues.Example120.fullExample",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_hashes():
    files = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in files and Path(name).name == name, f"Bad filename {name}")
        file = ROOT / name
        require(file.is_file() and not file.is_symlink(), f"Missing file {name}")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"Mismatch {name}")
        files.add(name)
    needed = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "kernel.log",
              "verify.py", "replay.py", "README.md", "SCOPE.md", "LICENSE", "LICENSE-text.md",
              "CITATION.cff", "Prescribed.md", "prescribed.py", "cases.py",
              "cross.mjs", "prescribed.log", "Grid.log"}
    require(needed <= files, f"Missing hashes {needed - files}")
    return files


def verify_sources(files):
    sources = {p.stem: p.read_text(encoding="utf-8-sig") for p in ROOT.glob("*.lean")}
    require(len(sources) == 21, "Unexpected number of sources")
    require(set(sources) == {n[:-5] for n in files if n.endswith(".lean")}, "Source mismatch")
    todo = ["FibreVector", "GridExcess", "LiftCount"]
    seen = set()
    while todo:
        m = todo.pop()
        if m not in seen:
            require(m in sources, f"Missing source {m}")
            seen.add(m)
            for dep in re.findall(r"^import ([\w.]+)", sources[m], re.M):
                if not dep.startswith("Mathlib."):
                    todo.append(dep)
    require(seen == set(sources), "Unrelated source files")
    return sources


def verify_log(sources):
    log = (ROOT / "kernel.log").read_text(encoding="utf-8")
    require(log.startswith("Lean (version 4.33.1,"), "Unexpected Lean version")
    require(log.splitlines()[-1] == "PASS", "Incomplete run")
    require("sorryAx" not in log and "error:" not in log, "Inspect Lean output")
    for event in ("Checking", "replaying"):
        observed = re.findall("^" + event + r" (\w+)$", log, re.M)
        require(Counter(observed) == Counter(sources.keys()), f"Check {event} lines")
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        log, re.M)
    names = {name for name, _ in reports}
    require(MAIN <= names, f"Missing results {MAIN - names}")
    for name, used in reports:
        require(not used or set(used.split(", ")) <= ALLOWED, f"Inspect axioms for {name}")
    expected = Counter(
        target.rsplit(".", 1)[-1]
        for src in sources.values()
        for target in re.findall(r"^#print axioms ([\w.]+)", src, re.M)
    )
    require(len(names) == len(reports) == 51, "Unexpected number of distinct reports")
    require(Counter(n.rsplit(".", 1)[-1] for n in names) == expected, "Report mismatch")
    return len(names)


if __name__ == "__main__":
    files = verify_hashes()
    modules = verify_sources(files)
    count = verify_log(modules)
    print(f"PASS {len(files)} hashes, {len(modules)} sources and replays, {count} axiom reports")
