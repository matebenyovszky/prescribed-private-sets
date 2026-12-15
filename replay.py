"""Replay the local modules with the pinned Lean and a prepared Mathlib environment."""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
root = Path(__file__).resolve().parent
sources = {p.stem: p for p in root.glob("*.lean")}

# Schedule modules in layers, compiling only after all local imports succeed.
pending = {
    m: set(re.findall(r"^import (\w+)", p.read_text(encoding="utf-8-sig"), re.M))
       & sources.keys()
    for m, p in sources.items()
}
layers = []
while pending:
    ready = sorted(k for k, v in pending.items() if not (v & pending.keys()))
    if not ready:
        raise SystemExit("Cyclic imports")
    layers.append(ready)
    for k in ready:
        pending.pop(k)
modules = sum(layers, [])

# Resolve the dependency paths before changing the working directory.
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join([
    ".",
    *(str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep)
      if p and p != "."),
])

with tempfile.TemporaryDirectory(dir=root) as work:
    def run(*cmd):
        p = subprocess.run(
            cmd, cwd=work, env=env, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, encoding="utf-8",
        )
        print(p.stdout, end="", flush=True)
        p.check_returncode()
        return p.stdout

    if "version 4.33.1," not in run("lean", "--version"):
        raise SystemExit("Wrong toolchain")

    def build(m):
        src = root / (m + ".lean")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src.read_text(encoding="utf-8-sig")):
            raise SystemExit("Check proof source: " + m)
        shutil.copyfile(src, Path(work) / src.name)
        print("Checking", m, flush=True)
        s = run("lean", "-j", "2", "-o", m + ".olean", src.name)
        lines = re.findall(r"depends on axioms: \[([^\]]*)\]", s)
        if (
            ("does not depend on any axioms" not in s and not lines)
            or "sorryAx" in s
            or any(set(x.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                   for x in lines)
        ):
            raise SystemExit("Inspect dependencies: " + m)

    with ThreadPoolExecutor(max_workers=2) as pool:
        for layer in layers:
            list(pool.map(build, layer))

    # Use the same routine as leanchecker -v on our exact list. This avoids
    # a directory walk of every Mathlib object for each target on Windows.
    def check(m):
        driver = Path(work) / ("Replay_" + m + ".lean")
        driver.write_text(
            "import LeanChecker\n#eval do\n"
            f"  replayFromImports `{m}\n"
            f"  IO.println \"replaying {m}\"\n",
            encoding="utf-8",
        )
        return run("lean", "-j", "2", driver.name)

    with ThreadPoolExecutor(max_workers=2) as pool:
        replay = "".join(pool.map(check, modules))
    for m in modules:
        if "replaying " + m not in replay.splitlines():
            raise SystemExit("Missing replay: " + m)
    print("PASS")
