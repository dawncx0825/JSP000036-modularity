"""Compile this project's ten modules and enforce the transitive axiom whitelist."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1] / "lean"
names = "Bridge Euler Local Recurrence LBridge Comparison Analytic Statement Transfer JSP036".split()
out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root / ".lake/recheck"
out.mkdir(parents=True, exist_ok=True)
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH", "")
allowed = {"propext", "Classical.choice", "Quot.sound"}
version = subprocess.check_output(["lean", "--version"], text=True)
print(version, end="")
if "version 4.34.1," not in version:
    raise SystemExit("Unexpected Lean toolchain")
for name in names:
    print("Checking", name, flush=True)
    file = root / (name + ".lean")
    result = subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o",
                             out / (name + ".olean"), file.name],
                            cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for decl in re.findall(r"^#print axioms (\S+)", file.read_text(), re.M):
        found = re.search("'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if not found or set(found[1].split(", ")) != allowed:
            raise SystemExit("Missing or unexpected axiom report for " + decl)
print("All axiom checks passed")
