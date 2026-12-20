"""Compile the staged OAI import closure by direct Lean invocations.

Run inside the pinned mathlib environment. This alternative to 'lake build'
requires a new output directory. It does not reuse previous OAI oleans.
"""
import concurrent.futures as cf
import graphlib
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1] / "lean"
src = root / ".lake/oai-src"
obj = Path(sys.argv[1]).resolve()
jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
os.environ["LEAN_PATH"] = str(obj) + os.pathsep + os.environ.get("LEAN_PATH", "")
graph = {}
def visit(x):
    if x in graph:
        return
    file = src / (x.replace(".", "/") + ".lean")
    deps = re.findall(r"^(?:public |meta |private |all )*import (?:all )?([A-Za-z0-9_.]+)",
                      file.read_text(), re.M)
    graph[x] = [y for y in deps if y.startswith("OAI.")]
    for y in graph[x]:
        visit(y)

visit("OAI.NumberTheory.RankCircuits.LT.Coda")
if set(graph) != {p.relative_to(src).with_suffix("").as_posix().replace("/", ".")
                  for p in src.rglob("*.lean")} or len(graph) != 1367:
    raise SystemExit("Unexpected OAI closure")
if jobs == 0:
    print("Validated the 1367-module import graph")
    sys.exit(0)
obj.mkdir(parents=True, exist_ok=False)

def compile_file(x):
    p = x.replace(".", "/")
    out = obj / (p + ".olean")
    out.parent.mkdir(exist_ok=True, parents=True)
    subprocess.run(["lean", "-j2", "-DautoImplicit=false", "-o", out, p + ".lean"],
                   cwd=src, check=True)

sorter = graphlib.TopologicalSorter(graph)
sorter.prepare()
ready, active = [], {}
with cf.ThreadPoolExecutor(jobs) as pool:
    while sorter.is_active():
        ready.extend(sorter.get_ready())
        while ready and len(active) < jobs:
            name = ready.pop()
            active[pool.submit(compile_file, name)] = name
        for future in cf.wait(active, return_when=cf.FIRST_COMPLETED).done:
            future.result()
            name = active.pop(future)
            sorter.done(name)
            print("Checked", name, flush=True)
subprocess.run([sys.executable, root.parent / "scripts/check.py", obj], check=True)
