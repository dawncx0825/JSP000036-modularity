"""Fetch the pinned OpenAI source slice and check every Git blob before building."""
from hashlib import sha1
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PIN = "25d68c071b4859f800ddbe07a3d51f37830104d2"
BUILD = ROOT / "lean/.lake"
DEST = BUILD / "oai-src"
entries = [line.split() for line in (ROOT / "audit/OAI.blobs").read_text().splitlines()]
if len(entries) != 1367 or len({s for _, s in entries}) != 1367:
    raise SystemExit("Incomplete blob list")
for _, path in entries:
    if not path.startswith("OAI/") or ".." in Path(path).parts or not path.endswith(".lean"):
        raise SystemExit(f"Bad path {path}")

def fetch():
    repo = BUILD / "openai"
    repo.mkdir(parents=True, exist_ok=True)

    def git(*args, **kwargs):
        subprocess.run(["git", "-C", str(repo), *args], check=True, **kwargs)

    if not (repo / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", "https://github.com/openai/math.git")
    git("fetch", "--depth=1", "--filter=blob:none", "origin", PIN)
    git("sparse-checkout", "set", "--no-cone", "--stdin",
        input="".join("/lean/" + p + "\n" for _, p in entries), text=True)
    git("checkout", "--detach", PIN)
    return repo / "lean"

source = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else fetch()
for expected, path in entries:
    data = (source / path).read_bytes()
    digest = sha1(b"blob %d\0" % len(data) + data).hexdigest()
    if expected != digest:
        raise SystemExit(f"Blob mismatch: {path}")
    target = DEST / path
    target.parent.mkdir(exist_ok=True, parents=True)
    if not target.exists() or target.read_bytes() != data:
        target.write_bytes(data)
if {str(p.relative_to(DEST)) for p in DEST.rglob("*.lean")} != {s for _, s in entries}:
    raise SystemExit("Unexpected extra sources in the staging directory")
print(f"Verified {len(entries)} OpenAI source blobs at {PIN}")
