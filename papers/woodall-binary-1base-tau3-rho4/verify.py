"""Replay the frozen Rev 3 Woodall certificates without touching the stored files."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Run with assertions enabled; do not use python -O.")

root = Path(__file__).resolve().parent
with TemporaryDirectory(prefix="woodall-rev3-") as td:
    work = Path(td)
    files = (root / "SHA256SUMS_REV3.txt").read_text(encoding="utf-8").splitlines()
    for entry in files:
        expected, name = entry.split(maxsplit=1)
        candidate = root / name
        if not candidate.exists():
            with gzip.open(root / (name + ".gz"), "rb") as src:
                data = src.read()
        else:
            data = candidate.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        (work / name).write_bytes(data)
    for script in ("verify_binary_theorem_consolidated.py", "verify_all7lines_60orbits_exact.py"):
        subprocess.run([sys.executable, script], cwd=work, check=True)
    def read(name):
        return json.loads((work / name).read_text(encoding="utf-8"))["mapping_128_directions"]
    if read("cert_all7lines_60orbits_exact.json") != read("mapping_256_to_60_all7lines.json"):
        raise SystemExit("Independent 256-direction mapping differs from the snapshot.")
print("Rev 3 hashes, both exact replays, and all saved orbit transports verified.")
