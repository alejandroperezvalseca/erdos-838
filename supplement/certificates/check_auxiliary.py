"""Run the auxiliary checks. The two full 95-mark calculations run separately."""
from pathlib import Path
import hashlib
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED = "f51dc3aa2ea1313c2041f0eb6971007c0fb2799087f02b606bbc8bc73d2d6f74"


def main():
    data = (ROOT.parent / "l29tail.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != EXPECTED:
        raise ValueError("Unexpected tail data")
    for script in ("tail.py", "independent/tail.py", "independent/reductions.py", "evaluate.py"):
        print("Running", script, flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-u", str(ROOT / script)], check=True)
    print("Auxiliary checks passed. The two full 95-mark checks are separate.")


if __name__ == "__main__":
    main()
