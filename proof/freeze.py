"""Build only the problem definitions, with no challenge placeholders."""
from pathlib import Path
import hashlib
import sys

GROVER_SHA256 = "4f306c514ca117885ffbb11e894708d25cc695b5a8f5dce6c86d48182f9cf59c"
CUT = "/-- Selects which cells `(m, k)` of `groverGrid` a solution claims for `groverFindAny`"

def freeze(path):
    raw = Path(path).read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != GROVER_SHA256:
        raise ValueError("Expected Grover.lean from the pinned discoveries commit")
    prefix, sep, tail = raw.decode("utf8").partition(CUT)
    if not sep or "sorry" in prefix or "def groverGrid " not in prefix:
        raise ValueError("Unrecognised boundary of the declarations")
    frozen = prefix + "-- Local extract ends before the open challenge declarations.\nend QuantumComputation.Specs\n"
    Path("Frozen.lean").write_bytes(frozen.encode("utf8"))
    print("Extracted fixed definitions, including groverGrid, without any challenge holes.")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 freeze.py path/to/QuantumComputationSpecs/Algorithms/Grover.lean")
    freeze(sys.argv[1])
