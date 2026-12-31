"""Rebuild the pinned dependencies and replay both Find-Any score arguments.

No network calls. Uses a fresh temporary tree, without reading built
QuantumComputation or QuantumComputationSpecs modules from the checkout.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
PIN = "a88de8ff65d78af564b2373088ca369dc95f6547"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PHYSLIB = "af04d60bcd7618af849ff511e0a19d77f709937e"
GROVER = "QuantumComputationSpecs.Algorithms.Grover"
OURS = ["Potential","Amortize","Frontier","Score","Average","Large","Bridge","Certified"]
GOALS = ["RankedFindAny.lowest_possible", "RankedFindAny.upper_units"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) +)*import +([A-Za-z0-9_.]+)", re.M)


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def git(project, *args):
    return subprocess.check_output(["git","-C",str(project),*args])


def check_lib():
    expected = {}
    for record in (BASE / "UPSTREAM.txt").read_text("ascii").splitlines():
        blob, rel = record.split("  ")
        require(re.fullmatch(r"Track2Grover/(?:[a-zA-Z0-9_]+/)*[a-zA-Z0-9_.]+", rel), rel)
        data = (BASE / rel).read_bytes()
        # Git hashes include object type and size.
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual == blob, "Modified upstream file " + rel)
        if rel.endswith(".lean"):
            expected[rel[:-5].replace("/", ".")] = data
    require(len(expected) == 26, "Expected 26 upstream Lean modules")
    return expected


def external_checks(work, env):
    export = work / "score.ndjson"
    with export.open("wb") as out:
        subprocess.run(["leanexport","Certified","--",*GOALS], cwd=work,
                       env=env, stdout=out, check=True)
    sha = hashlib.sha256()
    with export.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            sha.update(block)
    print("leanexport SHA-256", sha.hexdigest(), flush=True)
    (work/"axioms.txt").touch()
    config = dict(export_file_path=export.name, use_stdin=False,
                  permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                  nat_extension=True, string_extension=True, pp_output_path="axioms.txt",
                  print_success_message=True)
    (work/"nanoda.json").write_text(json.dumps(config), encoding="ascii")
    subprocess.run(["nanoda_bin","nanoda.json"], cwd=work, env=env, check=True)
    used = (work/"axioms.txt").read_text("utf8")
    for ax in AXIOMS:
        require("axiom " + ax in used, "Missing independent axiom listing " + ax)
    print(used.strip(), flush=True)
    subprocess.run(["con-ron","--verified","--jobs=1",export.name], cwd=work,
                   env=env, check=True)


def replay(work, project, args):
    external = check_lib()
    packages = project / ".lake" / "packages"
    for folder, sha in [(project,PIN), (packages/"mathlib",MATHLIB), (packages/"physlib",PHYSLIB)]:
        require(git(folder, "rev-parse", "HEAD").decode().strip() == sha, "Different pin in " + str(folder))
    version = subprocess.check_output(["lean","--short-version"]).decode().strip()
    require(version == "4.35.0", "Expected Lean 4.35.0")
    lib = work / "lib"
    lib.mkdir()
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [lib, *sorted(packages.glob("*/.lake/build/lib/lean"))])
    source = work / "Grover.source"
    source.write_bytes(git(project,"show",PIN+":QuantumComputationSpecs/Algorithms/Grover.lean"))
    subprocess.run([sys.executable,"-I","-B",str(BASE/"freeze.py"),str(source)], cwd=work, check=True)
    processed = set()
    start = time.monotonic()
    def compile_module(name):
        if name in processed:
            return
        require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name), name)
        path = name.replace(".", "/")
        target = work/(path + ".lean")
        if name == GROVER:
            data = (work/"Frozen.lean").read_bytes()
        elif name.startswith("QuantumComputation."):
            data = git(project, "show", PIN+":"+path+".lean")
        elif name.startswith("Track2Grover."):
            data = external[name]
        elif name in OURS:
            data = (BASE / (name+".lean")).read_bytes()
        else:
            require(not name.startswith("QuantumComputationSpecs."), name)
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        for dep in IMPORT.findall(data.decode("utf8")):
            compile_module(dep)
        out = lib/(path+".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        print(f"{time.monotonic()-start:6.1f}s {name}", flush=True)
        cmd = ["lean","-j2","-t","250000","-M","4600","-o",str(out),path+".lean"]
        proc = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, encoding="utf8")
        body = proc.stdout + proc.stderr
        if proc.returncode or "sorryAx" in body:
            print(body, flush=True)
            raise RuntimeError("Lean failure in " + name)
        if name == "Certified":
            for statement in GOALS:
                match = re.search(re.escape("'" + statement + "' depends on axioms: [") + r"([^\]]*)\]", body)
                require(match and set(match.group(1).split(", ")) == set(AXIOMS), "Axiom list for " + statement)
            print(body.strip(), flush=True)
        elif name in OURS:
            require("warning:" not in body, body)
        processed.add(name)
    compile_module("Certified")
    require(set(external) <= processed, "Some of the lower-bound modules were not used")
    if not args.primary_only:
        for name in ["Bridge","Average","Large","Frontier","Amortize","Score","Potential"]:
            compile_module(name)
    if args.cross_check:
        external_checks(work, env)
    print(f"PASS {len(processed)} modules in {time.monotonic()-start:.1f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Pinned DeepMind checkout, with dependencies cached")
    parser.add_argument("--primary-only", action="store_true", help="Skip supplemental argument")
    parser.add_argument("--cross-check", action="store_true", help="Check the primary declarations with nanoda and con-ron")
    args = parser.parse_args()
    subprocess.run([sys.executable,"-I","-B",str(BASE/"check.py")], check=True)
    with tempfile.TemporaryDirectory(prefix="ranked-findany-") as tmp:
        replay(Path(tmp), args.project.resolve(), args)

if __name__ == "__main__":
    main()
