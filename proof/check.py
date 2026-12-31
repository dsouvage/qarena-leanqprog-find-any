"""Exact score and instance checks. Requires Python 3.10+, standard library only."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import csv
import hashlib
import json

COST = F(514159265358979323847, 628318530717958647692)
UNIT = 10**6
GRID = [1 << i for i in range(11)]
CELLS = [(f"fa-m{m}-k{k}", m, k) for m in GRID for k in GRID]
NAME = "lit-deepmind-fqc-findany"
FQC = "a88de8ff65d78af564b2373088ca369dc95f6547"
GROVER = "4f306c514ca117885ffbb11e894708d25cc695b5a8f5dce6c86d48182f9cf59c"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERIFIER = "443bd962684d9319fab9b4dc77125811b7d0021619c3d1da2ae2782e1e50f051"
HERE = Path(__file__).resolve().parent
FILE = HERE / "cells.csv"
FIELDS = ["instance", "m", "k", "instance_sha256", "cost", "credited_to", "accepted_entry"]


def check(flag, detail):
    if not flag:
        raise ValueError(detail)


def numeric():
    # At every pi in (0,3.141593) the slack is larger than zero.
    # Its derivative in pi is negative.
    p, eta = F(3141593, UNIT), F(1, 10**7)
    a = F(818309, UNIT)
    slope = F(1, 8) - a*(1+eta)/4
    margin = F(1, 4) - eta/2 + p*slope
    check(slope < 0 and margin > 0, "finite cutoff estimate")
    check(a < COST <= F(818310, UNIT), "incumbent cost interval")
    check(ceil(UNIT*COST) == 818310, "incumbent score")
    print("Rational margin at pi upper bound:", margin)
    print("Proved minimum and published numerator after upward rounding: 818310")


def entry(row, name):
    obj = row[name]
    return F(int(obj["num"], 16), int(obj["den"], 16))


def from_cache(cache, cell):
    raw = (cache / f"leanqprog_{cell}.json").read_text("utf8")
    snap = json.loads(raw)
    check(snap["board"] == "leanqprog" and snap["instance"] == cell, cell)
    ref = snap["reference"]
    check(entry(ref, "value") == F(818310, UNIT), cell + " reference")
    check(str(COST) in ref["type"] or
          "514159265358979323847/628318530717958647692" in ref["type"], cell + " ratio")
    hits = [item for item in snap["best_per_user"] if item["user"] == NAME]
    check(len(hits) == 1 and hits[0]["baseline"], cell + " baseline")
    check(all(entry(x["score"], "cost") >= F(818310, UNIT)
              for x in snap["best_per_user"]), cell + " better entry")
    row = hits[0]
    check(entry(row["score"], "cost") == F(818310, UNIT), cell + " upper")
    return f"https://qarena.ai/b/leanqprog/s/{row['number']}"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bundle_check(bundle):
    code = bundle / "verifiers" / "leanqprog.py"
    check(digest(code) == VERIFIER, "QArena verifier file hash")
    root = bundle / "instances" / "leanqprog"
    check({p.stem for p in root.glob("fa-*.json")} == {t[0] for t in CELLS}, "grid")
    first, hashes = None, {}
    for cell, m, k in CELLS:
        path = root / (cell + ".json")
        obj = json.loads(path.read_text("utf8"))
        check((obj.pop("instance"), obj.pop("m"), obj.pop("k")) == (cell, m, k), cell)
        if first is None:
            first = obj
        check(first == obj, cell + " non-uniform configuration")
        hashes[cell] = digest(path)
    check((first["mode"], first["cell"]) == ("ranked", "findany"), "wrong task")
    s = first["specification"]
    check((s["commit"], s["file_sha256"]) == (FQC, GROVER), "challenge pin")
    check(first["pins"]["lean"] == "v4.35.0" and
          first["pins"]["mathlib_commit"] == MATHLIB, "Lean configuration")
    check("ceil(10^6 groverFindAnyRelCost m k) / 10^6" in first["score"]["cost"],
          "score definition")
    print("All 121 ranked instance files match after removing the cell identifier, m and k.")
    return hashes

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, help="extracted QArena leanqprog verifier")
    parser.add_argument("--snapshots", type=Path, help="public leaderboard JSON directory")
    parser.add_argument("--create", action="store_true", help="create a new manifest from both inputs")
    args = parser.parse_args()
    numeric()
    hashes = bundle_check(args.bundle) if args.bundle else {}
    if args.create:
        check(args.bundle and args.snapshots, "both sources required to create manifest")
        rows = [(key, m, k, hashes[key], "81831/100000", NAME, from_cache(args.snapshots, key))
                for key, m, k in CELLS]
        with FILE.open("x", newline="", encoding="ascii") as fp:
            out = csv.writer(fp, lineterminator="\n")
            out.writerow(FIELDS)
            out.writerows(rows)
    with FILE.open("r", newline="", encoding="ascii") as fp:
        reader = csv.DictReader(fp)
        check(reader.fieldnames == FIELDS, "wrong fields")
        rows = list(reader)
    check(len(rows) == 121, "expected 121 cells")
    links = set()
    for (key, m, k), row in zip(CELLS, rows):
        check((row["instance"], int(row["m"]), int(row["k"])) == (key, m, k), key)
        check(row["credited_to"] == NAME and F(row["cost"]) == F(818310, UNIT), key)
        url = row["accepted_entry"]
        check(url.startswith("https://qarena.ai/b/leanqprog/s/") and
              url.rsplit("/", 1)[1].isdigit() and url not in links, key)
        links.add(url)
        if hashes:
            check(hashes[key] == row["instance_sha256"], key + " instance hash")
        if args.snapshots:
            check(url == from_cache(args.snapshots, key), key + " witness")
    print("Manifest covers 121 distinct ranked cells and 121 distinct DeepMind entries.")
    if args.snapshots:
        print("Confirmed the scores and submission numbers against all public snapshots.")


if __name__ == "__main__":
    main()
