#!/usr/bin/env python3
"""Match a Lean declaration inventory to an NDJSON proof export, including private names."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from verify_all import AXIOMS, files, require
from external import LEAN_COMMIT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("inventory", "proofs", "public", "summary"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--all", action="store_true", help="Require coverage of every safe declaration")
    args = parser.parse_args()
    rows = json.loads(args.inventory.read_bytes())
    items = {tuple(row["components"]): (row["category"], row["module"]) for row in rows}
    require(len(items) == len(rows), "Repeated name in Lean inventory")
    modules = {row["module"] for row in rows}
    require(modules == {p.stem for p in files()}, "Inventory module set differs")
    names = args.public.read_text().splitlines()
    expected = {tuple(n.split(".")) for n in names}
    require(expected and len(expected) == len(names), "Invalid public name list")
    require(expected <= set(items) and all(items[x][0] == "thm" for x in expected),
            "Public name missing from the Lean inventory")
    kinds = Counter(k for k, _ in items.values())
    index = {0: ()}
    covered, axioms = set(), set()

    def add(kind, data):
        fields = ("type", "value") if kind in ("thm", "opaque", "def") else ("type",)
        for field in fields:
            require(type(data.get(field)) is int and data[field] >= 0, "Missing " + field)
        require(data.get("isUnsafe", False) is False and data.get("safety", "safe") == "safe",
                "Non-safe declaration in proof export")
        name = index[data["name"]]
        if kind == "axiom":
            axioms.add(".".join(name))
        if name in items:
            require(name not in covered and items[name][0] == kind,
                    "Repeated name or mismatched declaration type " + repr(name))
            covered.add(name)

    digest = hashlib.sha256()
    with args.proofs.open("rb") as f:
        header = f.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["githash"] == LEAN_COMMIT and meta["format"]["version"] == "3.1.0",
                "Unexpected toolchain or export format")
        for raw in f:
            digest.update(raw)
            # Expression and universe nodes are checked by the external proof readers.
            if raw.startswith((b'{"ie":', b'{"il":')):
                continue
            r = json.loads(raw)
            if "in" in r:
                i = r["in"]
                require(type(i) is int and i > 0 and i not in index, "Invalid name index")
                p = r.get("str", r.get("num"))
                part = p["str"] if "str" in r else p["i"]
                require(type(part) is (str if "str" in r else int), "Invalid name component")
                index[i] = index[p["pre"]] + (part,)
            elif "inductive" in r:
                for group, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                    for data in r["inductive"][group]:
                        add(kind, data)
            else:
                for kind in ("thm", "def", "opaque", "axiom"):
                    if kind in r:
                        add(kind, r[kind])
    require(axioms == AXIOMS, "Unexpected set of axioms")
    require(expected <= covered, "Public theorem missing from proof export")
    missing = set(items) - covered
    require(not (args.all and missing), f"Missing {len(missing)} declarations")
    result = {
        "modules": len(modules),
        "inventory": len(items),
        "types": dict(kinds),
        "declared_public_theorems": len(names),
        "exported_project_declarations": len(covered),
        "missing_by_kind": dict(Counter(items[x][0] for x in missing)),
        "transitive_axioms": sorted(axioms),
        "sha256": digest.hexdigest(),
    }
    args.summary.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(f"Matched {len(covered)} of {len(items)} safe declarations, including"
          f" {len(expected)} public theorem names.")
    print("SHA-256", digest.hexdigest())


if __name__ == "__main__":
    main()
