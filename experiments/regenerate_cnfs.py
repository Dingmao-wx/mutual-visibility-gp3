"""Regenerate the 34 CNFs used in the proof and compare archived SHA-256."""
import argparse
import hashlib
import importlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "experiments" / "certificates" / "manifest.json"


class HashWriter:
    def __init__(self):
        self.digest = hashlib.sha256()

    def write(self, value):
        data = value.encode("ascii")
        self.digest.update(data)
        return len(value)


def generate(record):
    if record["order"] is None:
        local = importlib.import_module("local_routes_cnf")
        limit = 4 if record["marked_diameter"] == 4 else 3
        routes = local.LocalRoutes(8, limit, exact=limit == 4)
        offset = 8
        for pair in routes.pairs:
            offset = routes.witnesses(pair, offset)
        return routes.clauses
    search = importlib.import_module("search")
    from pysat.formula import CNF

    stem = record["stem"]
    match = re.fullmatch(r"d(\d+)-n(\d+)-s8-m(\d+)(-[a-z0-9-]+)", stem)
    if not match:
        raise ValueError(stem)
    diameter, order, marked = map(int, match.groups()[:3])
    flags = set(match[4][1:].split("-"))
    enabled = {
        "minimal": "minimal_order", "lex": "lex_distances", "route": "route_minimal",
        "local": "local_gp", "metric": "metric_encoding", "leaves": "leaf_structure",
    }
    unknown = flags - enabled.keys() - {"deg5"}
    if unknown or order != record["order"] or marked != record["marked_diameter"]:
        raise ValueError((stem, unknown))
    config = {enabled[flag]: True for flag in flags if flag in enabled}
    if "deg5" in flags:
        config["degree_cap"] = 5
    formula = CNF()

    class Sink:
        add_clause = staticmethod(formula.append)

    if "leaves" in flags and not isinstance(record.get("leaf_intervals"), bool):
        raise ValueError(f"Missing historical leaf-interval setting: {stem}")
    search.encode(Sink(), order, diameter, 8, marked_diameter=marked,
                  leaf_intervals=record.get("leaf_intervals", True), **config)
    return formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pysat-dir", type=Path, help="optional path to a local python-sat installation")
    parser.add_argument("--group", help="optional manifest archive stem, for example order-18")
    parser.add_argument("--stem", help="regenerate just this manifest stem")
    parser.add_argument("--output", type=Path, help="optional directory for verified DIMACS files")
    args = parser.parse_args()
    if args.pysat_dir:
        sys.path.insert(0, str(args.pysat_dir.resolve()))
    records = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if args.group:
        records = [record for record in records if record["archive"] == args.group + ".zip"]
        if not records:
            parser.error(f"Unknown archive group: {args.group}")
    if args.stem:
        records = [record for record in records if record["stem"] == args.stem]
        if not records:
            parser.error(f"No selected record has stem: {args.stem}")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for record in records:
        stem = record["stem"]
        ref = record["files"][stem + ".cnf"]["sha256"]
        formula = generate(record)
        writer = HashWriter()
        formula.to_fp(writer)
        digest = writer.digest.hexdigest()
        actual_count = len(formula.clauses)
        if digest != ref or actual_count != record["clauses"]:
            raise ValueError((stem, digest, ref, actual_count, record["clauses"]))
        if args.output:
            with (args.output / f"{stem}.cnf").open("w", encoding="ascii", newline="\n") as target:
                formula.to_fp(target)
        settings = {
            None: "no leaf clauses",
            False: "leaf clauses without interval implications",
            True: "leaf clauses with interval implications",
        }
        setting = ("local marked-distance formula" if record["order"] is None
                   else settings[record.get("leaf_intervals")])
        print(f"EXACT {stem} ({actual_count} clauses, {setting}) {digest}", flush=True)


if __name__ == "__main__":
    main()
