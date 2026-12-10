"""Time fresh CaDiCaL solves and ASCII LRAT generation on the archived CNFs."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import perf_counter
from zipfile import ZipFile

from reproduce import ARCHIVE, ROOT, artifact_file, select


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical", default="cadical", help="CaDiCaL 2.1.2 executable")
    parser.add_argument("--group", default="all")
    parser.add_argument("--resume-log", type=Path, action="append", default=[],
                        help="skip completed solves listed in this log (repeatable)")
    parser.add_argument("--timeout", type=float, default=300, help="seconds per formula")
    parser.add_argument("--scratch", type=Path, default=ROOT.parent / "tmp" / "solver-timing")
    args = parser.parse_args()
    solver = shutil.which(args.cadical)
    if not solver:
        parser.error("CaDiCaL executable unavailable")
    args.scratch.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([solver, "--version"], text=True).strip()
    print(json.dumps({"solver_version": version, "options": ["-q", "--lrat", "--no-binary"],
                      "timeout_seconds_per_formula": args.timeout}), flush=True)
    completed = set()
    for log in args.resume_log:
        for line in log.read_text(encoding="utf-8-sig").splitlines():
            row = json.loads(line)
            if row.get("status") == "UNSAT":
                completed.add(row["stem"])
    for record in select(args.group):
        stem = record["stem"]
        if stem in completed:
            continue
        print(json.dumps({"start": stem}), flush=True)
        with tempfile.TemporaryDirectory(prefix="timing-", dir=args.scratch) as work:
            cnf = Path(work) / (stem + ".cnf")
            lrat = Path(work) / (stem + ".lrat")
            with ZipFile(ARCHIVE / record["archive"]) as archive:
                artifact_file(archive, cnf.name, record["files"][cnf.name], cnf)
            start = perf_counter()
            try:
                result = subprocess.run([solver, "-q", "--lrat", "--no-binary", str(cnf), str(lrat)],
                                        capture_output=True, text=True, timeout=args.timeout)
            except subprocess.TimeoutExpired:
                print(json.dumps({"stem": stem, "status": "timeout",
                                  "seconds": round(perf_counter() - start, 3)}), flush=True)
                continue
            elapsed = perf_counter() - start
            if result.returncode != 20 or not lrat.is_file() or lrat.stat().st_size == 0:
                raise RuntimeError(f"{stem}: exit {result.returncode}\n{result.stdout}\n{result.stderr}")
            print(json.dumps({"stem": stem, "status": "UNSAT", "seconds": round(elapsed, 3),
                              "lrat_bytes": lrat.stat().st_size}), flush=True)


if __name__ == "__main__":
    main()
