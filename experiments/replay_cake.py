"""Replay the archived pairs with an independent CakeML checker."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter
from zipfile import ZipFile

from reproduce import ARCHIVE, ROOT, artifact_file, select


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--group", default="all")
    parser.add_argument("--scratch", type=Path, default=ROOT.parent / "tmp" / "cake_replay")
    parser.add_argument("--heap", type=int, default=4096, help="heap in MiB")
    parser.add_argument("--stack", type=int, default=1024, help="stack in MiB")
    parser.add_argument("--timeout", type=float, default=240, help="seconds per archived proof")
    args = parser.parse_args()
    checker = args.checker.resolve(strict=True)
    args.scratch.mkdir(parents=True, exist_ok=True)
    print(f"CHECKER sha256={hashlib.sha256(checker.read_bytes()).hexdigest()} "
          f"heap_mib={args.heap} stack_mib={args.stack} per_case_timeout_s={args.timeout:g}", flush=True)
    for record in select(args.group):
        stem = record["stem"]
        with tempfile.TemporaryDirectory(prefix="proof-", dir=args.scratch) as folder:
            cnf, lrat = (stem + suffix for suffix in (".cnf", ".lrat"))
            with ZipFile(ARCHIVE / record["archive"]) as archive:
                for name in (cnf, lrat):
                    artifact_file(archive, name, record["files"][name], Path(folder) / name)
            start = perf_counter()
            command = [str(checker), f"--CML_HEAP_SIZE={args.heap}", f"--CML_STACK_SIZE={args.stack}",
                       cnf, lrat]
            result = subprocess.run(command, cwd=folder, capture_output=True, text=True, timeout=args.timeout)
            if result.returncode or result.stdout.splitlines() != ["s VERIFIED UNSAT"] or result.stderr.strip():
                raise RuntimeError(f"{stem}: exit={result.returncode}, "
                                   f"stdout={result.stdout!r}, stderr={result.stderr!r}")
            print(f"PASS {stem} ({perf_counter()-start:.3f}s) s VERIFIED UNSAT", flush=True)


if __name__ == "__main__":
    main()
