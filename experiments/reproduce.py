"""Verify the data and Lean material accompanying the manuscript."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "experiments" / "certificates"
LEAN = ROOT / "lean"
MANIFEST = ARCHIVE / "manifest.json"


def records():
    rows = json.loads(MANIFEST.read_text(encoding="utf-8"))
    last_diameter = {12: 5, 13: 6, 14: 7, 15: 8, 16: 8, 17: 9, 18: 10, 19: 11}
    expected = {(n, m) for n, upper in last_diameter.items() for m in range(5, upper + 1)}
    expected.update({(None, "at most 3"), (None, 4)})
    if len(rows) != len(expected) or {(r["order"], r["marked_diameter"]) for r in rows} != expected:
        raise ValueError("Certificate manifest does not cover exactly the branches used in the proof.")
    return rows


def select(group):
    selected = [r for r in records() if group == "all" or r["archive"] == group + ".zip"]
    if not selected:
        raise ValueError(f"Unknown certificate group: {group}")
    return selected


def artifact_file(archive, name, spec, destination=None):
    digest = hashlib.sha256()
    size = 0
    with archive.open(name) as src:
        if destination is None:
            for chunk in iter(lambda: src.read(4 << 20), b""):
                size += len(chunk)
                digest.update(chunk)
        else:
            with destination.open("wb") as out:
                for chunk in iter(lambda: src.read(4 << 20), b""):
                    size += len(chunk)
                    digest.update(chunk)
                    out.write(chunk)
    if size != spec["bytes"] or digest.hexdigest() != spec["sha256"]:
        raise ValueError(f"Manifest mismatch: {archive.filename}/{name}")


def validate_archives(group):
    for record in select(group):
        with ZipFile(ARCHIVE / record["archive"]) as archive:
            for name, spec in record["files"].items():
                artifact_file(archive, name, spec)
        print("HASH OK", record["stem"], flush=True)


def replay(lean, group, scratch):
    for record in select(group):
        with tempfile.TemporaryDirectory(prefix="lrat-", dir=scratch) as folder:
            target = Path(folder)
            with ZipFile(ARCHIVE / record["archive"]) as archive:
                for name, spec in record["files"].items():
                    if name.endswith((".cnf", ".lrat")):
                        artifact_file(archive, name, spec, target / name)
            subprocess.run(
                [lean, "--run", str(LEAN / "CheckCertificates.lean"), record["stem"]],
                cwd=target,
                check=True,
            )


def check_lean(lean, scratch):
    subprocess.run([lean, "--version"], check=True)
    with tempfile.TemporaryDirectory(prefix="lean-", dir=scratch) as cache:
        env = dict(os.environ, LEAN_PATH=cache)
        required_imports = ("VisibilityGraph", "Assembly", "ShortestRoutes", "TriangleAnchor",
                            "MarkedRouteModel", "NeighborhoodEnumeration",
                            "Prism", "TriangleDiskPorts")
        for name in required_imports:
            print("CHECK", name, flush=True)
            subprocess.run([lean, "-o", str(Path(cache) / f"{name}.olean"), f"{name}.lean"],
                           cwd=LEAN, env=env, check=True)
        for name in ("PathCover", "Leaves", "NeighborhoodBound", "NearCompleteNeighborhood", "TriangleSeedModel", "SharpSeven",
                     "CheckCertificates", "NeighborhoodProfiles",
                     "TriangleSurfaceArithmetic", "BipartiteCycleArithmetic",
                     "TwoLeafOddCycle", "TriangleAnchorArithmetic", "AttachmentWindow",
                     "SplitGeodesic", "LeafAnchors", "BipartiteRailArithmetic", "MarkedEndpointBox",
                     "SharpOddVisibility"):
            print("CHECK", name, flush=True)
            subprocess.run([lean, f"{name}.lean"], cwd=LEAN, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["hashes", "replay", "lean", "example"])
    parser.add_argument("--group", default="all", help="all, marked-diameter, or order-12 through order-19")
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--scratch", type=Path, default=ROOT.parent / "tmp" / "result-reproduce")
    args = parser.parse_args()
    if args.action == "example":
        subprocess.run([sys.executable, "-B", str(ROOT / "experiments" / "verify_witness.py"),
                        str(ROOT / "experiments" / "sharp-seven.json")], check=True)
    elif args.action == "hashes":
        validate_archives(args.group)
    else:
        lean = shutil.which(args.lean)
        if not lean:
            parser.error("Lean executable unavailable. Install Lean 4.19.0 or provide --lean.")
        args.scratch = args.scratch.resolve()
        args.scratch.mkdir(parents=True, exist_ok=True)
        if args.action == "replay":
            replay(lean, args.group, args.scratch)
        else:
            check_lean(lean, args.scratch)


if __name__ == "__main__":
    main()
