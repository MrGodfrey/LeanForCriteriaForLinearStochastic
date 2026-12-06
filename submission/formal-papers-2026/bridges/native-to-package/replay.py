"""Check fourteen stochastic-control interfaces in two normally built packages."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PREFIX = Path("Papers/arxiv_2610_14975")


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, required=True, help="original repository's built formalization directory")
    parser.add_argument("--package", type=Path, required=True, help="built annual repository's arxiv/2610.14975 directory")
    parser.add_argument("--output", type=Path, required=True, help="audit output directory")
    args = parser.parse_args()
    original, package, out = [p.resolve() for p in (args.original, args.package, args.output)]
    out.mkdir(parents=True, exist_ok=True)
    spec = json.loads((HERE / "interfaces.json").read_text())
    if len(spec["pairs"]) != 14:
        raise ValueError("The interface list must contain 14 declarations")
    versions = {}
    fingerprints = {}
    for role, root, prefix in (("original", original, Path()), ("package", package, PREFIX)):
        version = capture(["lake", "env", "lean", "--version"], root)
        if spec["lean_version_fragment"] not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
            raise RuntimeError(f"Unexpected Lean binary for {role}: {version}")
        manifest = json.loads((root / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        actual = capture(["git", "rev-parse", "HEAD"], root / ".lake/packages/mathlib")
        if mathlib.get("rev") != spec["mathlib"] or actual != spec["mathlib"]:
            raise ValueError(f"Unexpected mathlib lock or checkout for {role}")
        versions[role] = {"lean": version, "mathlib": actual}
        for mod, expected in spec["modules"].items():
            path = prefix / Path(*mod.split("."))
            if checksum(root / path.with_suffix(".lean")) != expected[role + "_source_sha256"]:
                raise ValueError(f"Unexpected source in {role}: {mod}")
            obj = root / ".lake/build/lib/lean" / path
            fingerprints.setdefault(mod, {})[role] = {ext: checksum(obj.with_suffix(ext)) for ext in
                                                     (".ilean", ".olean", ".olean.server", ".olean.private")}
    with tempfile.TemporaryDirectory() as folder:
        paths = Path(folder) / "pairs.tsv"
        rows = []
        for module, current, packed in spec["pairs"]:
            rel = Path(*module.split(".")).with_suffix(".olean")
            rows.append("\t".join([str(original / ".lake/build/lib/lean" / rel), str(package / ".lake/build/lib/lean" / PREFIX / rel), current, packed]))
        paths.write_text("\n".join(rows) + "\n")
        command = ["lake", "env", "lean", "--run", str(HERE / "Transport.lean"), str(paths), *sorted(spec["modules"])]
        with (out / "proofs.jsonl").open("w") as stdout, (out / "lean.stderr").open("w") as stderr:
            check = subprocess.run(command, cwd=original, stdout=stdout, stderr=stderr)
    if check.returncode:
        raise SystemExit(f"Lean exited {check.returncode}; see proofs.jsonl and lean.stderr")
    rows = [json.loads(line) for line in (out / "proofs.jsonl").read_text().splitlines()]
    if {r["original"] for r in rows} != {r[1] for r in spec["pairs"]} or len(rows) != 14:
        raise ValueError("Lean emitted an incomplete result set")
    for r in rows:
        for key in ("package_type_well_typed_after_namespace_translation", "original_to_package", "package_to_original"):
            if not r[key]:
                raise ValueError(f"{r['original']} failed {key}")
    summary = {
        "paper": "2610.14975", "submission_commit": spec["submission_commit"], "exit": check.returncode,
        "verified_bidirectional_maps": len(rows), "versions": versions,
        "same_types_and_binder_modes": [r["original"] for r in rows if r["types_definitionally_equal"] and r["same_binder_modes"]],
        "same_type_different_inference": [r["original"] for r in rows if r["types_definitionally_equal"] and not r["same_binder_modes"]],
        "independent_finite_binder_reordered": [r["original"] for r in rows if not r["types_definitionally_equal"]],
        "object_sha256": fingerprints, "proofs_sha256": checksum(out / "proofs.jsonl"),
        "auditor_sha256": {f: checksum(HERE / f) for f in ("Transport.lean","interfaces.json","replay.py")},
    }
    (out / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("14 original→package and 14 package→original adapters kernel-checked.")


if __name__ == "__main__":
    main()
