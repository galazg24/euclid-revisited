"""Build and audit the distributed proof packages under their own pinned toolchains."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "verification/frozen"
DIGESTS = {
    "lean431/elements": "64d7c75aff96352d36b1efc8a4baff628cca8f5b8fa81e26f387e8638bbc2e38",
    "lean435": "031c48e65915f7a1748a8a6df5e9e14fb6b6d6bbc1b9a70834357f57ddb92545",
}
TWIN = "d6f94dc0f7bfa8e3862d26af464cac9ba42882fdea7a826f64f02ff2c2619397"


def audit(package, expected, tmp):
    def lean(source, **env):
        subprocess.run(["lake", "env", "lean", str(source)], cwd=package,
                       env={**os.environ, **env}, check=True)

    subprocess.run(["lake", "build", "Elements", "Elements.BookII"], cwd=package, check=True)
    for book in ("I", "II"):
        manifest = str(TOOLS / f"MANIFEST-{book}.tsv")
        lean(TOOLS / "SourceScan.lean", SOURCE_SCAN_IMPORTS="Elements,Elements.BookII",
             SOURCE_SCAN_ROOTS="Elements", SOURCE_SCAN_MANIFEST=manifest, SOURCE_SCAN_LABEL=book,
             SOURCE_SCAN_SANCTIONED="propext,Classical.choice,Quot.sound", SOURCE_SCAN_PARTITION="1",
             SOURCE_SCAN_BOOK=book, SOURCE_SCAN_BOOK_ORDER="I,II",
             SOURCE_SCAN_BOOK_NAMESPACES="I=;II=Elements.BookII")
        if book == "I":
            lean(TOOLS / "R6_OrderAudit.lean", R6_MANIFEST=manifest)
        else:
            forbidden = "SSSHyp AngleTransferHyp TriIneqHyp EquidistOffLineHyp SegNondegHyp ApexHyp SquareLtHyp I18Hyp"
            lean(TOOLS / "R6_OrderAudit_II.lean", R6_MANIFEST=manifest,
                 R6_BOOK_ROMAN="II", R6_PROP_PREFIX="prop_II", R6_N_PROPS="14",
                 R6_O1_ROOT="11", R6_O1_EXPECTED_CLOSURE="2,6,11",
                 R6_O1_ROOT_FORBIDDEN_BINDERS=",".join("Elements." + name for name in forbidden.split()))

    export = tmp / "declarations.jsonl"
    lean(TOOLS / "Export.lean", AUDIT_OUT=str(export))
    rows = [json.loads(line) for line in export.read_text().splitlines()]
    records = {row["name"]: row for row in rows}
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    if len(rows) != len(records) or hashlib.sha256(canonical).hexdigest() != expected:
        raise ValueError("Declaration inventory differs from the accepted export")
    twin = tmp / "twin.txt"
    cert = TOOLS / "TransportCertificate.lean"
    lean(cert, REVIEW_TWIN_OUT=str(twin))
    if hashlib.sha256(twin.read_bytes()).hexdigest() != TWIN:
        raise ValueError("Transport certificate closure differs")
    bad = tmp / "WrongOdd.lean"
    original = cert.read_text()
    target = "∧ n = k + k + 1"
    if original.count(target) != 1:
        raise ValueError("Wrong-OddBy control has lost its target")
    bad.write_text(original.replace(target, "∧ n = k + k"))
    result = subprocess.run(["lake", "env", "lean", str(bad)], cwd=package,
                            capture_output=True, text=True)
    if result.returncode == 0 or "error:" not in result.stdout + result.stderr:
        raise ValueError("Wrong-OddBy negative control failed")
    print(f"{package.name}: {len(rows)} exported records verified; transport and negative control passed", flush=True)


if __name__ == "__main__":
    sources = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "formalization"
    subprocess.run(["lake", "build"], cwd=sources / "lean431/lean", check=True)
    with tempfile.TemporaryDirectory() as scratch:
        for name, digest in DIGESTS.items():
            audit(sources / name, digest, Path(scratch))
