"""Check an extracted candidate archive, or its Git checkout (tracked files only)."""
import csv
import hashlib
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
manifest = "release/RELEASE_MANIFEST.sha256"
expected = {}
for line in (root / manifest).read_text().splitlines():
    value, name = line.split("  ", 1)
    if name in expected or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError(f"Malformed manifest entry {name}")
    expected[name] = value
if (root / ".git").exists():
    actual = set(subprocess.check_output(["git", "-C", str(root), "ls-files", "-z"]).decode().split("\0")[:-1])
else:
    actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() or p.is_symlink()}
if actual != set(expected) | {manifest}:
    raise ValueError(f"File set difference: {actual ^ (set(expected) | {manifest})}")
for name, value in expected.items():
    p = root / name
    if p.is_symlink() or hashlib.sha256(p.read_bytes()).hexdigest() != value:
        raise ValueError(f"Manifest mismatch: {name}")
with (root / "provenance/SOURCE_FILES.tsv").open() as source:
    for row in csv.DictReader(source, delimiter="\t"):
        data = (root / row["file"]).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if digest != row["git_blob"] or expected[row["file"]] != row["sha256"]:
            raise ValueError(f"Upstream mismatch: {row['file']}")
for name in sorted(actual):
    if name.endswith(".md"):
        for href in re.findall(r'\[[^\]\n]*\]\(([^)\n]+)\)', (root / name).read_text()):
            if "://" not in href and not href.startswith(("#", "mailto:")):
                path = href.split("#")[0]
                if path and not ((root/name).parent / path).exists():
                    raise ValueError(f"Broken link: {name} -> {href}")
print(f"Verified {len(actual)} files, upstream blob identities and relative document links")
