"""Verify the historical signed Git tag, current edition PDF digests, and detached historical errata."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
signers = root / "provenance/signature/allowed-signers"
principal = signers.read_text().split()[0]
raw = (root / "provenance/signature/release.tag").read_bytes()
obj = hashlib.sha1(b"tag " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
if obj != "b6fca1c17c6eebdc5e5410ef8a657b7b8deb847c":
    raise ValueError("Signed tag identity differs")
body, marker, armor = raw.partition(b"-----BEGIN SSH SIGNATURE-----")


def verify(data, sig, namespace):
    command = ["ssh-keygen", "-Y", "verify", "-f", str(signers), "-I", principal,
               "-n", namespace, "-s", str(sig)]
    subprocess.run(command, input=data, check=True)
    control = subprocess.run(command, input=data + b"x", capture_output=True)
    if control.returncode == 0:
        raise ValueError("Modified signed input accepted")


with tempfile.TemporaryDirectory() as tmp:
    signature = Path(tmp) / "tag.sig"
    signature.write_bytes(marker + armor)
    verify(body, signature, "git")
manifest = root / "provenance/edition-4.1/SHA256SUMS"
entries = {path: digest for digest, path in (line.split("  ", 1) for line in manifest.read_text().splitlines())}
for name, pages in [("book-i", 301), ("book-ii", 68), ("elements-i-ii", 371)]:
    path = f"books/pdf/edition-4.1/{name}.pdf"
    pdf = root / path
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    if entries[path] != digest:
        raise ValueError(f"Edition 4.1 digest differs for {pdf}")
    info = subprocess.check_output(["pdfinfo", str(pdf)], text=True)
    if int(next(line.split()[1] for line in info.splitlines() if line.startswith("Pages:"))) != pages:
        raise ValueError(f"Page count differs for {pdf}")
    print(name, pages, digest)
errata = sorted((root / "books/errata").glob("ERRATUM_*.md"))
if len(errata) != 7:
    raise ValueError("Historical erratum set differs")
for erratum in errata:
    verify(erratum.read_bytes(), erratum.with_suffix(".md.sig"), "euclid-erratum")
