"""Check the apostrophe correction against a verified pre-correction Edition 4.1 build."""
import argparse
import re
from pathlib import Path

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
ACK = ("We thank Richard Fitzpatrick for kindly granting permission to include quotations and "
       "adapted passages from his English translation of Euclid’s Elements in our formalisation "
       "and accompanying documentation.")
LICENCE = ("Fernando Galaz-García and Fabian Januszewski license their original scholarly "
           "exposition and diagrams under Creative Commons Attribution 4.0 International "
           "(CC BY 4.0). Fitzpatrick’s protected expression and other third-party material "
           "are excluded from this licence. Quotations and adaptations from his translation "
           "are included within the scope of his permission.")
URL = "https://creativecommons.org/licenses/by/4.0/"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def project_inputs(recorder):
    lines = recorder.read_text().splitlines()
    return {Path(line[6:]).as_posix() for line in lines if line.startswith("INPUT ")
            and line.endswith(".tex") and not Path(line[6:]).is_absolute()}


def links(page):
    # PDF object numbers can change when a new annotation is inserted before the body.
    return [{k: v for k, v in link.items() if k != "xref"} for link in page.get_links()]


def compare(name, pages, previous_build, successor_build):
    job = name + "-v4"
    a, b = [d / job / job for d in (previous_build, successor_build)]
    old_file = a.with_suffix(".pdf")
    new_file = ROOT / "books/pdf/edition-4.1" / (name + ".pdf")
    require(b.with_suffix(".pdf").read_bytes() == new_file.read_bytes(), str(new_file))
    for ext in [".aux", ".toc", ".out"]:
        require(a.with_suffix(ext).read_bytes() == b.with_suffix(ext).read_bytes(),
                f"{job}: changed {ext} labels, contents or bookmarks")
    inputs = project_inputs(a.with_suffix(".fls"))
    require(inputs == project_inputs(b.with_suffix(".fls")), f"{job}: changed input list")

    with pymupdf.open(old_file) as old, pymupdf.open(new_file) as new:
        require(len(old) == len(new) == pages, f"{job}: page count")
        require(old.get_toc() == new.get_toc(), f"{job}: outline")
        require(old.get_page_labels() == new.get_page_labels(), f"{job}: page labels")
        require(new.metadata["subject"] == old.metadata["subject"], f"{job}: PDF subject")
        orig = " ".join(old[0].get_text().split())
        old_ack = ACK.replace("Euclid’s", "Euclid's")
        require(orig.count(old_ack) == 1 and LICENCE in orig, f"{job}: earlier credit and licence")
        expected = orig.replace(old_ack, ACK)
        require(" ".join(new[0].get_text().split()) == expected, f"{job}: corrected title")
        require(old[0].rect == new[0].rect and old[0].rotation == new[0].rotation,
                f"{job}: title page geometry")
        require(links(old[0]) == links(new[0]), f"{job}: title links")
        require(any(link.get("uri") == URL for link in new[0].get_links()), f"{job}: licence link")
        for idx in range(1, pages):
            left, right = old[idx], new[idx]
            where = f"{job} physical page {idx + 1}"
            require(left.rect == right.rect and left.rotation == right.rotation, where + ": geometry")
            text = right.get_text()
            require(left.get_text() == text and ACK not in " ".join(text.split()), where + ": text")
            require(links(left) == links(right), where + ": link target or location")
            x, y = [p.get_pixmap(dpi=120, colorspace=pymupdf.csRGB, alpha=False) for p in (left, right)]
            require(x.samples == y.samples, where + ": rendered page")
    print(f"{job}: corrected build matched stored PDF; title and licence verified; "
          f"{pages - 1} subsequent pages identical in text, rendering and links", flush=True)
    return inputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous_build", type=Path)
    parser.add_argument("successor_build", type=Path)
    args = parser.parse_args()
    closure = set()
    for volume, pages in [("book-i", 301), ("book-ii", 68), ("elements-i-ii", 371)]:
        closure.update(compare(volume, pages, args.previous_build, args.successor_build))
    sources = ROOT / "books/source/elements-latex"
    require(closure == {str(p.relative_to(sources)) for p in sources.rglob("*.tex")},
            "Effective project inputs differ from the 19-file effective source set")
