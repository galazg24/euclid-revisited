"""Validate the release metadata against the official published schemas."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--schemas", type=Path, help="offline directory with zenodo.json and cff.json")
args = parser.parse_args()
specs = [
    (".zenodo.json", "zenodo", "https://raw.githubusercontent.com/zenodo/zenodo/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json",
     "e275ddb915367510c4809db54b672fdd1fd31d133b55d9509eb2460022073562"),
    ("CITATION.cff", "cff", "https://raw.githubusercontent.com/citation-file-format/citation-file-format/1.2.0/schema.json",
     "0b8d22140da702d766df318dcff3a91af2f39521298dcf36d76315fd99cc169b"),
]
for name, short, url, expected in specs:
    raw = (args.schemas / (short + ".json")).read_bytes() if args.schemas else urlopen(url, timeout=30).read()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Published schema changed for {name}; inspect before accepting")
    data = (ROOT / name).read_text()
    obj = json.loads(data) if short == "zenodo" else yaml.safe_load(data)
    jsonschema.validate(obj, json.loads(raw), format_checker=jsonschema.FormatChecker())
    print(f"{name} passed schema validation")
z = json.loads((ROOT / ".zenodo.json").read_text())
c = yaml.safe_load((ROOT / "CITATION.cff").read_text())
authors = []
for a in c["authors"]:
    entry = {"name": f"{a['family-names']}, {a['given-names']}", "affiliation": a["affiliation"]}
    if "orcid" in a:
        entry["orcid"] = a["orcid"].rsplit("/", 1)[-1]
    authors.append(entry)
if (c["title"], authors, c["type"], c["abstract"], c["keywords"]) != (
        z["title"], z["creators"], z["upload_type"], z["description"], z["keywords"]):
    raise ValueError("Citation and archive records disagree")
