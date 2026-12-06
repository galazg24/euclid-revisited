# Verification and reproduction

From a clean checkout with Python 3, Git, OpenSSH (including `ssh-keygen -Y verify`) and Poppler, check the snapshot, Edition 4.1 volumes and historical signatures.

```sh
python3 verification/snapshot.py
python3 verification/edition.py
```

The manifest covers every versioned path except itself. In an extracted archive the verifier checks the complete file set, including unexpected files. Run this check before building there. The component-manifest digest in the source inventory is SHA-256 over lines of the form `<sha256>  <distribution path>\n`, sorted by distribution path within that component and commit.

Install Elan and select the exact toolchains listed in the [formalisation guide](../documentation/FORMALIZATION.md). The following command builds the metric proof library, builds both roots of the historic and current metric-free libraries, runs the source and canonical-order scans, reproduces the declaration inventories, compiles the transport certificate twice, and exercises a deliberately false version of the certificate.

```sh
python3 verification/lean.py
(cd formalization/lean431/lean && lake env lean tools/AxiomScan.lean && lake env lean tools/Fields.lean && lake env lean tools/Sweep.lean)
(cd formalization/lean431/model && lake build)
(cd formalization/lean431/elements-model && lake build && lake build ElementsModel.BookII.JointRealization ElementsModel.BookII.AcuteTriangleWitness ElementsModel.BookII.NonconvexApplication)
```

The two model packages use public Git dependencies at the locked revisions. Their first builds can use substantial disk space. Lake’s Mathlib cache is optional. The distributed `vendor-plane` is source code required by the historical model. Build controls and caches belong outside any future archive. See the [verification results](LEAN.md).

On Linux with Bubblewrap and the TeX environment in the [edition report](EDITION.md), run `bash verification/build-edition-4.1.sh`. It builds to a new temporary directory and compares the result with each preserved PDF. With another TeX distribution, inspect the resulting logs, pagination and text if the comparison fails.

For metadata, install Python packages `jsonschema` and `PyYAML`, then run `python3 verification/metadata.py`. This reads the published Zenodo legacy and CFF 1.2.0 schemas and checks their SHA-256 hashes. An offline copy may be supplied with `--schemas DIR`, using filenames `zenodo.json` and `cff.json`. The approved component grants and third-party exclusions are described in the versioned rights map. [Metadata record](METADATA.md)

For Edition 4.1, the [editorial dossier](../provenance/edition-4.1/README.md) records the historical comparison and links the current artifact manifest.
