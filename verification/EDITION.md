# Reproducing Edition 4.1

From the repository root, verify the edition inputs and PDFs, then build all three volumes.

```sh
sha256sum -c provenance/edition-4.1/SHA256SUMS
python3 verification/edition.py
bash verification/build-edition-4.1.sh
```

The build uses Bubblewrap on Linux, pdfTeX 1.40.20 (TeX Live 2019/Debian), latexmk 4.67, T1 font encoding, Computer Modern, CM-Super and AMS fonts. Dependencies include English Babel, AMS mathematics and theorem packages, TikZ/PGF, hyperref and cleveref. The script sets the historical epoch, job names, paths, glyph mappings and locale in an offline environment. It checks final logs and compares each output with the corresponding distributed PDF. Other TeX distributions may produce different bytes.

For a reading build, run `latexmk -pdf` on any of `book-i-v4.tex`, `book-ii-v4.tex` or `elements-i-ii-v4.tex` from the [source directory](../books/source/elements-latex). The v4 driver names are shared across fourth-edition revisions. No external images or bibliography processor are required. [Editorial equivalence and provenance](../provenance/edition-4.1/README.md)
