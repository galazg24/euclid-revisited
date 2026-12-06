# Verification of the final Edition 4.1 title pages

The comparison baseline is the previously reviewed Edition 4.1 at `1b4ca02c777faf88dd2a4b848bc5989c7b8ea220`. The authors retain that snapshot and its receipt `9a23f24f6501486e13d9bac314311045461dc00e` privately. The [editorial diff](APOSTROPHE.patch) shows the sole change to the 19 effective TeX inputs and the matching change to the comparator’s expected acknowledgement. The public comparator accepts the previous build as an external input so the new distribution can stand alone.

| Volume | Pages | SHA-256 of both corrected builds and the distributed PDF |
|---|---:|---|
| Book I | 301 | `fefdd68cb17d405ef708782925e837a311a6ebe3a72454f53ce552de50c50993` |
| Book II | 68 | `804b2b6ed9b54ca430086cf6dde081a88ce755d6ad7a0056f1364257451bbcd7` |
| Combined | 371 | `41d1e010aeb78c491dd4c181d7d54a955c07d8dbce0f6a85a90c145c68caf57f` |

Two isolated offline builds used separate source copies and empty output directories with pdfTeX 1.40.20, latexmk 4.67 and the recorded epoch, locale, font settings and virtual paths. Each output matched the independently rebuilt copy byte-for-byte. The logs passed the established checks for unresolved references and citations, duplicate labels and destinations. [Build instructions](../../verification/EDITION.md)

On each title page the extracted text changed in one code point, from U+0027 to U+2019 in the acknowledgement. The full scoped licence, page geometry and link annotations matched. At 120 dpi, all changed pixels fell within the three-column, seven-row rectangle from (693, 819) up to (696, 826), exclusive, in the word *Euclid’s*. On the remaining 300, 67 and 370 pages the complete text, RGB pixels, page geometry and links matched. The outlines, page labels, TeX numbering and cross-reference records, table of contents and bookmark files matched. The 19-file recorder input closure matched. The formalisation, historical models, mathematical exposition and diagram inputs retained their reviewed bytes. This comparison used the existing verified Lean build evidence.

Fabian independently confirmed the earlier Edition 4.0 to pre-correction Edition 4.1 comparison, including the 737 post-title pages. He relied on the earlier verification receipt for the TeX Live 2019 rebuild. The two clean builds above concern the final apostrophe correction.
