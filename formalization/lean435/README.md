# Euclid's Elements, Books I-II (Lean 4, module system)

This repository is **generated**. It is produced from the euclids_elements
development at commit `acf1947c861f851e28163c02dd9816d550d233e3` (euclid-book-ii-v7-frozen) by
`palomar/generate/generate.py` (sha256 `ea264fcb2cc09a2c35690db168f823afa809a3350163dc516641e5e7005558b2`; generator committed at euclids_elements commit `74ab48e40336643d735da28a9b4a515c416fe94d`), and contains Books I and II only:
the import closure of `Elements` and `Elements.BookII` (136 files). Book III is not
included.

The only changes from the source are mechanical and are listed, with per-file diff counts,
in `TRANSFORMS.md`: toolchain `leanprover/lean4:v4.35.0`, conversion to the Lean module system,
four deprecated-name renames, `def` to `theorem` on two Prop-valued declarations, and one
recorded patch to `Elements/Meta/Canonical.lean`. Do not edit the Lean sources here;
change the generator and regenerate.

Build: `lake build` (no dependencies; Lean core only).

Licence: Apache-2.0, see `LICENSE`.
