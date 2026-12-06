# Euclid Revisited: From the Elements to Formal Proof and Back

**Fernando Galaz-García and Fabian Januszewski**

[![Zenodo concept DOI 10.5281/zenodo.24902823](https://zenodo.org/badge/DOI/10.5281/zenodo.24902823.svg)](https://doi.org/10.5281/zenodo.24902823)

**Read Edition 4.1** · [Books I and II together (371 pages)](books/pdf/edition-4.1/elements-i-ii.pdf) · [Book I (301 pages)](books/pdf/edition-4.1/book-i.pdf) · [Book II (68 pages)](books/pdf/edition-4.1/book-ii.pdf) · [Translation credit](THIRD_PARTY_RIGHTS.md)

This project follows Euclid’s propositions from classical mathematical text into Lean and back into mathematical prose. The formal development makes the objects, hypotheses and steps available for inspection. The reconstructed books explain what the proofs establish and which assumptions they use. A reader can follow the exposition without installing Lean.

Repository release **v1.0.0** covers **Books I and II**. The authors accepted back-translation **Edition 4.1**, and Fabian Januszewski signed its scholarly edition tag. [Acceptance and signature verification](provenance/edition-4.1/ACCEPTANCE.md) The [complete LaTeX source](books/source/elements-latex) accompanies the three volumes. Lean **4.35.0** identifies the compiler for the accepted Books I–II proof library. Subsequent books are outside this distribution.

## Read a proposition in Lean

Book I has 48 numbered propositions and Book II has 14. The index maps each number to its canonical Lean declaration, including the cases with several formal versions. For the axioms, start with the explicit geometric classes in the proof library. [Proposition index](provenance/evidence/canon62.tsv) · [Book I](formalization/lean435/Elements/BookI.lean) · [Book II](formalization/lean435/Elements/BookII.lean) · [Axiomatic system](formalization/lean435/Elements/Axioms.lean)

With Elan and the pinned toolchain available, build from a checkout with these commands.

```sh
cd formalization/lean435
lake build
```

The package uses Lean core and has no external Lake dependencies. The distribution also includes the independent metric development, the frozen metric-free baseline and their historical models. [Guide to the developments](documentation/FORMALIZATION.md)

## Evidence and reproduction

Independent audits compared the historical text, statements, proofs and exposition. Findings led to formal repairs, changes in the reconstructed books, and corrections to descriptions of proofs and dependencies. The port audit supports all 62 proposition equivalences under its recorded qualifications. Of these, 29 use an additional mathematical transport argument. [Provenance and acceptance](provenance/README.md) · [Audit findings and limitations](provenance/AUDITS.md) · [Builds and verification](verification/README.md)

## Acknowledgements

We thank Richard Fitzpatrick for kindly granting permission to include quotations and adapted passages from his English translation of Euclid's *Elements* in our formalisation and accompanying documentation.

## Attribution and citation

Claude and GPT assisted proof development, formalisation, reconstruction and independent review. The two human authors supervised the work, adjudicated findings and take scholarly responsibility. The books preserve the historical title-page credit. [Authors](AUTHORS.md)

Fernando Galaz-García and Fabian Januszewski (2026). *Euclid Revisited: From the Elements to Formal Proof and Back*. Books I and II, v1.0.0 (back-translation Edition 4.1). Zenodo. [https://doi.org/10.5281/zenodo.24902824](https://doi.org/10.5281/zenodo.24902824)

Use the version-specific DOI above to cite or reproduce v1.0.0. The concept DOI identifies the project across releases. [Concept DOI](https://doi.org/10.5281/zenodo.24902823) · [Citation metadata](CITATION.cff) · [Archived v1.0.0 checksum manifest](release/v1.0.0/RELEASE_MANIFEST.sha256)

Richard Fitzpatrick kindly granted permission for the project to include and redistribute credited excerpts and adaptations from his translation. The authors license their original formalisation and software under Apache-2.0 and their original books, figures and scholarly documentation under CC BY 4.0. Fitzpatrick’s expression is excluded from those grants. [Acknowledgements](ACKNOWLEDGEMENTS.md) · [Translation credit and permission](THIRD_PARTY_RIGHTS.md) · [Component terms](LICENSES/COMPONENTS.md) · [Editorial acceptance dossier](provenance/edition-4.1/README.md)
