# Erratum to the released v2 editions — the angle-order disclosure under Axiom 1.21

**Status.** A version-specific erratum to the historical **released v2** editions, issued on the
reviewers' decision 4 of 2026-10-25 ("Historical v1 and v2 errata: Disclosure accepted",
`books/editions/3e-acceptance-correction/REVIEWER_DECISIONS_20261025.md`). It is valid only when
it carries the owner's signature `ERRATUM_v2_ANGLE_ORDER.md.sig`, checked as in
`books/editions/3e-acceptance-correction/ERRATA_SIGNING_INSTRUCTIONS.md`.

**The released v2 editions are unchanged, and the correction is not incorporated in them.** No
v2 tag is moved, the release package `books/editions/releases/v2/` is not edited (it is sealed by
its own `SHA256SUMS`), and its PDFs are not reissued. They still print the false sentence below,
and anyone reading them should read it together with this erratum. The correction was made later,
in revision **3e.4**, which is a separate signed revision (§3) and not part of this release.

## 1. Which release, which files, which pages

The release consists of three annotated tags, all on `f362c66`: `edition-book-i-v2`,
`edition-book-ii-v2` and `edition-books-i-ii-v2` (measured with `git rev-parse <tag>^{commit}` at
`a4519b2`). Its documentation is `books/editions/releases/v2/` (`README.md`, `RELEASE_RECORD.md`,
`ARTIFACTS.tsv`). The released binaries were built from `2082cc5`, and
`elements-latex/v2/01-axioms.tex` is the same blob (`5776aad7…`) at `2082cc5` and at `f362c66`.

| v2 edition | driver | `ARTIFACTS.tsv` | prints the sentence | page (PDF page / printed folio) |
|---|---|---|---|---|
| Book I v2 | `elements-latex/book-i-v2.tex` | `book-i-v2.pdf`, 135 pages, sha256 `a6dcb110…275f` | yes | PDF page 27 (printed folio 19) |
| Books I–II v2 | `elements-latex/elements-i-ii-v2.tex` | `elements-i-ii-v2.pdf`, 160 pages, sha256 `3fe0f927…162e` | yes | PDF page 30 (printed folio 24) |
| Book II v2 | `elements-latex/book-ii-v2.tex` | `book-ii-v2.pdf` | no (it does not read `v2/01-axioms.tex`) | — |

**Page convention.** Every page number in this erratum is given as *PDF page N (printed folio M)*:
the PDF page is the 1-based page index a PDF viewer shows, counting from the cover; the printed
folio is the number in the running head of that page.

The sentence is in a `\disclose` paragraph under **Axiom 1.21** ("Exclusivity of angle
comparison", `\label{fax:ang-asymm}`, whose heading is on PDF page 26
(printed folio 18) of Book I v2 and PDF page 29 (printed folio 23) of Books I–II v2). The whole paragraph, including the two adjacent
sentences quoted in §2, is on the one page given in the table.

How the pages were measured (at `a4519b2`). `git archive f362c66 elements-latex` was unpacked into
a scratch directory, and each driver was built there with the edition build command (`latexmk -C`,
then `SOURCE_DATE_EPOCH=1790294400 FORCE_SOURCE_DATE=1 latexmk -pdf`). Then `pdftotext` was
searched page by page. The rebuilt PDFs have the page counts of `ARTIFACTS.tsv` (135 and 160). They
are **not** byte-identical to its sha256 values, so the page numbers are those of a rebuild of the
tagged sources, not a reading of the released binaries, which are kept outside the repository
[inference: the difference comes from the build directory, and the text layout is the same].
Re-measured at `78e26c5` (TeX Live 2022) with the same commands, both conventions: the false
sentence is on PDF page 27 / 30, whose running head prints 19 / 24, and the Axiom 1.21 heading is
on PDF page 26 / 29, printed 18 / 23 (the `.aux` records `fax:ang-asymm` on printed page 18 / 23).

## 2. The false sentence

Source: `elements-latex/v2/01-axioms.tex`, lines **1038–1040** at `f362c66` (measured with
`git show f362c66:elements-latex/v2/01-axioms.tex`). Quoted exactly:

```tex
assume, because Euclid proves it at I.23. Asymmetry transports nothing. The right-hand
substitution rule (replacing the \emph{greater} angle by a congruent one) remains unassumed and
underivable, and I.7's inequalities are chosen so that it is never wanted.}
```

It is false: the rule is a theorem (§3). The two adjacent sentences rest on the same refuted
premise, that comparing angles requires transporting an interior ray into a congruent angle:

- lines 1035–1038, "Asymmetry, not transitivity, and the difference is load-bearing. Transitivity
  of ``less than'' for angles would be strictly stronger, and it demands transporting an interior
  ray into a \emph{congruent} angle --- that is angle transfer, …";
- lines 1041–1043, "Honest necessity status: … There is no proof-theoretic route, because the base
  relates an interior ray at one vertex to one at another only through a congruence of the whole
  angles, which is angle transfer again."

These nine lines (1035–1043 at `f362c66`) are byte-identical to v1's lines 1027–1035 at `29273c6`.
They are Codex's finding A-ANGLEORDER (tag `codex-third-edition-acceptance-handoff-20261024` →
`6241d41`) and the investigation `books/editions/3e-acceptance-correction/B1_ANGLE_ORDER_FINDING.md`.

## 3. The correct statement

The right-hand substitution rule (replacing the *greater* angle by a congruent one) is not
assumed, but it is derivable. When the replacing angle's three points are not collinear, it is a
theorem: if `∠abc < ∠def` and `∠def ≅ ∠ghi`, with `g, h, i` not collinear, then
`∠abc < ∠ghi`. It is proved by *rebuilding* the interior witness with segment transfer,
side–angle–side and the crossbar axiom, not by transporting it. Transitivity of "less than" for
angles follows from it. Neither proof uses the asymmetry axiom (`ElemAngleCN5`) or angle transfer
(I.23). I.7's inequalities are chosen so that neither is ever wanted.

This is the text of revision 3e.4: content commit `d1ae4a1`,
`elements-latex/v2/01-axioms.tex:1072–1077` (in the paragraph 1069–1077), authorised by the
owner's signed tag `edition-v2-rev-3e.4` → `513d817`. There it cites **Lemma 2.67**(a) and (c)
("comparison of angles: right substitution and transitivity"), which at `a4519b2` renders on printed folio
104 of `book-i-v2.pdf` and printed folio 109 of `elements-i-ii-v2.pdf` (the `.aux` of the 3e.4
builds, whose PDF sha256 are the recorded `cac00ea7…089e` and `559035ac…abae`); re-measured at
`78e26c5` on the 3e.4 builds in the worktree, that is PDF page 112 (printed folio 104) of the
301-page `book-i-v2.pdf` and PDF page 115 (printed folio 109) of the 370-page
`elements-i-ii-v2.pdf`. The corrected O2 and O3
are 3e.4's lines 1069–1072 and 1078–1081 of the same file at `d1ae4a1`.

Lean evidence, at `a4519b2` after `cd elements && lake build Elements Elements.BookII` (138 jobs).
The script is `books/editions/3e-acceptance-correction/evidence/ERRATA_Verify.lean`, and its output
is `ERRATA_Verify.out.txt` beside it:

```text
@Elements.angLt_congr_right : ∀ … [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngles P] {a b c d e f g h i : P},
  ¬Collinear g h i → AngLt a b c d e f → AngCong d e f g h i → AngLt a b c g h i
@Elements.angLt_trans : ∀ … (same seven classes) …,
  AngLt a b c d e f → AngLt d e f g h i → AngLt a b c g h i
'Elements.angLt_congr_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Elements.angLt_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The declarations are `elements/Elements/BookI_AngTri0.lean:125` and
`elements/Elements/BookI_21_24_25.lean:202` (at `a4519b2`). Neither has `ElemAngleCN5` among its
hypotheses. That neither depends on `prop_I_23` or `angLt_asymm` was measured by the closure walk
of `books/editions/3e-acceptance-correction/evidence/B1Closure.lean` at `54f977d`/`d1ae4a1`
(`CHANGE_REGISTER.md` §1). Whether asymmetry is derivable by another route is still open
(`elements/Elements/Axioms.lean:636–645`), and this erratum does not answer it.

## 4. Related, not part of this release

- The signed revision **3e.3** (`edition-v2-rev-3e.3` → `ad44a73`) prints the same sentence
  (`elements-latex/v2/01-axioms.tex:1056` at `ad44a73`, measured with `git show` at `a4519b2`).
  Revision 3e.4 supersedes it, and that tag is left unchanged too.
- The superseded v1 editions print it as well. Their erratum is `ERRATUM_v1_ANGLE_ORDER.md`
  beside this file.
