# Erratum A-I08 — the conventions rule that denies a restricted form of I.8

**Status.** A documentary erratum, issued on the reviewers' decision 3 of 2026-10-25
(`REVIEWER_DECISIONS_20261025.md`, "A-I08: Preserve the freeze and publish an explicit erratum").
It is valid only when it carries the owner's signature `ERRATUM_A-I08.md.sig`, checked as in
`ERRATA_SIGNING_INSTRUCTIONS.md`.

- **This is not a completeness waiver.** It waives no obligation, test or control, and it does not
  change the completeness waiver count.
- **The source statement remains a known documentary error** until it is corrected in an authorised
  successor of `elements-latex/CONVENTIONS.md`.
- **The source is not classified as corrected by this erratum.** `elements-latex/CONVENTIONS.md`
  is unchanged and still contains the false statement. Codex's finding A-I08 is not closed by this
  file; whether it now reads as disclosed is for the re-audit to decide.

## 1. The incorrect statement

**Source location:** `elements-latex/CONVENTIONS.md`, lines 352–356, rule 5′ (first five lines).
The file is in the Book I frozen table (839 paths,
`handoff/book-ii-repair-v2/book_i_freeze/book_i_frozen_surface.tsv`, row 343, sha256
`f53ada6c…6f96`), so it cannot be edited in place. At commit `a4519b2` its working-tree sha256 is
`f53ada6c0bd8b0cbdbee163cb5e0afc87b0604607d064a2affc247061c376f96`, the pinned value. Codex cites
the same lines (tag `codex-third-edition-acceptance-handoff-20261024` → `6241d41`,
`audit/THIRD_EDITION_FINDINGS_DISPOSITION.tsv`, row A-I08: `PARTIALLY_RESOLVED`, `MINOR`,
`NONBLOCKING_REPOSITORY_CONTRADICTION`).

Quoted exactly (lines 352–356 at `a4519b2`):

```text
5′. **No restricted form of I.8 is proved beyond `prop_I_7`, and none may be printed as
   one.** This is unchanged from before V4 and remains true: there is no
   `prop_I_8_same_base` and no shared-base I.8 declaration anywhere in `../elements/`; the
   shared-base configuration is `prop_I_7`, which identifies the two apexes and yields no
   angle equality on its own.
```

What is false:

1. "No restricted form of I.8 is proved beyond `prop_I_7`". A restricted form is proved (§2).
2. "and none may be printed as one". As a rule, this forbids what the revised edition rightly
   prints (§3).
3. "remains true: … no shared-base I.8 declaration anywhere in `../elements/`". Four such
   declarations exist (§2). The rule was last edited at `8b0ffac` (2026-08-12), and at that commit
   `AngCBADB.angCB_ADB` (added `6a90eb1`, 2026-08-08) and `EuclidOrderI8.angCB_ADB` (added
   `3d58a26`, an ancestor of `8b0ffac`) were already present (measured by `git show 8b0ffac:…` at
   `a4519b2`). So the claim was already false when it was written.

What is literally true: no declaration is *named* `prop_I_8_same_base` (the negative control in
§4 shows that this name does not resolve, at `a4519b2`). `prop_I_7` on its own concludes `C = D`
for two apexes on one side, and no angle equality.

## 2. The correct mathematical statement

**Restricted (same-base) form of I.8.** Assume the eight classes of the canonical I.8
(`ElemPlane`, `ElemDim`, `ElemCircleRay`, `ElemCircleCircle`, `ElemSAS`, `ElemAngleArm`,
`ElemAngleCN5`, `ElemAngles`). Let `A ≠ B`, and let `C` and `D` be points off the line `AB` (neither
`A, B, C` nor `A, B, D` collinear) with `AC ≅ AD` and `BC ≅ BD`. Then

- (a) `∠ACB ≅ ∠ADB` (the apex angles), and
- (b) `∠CAB ≅ ∠DAB` (the base angles at the shared endpoint `A`).

This holds whichever sides of `AB` the points `C` and `D` lie on. When they lie on one side,
`prop_I_7` gives `C = D` and the conclusion is reflexivity. When `AB` separates them, the proof
compares the two isosceles triangles `ACD` and `BCD` (I.5) and sums or subtracts the angles
(`EuclidOrderI8.angSum_congr` / `angDiff_congr`, `EuclidOrderI8/AngleCN.lean:54,107`). Then (b) is one SAS step on top of (a). The two
triangles share their base endpoints `A` and `B`, so this is not side–side–side for two unrelated
triangles. It does not copy a triangle and it produces no point
(`elements/Elements/EuclidOrderI8/SameBase.lean:1–25`).

The canonical `prop_I_8` (`elements/Elements/BookI_08_euclid_order.lean:129`) uses both (a) and (b)
(§4). So the restricted form is proved, and it is a step of the canonical proof of I.8.

**Lean declarations** (statements as `#check` prints them at `a4519b2`):

| declaration | file:line (at `a4519b2`) | conclusion |
|---|---|---|
| `EuclidOrderI8.angCB_ADB` | `elements/Elements/EuclidOrderI8/SameBase.lean:55` | `AngCong A C B A D B` |
| `EuclidOrderI8.angCAB_DAB` | `elements/Elements/EuclidOrderI8/SameBase.lean:182` | `AngCong C A B D A B` |
| `AngCBADB.angCB_ADB` | `elements/Elements/AngCBADB.lean:28` | `AngCong A C B A D B` |
| `AngCBADB.angCAB_DAB` | `elements/Elements/AngCBADB.lean:157` | `AngCong C A B D A B` |

The first two are the canonical (Euclid-order) copies. The last two are the earlier neutral-route
copies with the same statement; the canonical `prop_I_8` does not use them (§4). All four take
the same hypotheses:

```lean
∀ {P : Type u_1} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B C D : P},
  A ≠ B → ¬Collinear A B C → ¬Collinear A B D → SegCong A C A D → SegCong B C B D → …
```

Both files are in the Book I frozen table (rows 434 and 379; sha256 `c98b8311…1b19` and
`25947499…cdaa`, equal to the working tree at `a4519b2`). This erratum changes nothing under
`elements/`.

## 3. Where the correct statement is already printed

**Page convention.** Page numbers in this erratum are given as *PDF page N (printed folio M)*: the
PDF page is the 1-based page index a PDF viewer shows, counting from the cover; the printed folio is
the number in the running head of that page.

The signed third edition prints it: revision 3e.4 (tag `edition-v2-rev-3e.4` → `513d817`, content
unchanged since 3e.3 at these lines), `elements-latex/v2/02-propositions-01-26.tex:1538–1543`
("A *restricted* form of I.8 is proved, and it is a step of the canonical proof …") and the lemma
"two triangles on one base" at `:1755–1780` (`\label{flem:i8-same-base}`). At `a4519b2` that lemma
renders as **Lemma 2.43**, on printed folio 83 of `book-i-v2.pdf` and printed folio 88 of
`elements-i-ii-v2.pdf` (the `.aux` of the 3e.4 builds; the PDF sha256 are the recorded
`cac00ea7…089e` and `559035ac…abae`). Re-measured at `78e26c5` on the 3e.4 builds in the
worktree, that is PDF page 91 (printed folio 83) of the 301-page `book-i-v2.pdf` and PDF page 94
(printed folio 88) of the 370-page `elements-i-ii-v2.pdf`. Codex graded the two printed denials
corrected (A-I08 row, as cited in §1). Only `CONVENTIONS.md` still contradicts them.

## 4. Fresh Lean measurement

At commit `a4519b2` (branch `editions/3e-acceptance-correction`), after
`cd elements && lake build Elements Elements.BookII` ("Build completed successfully (138 jobs)"),
the scratch file `evidence/ERRATA_Verify.lean` (outside `elements/`) was run with
`cd elements && lake env lean ../books/editions/3e-acceptance-correction/evidence/ERRATA_Verify.lean`.
It exits 0, and its full output is `evidence/ERRATA_Verify.out.txt`. The file reuses the closure
walk of `evidence/B1Closure.lean` (a walk over types and proof values, `allowOpaque := true`).

`#print axioms`, at `a4519b2`:

```text
'EuclidOrderI8.angCB_ADB' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclidOrderI8.angCAB_DAB' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngCBADB.angCB_ADB' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngCBADB.angCAB_DAB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So none of the four uses `sorryAx` or any axiom beyond Lean's three standard ones. The
geometric assumptions are the eight type-class hypotheses in the statement, which are named
assumption classes, not axioms.

Dependency closure, at `a4519b2`:

```text
EuclidOrderI8.angCAB_DAB uses EuclidOrderI8.angCB_ADB: true     -- positive control
EuclidOrderI8.angCAB_DAB uses Elements.prop_I_7: true           -- positive control
Elements.prop_I_8 uses EuclidOrderI8.angCB_ADB: true
Elements.prop_I_8 uses EuclidOrderI8.angCAB_DAB: true
Elements.prop_I_8 uses AngCBADB.angCB_ADB: false
Elements.prop_I_7 uses EuclidOrderI8.angCB_ADB: false           -- control: reads false
```

**Negative control.** `evidence/ERRATA_NegUnknownName.lean` is the same file plus
`#check @EuclidOrderI8.prop_I_8_same_base`. At `a4519b2` it exits 1 with
`error(lean.unknownIdentifier): Unknown identifier 'EuclidOrderI8.prop_I_8_same_base'`
(`evidence/ERRATA_NegUnknownName.out.txt`). So the read reports a missing name as an error, and
the four names above were really found. Together with the `false` closure readings, this shows
the measurement can fail.

## 5. What a corrected successor must say

An authorised successor of `elements-latex/CONVENTIONS.md` should replace rule 5′'s first sentence
with the statement of §2 and cite `EuclidOrderI8.angCB_ADB` / `angCAB_DAB`. It should keep the
rest of rule 5′: the `SSSHyp` ⟺ side-controlled angle transfer equivalence, and "never as one
direction being strictly weaker". It must not undo the printed shared-base result of §3. Until such
a successor is authorised and accepted, this erratum is the correct statement, and the source
statement is a known documentary error.
