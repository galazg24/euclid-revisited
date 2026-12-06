# Documentary erratum candidate — obsolete circle–ray strength descriptions

**UNSIGNED CANDIDATE; final joint author acceptance and owner signature pending.** Identifier `3e.5-ERR-DOC-CIRCLE-RAY`. Future detached signature namespace: `euclid-erratum`. The frozen documents below remain unchanged and are not classified as corrected by this erratum.

At `336b820c571358f9dc7827c9577af9ae89cbffce`, the sources are:

| historical source | location | Git blob |
|---|---|---|
| `elements/Elements/Axioms.lean` | 65–66, module documentation (“No segment-transfer axiom”), the sentence C1 transcribes | `2c57f5cb4979aa07bd62993606af432fc9145d9d` |
| `elements/Elements/Axioms.lean` | 884–886, ElemCircleRay documentation | `2c57f5cb4979aa07bd62993606af432fc9145d9d` |
| `elements/Elements/BookI.lean` | 237, documentation preceding segment_transfer | `8c39e3ecb5bcb4ca3c119b2de361a4f7bc14048b` |
| `workflow/08-foundation-design.md` | 487 (§5.2); 557, 623–626, 736, 743 (§6) | `9c9872db943dfd8e5f8c40fe3edf3f9bfc01f268` |
| `elements/DESIGN.md` | 33 and 40, §0 scorecard: (CR) row “strictly weaker”, and “Net: strictly weaker” | `433139fbd183290d05b338c72a69d071fe825110` |
| `docs/definition-fidelity-register/REGISTER.tsv` | 40, `ElemCircleRay.circle_ray` justification: “the strictly weaker statement to which this track reduces Hilbert III.1” | `2ab0526c9ad51a5f4f3784a56992ef437611162d` |

All five files are in the Book I frozen table (`handoff/book-ii-repair-v2/book_i_freeze/book_i_frozen_surface.tsv`) and have the same blobs at this candidate. They can be cited, not edited.

The audit evidence of `f6c044f8` retains verbatim copies of `elements/Elements/Axioms.lean` and of the v1 and v2 edition sources `01-axioms.tex`; it holds no copy of the other files in the table above. These copies carry the same claims and are covered, as copies, by this erratum and by the v1 and v2 errata. `audit/books-i-ii-v2-repair-audit/evidence/anchors/candidate/elements/Elements/Axioms.lean` has blob `2c57f5cb4979aa07bd62993606af432fc9145d9d` (lines 66 and 885). `…/evidence/fragments/01-axioms.baseline.tex` has blob `582a79c651bcf01ad2acf705a509cc2b5491c7ad`, which is the v1 source. `…/evidence/fragments/01-axioms.candidate.tex` and `…/evidence/anchors/candidate/elements-latex/v2/01-axioms.tex` have blob `5776aad762d7e4ddb6ade34467b11cd0dfe8679b`, which is the v2 source. The text extractions `…/evidence/pdf/{book-i,books-i-ii,book-i-v2,books-i-ii-v2}/text.txt` are of PDFs the auditor rebuilt at the audited commit `a79b03c677226da664fc30ea19da7fa81a2c50bb` from its v1 source (blob `582a79c651bcf01ad2acf705a509cc2b5491c7ad`) and its v2 source (blob `5776aad762d7e4ddb6ade34467b11cd0dfe8679b`). Their hashes (`…/evidence/pdf/summary.json`) differ from those of the v1 and v2 PDFs cited in the v1 and v2 errata (`audit/books-i-ii-v2-repair-audit/AUDIT_REPORT.md`: “Historical PDF hashes did not reproduce”), and they carry the same sentences C1–C3.

The phrase “strictly weaker” described a proper restriction of the axiom's formulation (the same-endpoint instance), not a proved non-implication over the relevant background. The foundation-design text and `elements/DESIGN.md` §0 also compared the superseded metric track and the new synthetic track; that historical design comparison is not a proof of strict logical weakness. The later construction proves general transfer from the restricted operation plus the remaining background axioms.

Let R be nonzero same-centre circle–ray transfer and S general nonzero segment-transfer existence on a nontrivial ray. Put T = ElemPlane + ElemDim + ElemCircleCircle. Then T proves R iff S.

S implies R by setting A = O, B = X, C = O and D = T (here the last T denotes the radius endpoint). Conversely, under T and R, given A ≠ B and C ≠ D, Proposition I.2 constructs E ≠ A with AE congruent to CD. Apply Axiom 1.43 to the circle centred at A through E and the ray A→B. It gives X ≠ A on that ray with AX congruent to AE. Common Notion 1 gives AX congruent to CD. This is Theorem 2.25, `segment_transfer`. Theorem 2.26, `segment_transfer_unique`, establishes uniqueness separately.

The proof uses circle–circle continuity through I.1. Its use in this proof does not establish that it is logically necessary. Whether ElemPlane + ElemDim + R proves S remains unresolved and is not investigated in this revision.

Independent source tracing: C1 assessment §§3.4 and 6 at `a0a35ae13bb5f2221420ac72cdd863c4ecaa78dc`, blob `f4e5c18a7ad04722af1df1772ccaa1903567ae46`. The assessment was read, not reconstructed from the corrupted email. Its original review is retained unchanged with the assessment's corrected page references taking precedence.

**Future-generation instruction:** consult this erratum and `3E5_CIRCLE_RAY_CORRECTION_REPORT.md` before using the frozen `ElemCircleRay`/`segment_transfer` doc-comments, the `Axioms.lean` module documentation, foundation-design §§5.2 and 6, `elements/DESIGN.md` §0 or the fidelity-register row to generate prose. Use the qualified equivalence interpretation in `3e.5-C1–C3`; do not re-import the unqualified “strictly weaker” or exclusive-continuity claim. No Lean documentation edit is authorised by this erratum.
