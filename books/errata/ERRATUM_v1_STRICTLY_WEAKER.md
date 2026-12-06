# Erratum candidate v1 — circle–ray transfer

**UNSIGNED CANDIDATE — pending Fernando and Fabian's exact-content acceptance and subsequent owner signature.** Identifier: `3e.5-ERR-v1-CIRCLE-RAY`. This is prepared under the authorised 3e.5 correction request, not an issued owner-signed erratum. Signature, when authorised: `ERRATUM_v1_STRICTLY_WEAKER.md.sig`, namespace `euclid-erratum`, the unchanged edition-owner key. No acceptance or signature is represented as having occurred.

Affected historical edition: `edition-books-i-ii-v1`, tag object `080a98a669c1fd3c55db1dcf5d8d3b4d227a4f6f`, commit `29273c6a26e9feb543272fe1c44f04b811bd3678`. The historical release, source and PDF bytes remain unchanged; this erratum does not classify them as corrected.

## Locations and claims

Source: `elements-latex/01-axioms.tex`, blob `582a79c651bcf01ad2acf705a509cc2b5491c7ad` at that commit. The phrase “strictly weaker” occurs on source lines 65, 217, 794, 1541, 1856. Three of these lines carry the erroneous circle–ray claims C1–C3 defined below: line 65 (C1, Remark 1.2), line 217 (C2, the `ElemCircleRay` class description) and line 1541 (C3, the circle–ray axiom discussion). The other two are not circle–ray claims, and this erratum does not concern them: line 794 is the disclosure under C.N. 2 for segments (`fax:cn2-seg`), “strictly weaker than a metric additivity law”; line 1856, in the remark on I.8 proved in Euclid order (`frem:i8-euclid-order`), says that the internal angle copy “must not be described as ‘strictly weaker’ than side–side–side”, which denies strict weakness rather than claiming it. In v1 and v2 the circle–ray axiom is **Axiom 1.41**; in 3e.4 it is **Axiom 1.43**. These numbers must not be conflated.

| Historical PDF | C1 physical / printed | C2 physical / printed | C3 physical / printed | SHA-256 |
|---|---|---|---|---|
| book-i.pdf | 10 / 2 | 13 / 5 | 35 / 27 | `3bcd1abd9e280b2e1015189c067849e77667888b7f918490fafa40ea448d6aee` |
| books-i-ii.pdf | 13 / 7 | 16 / 10 | 38 / 32 | `024fe8dcfc98c849f7a037ca7fbb26f8cf8ba540f2814a954afee8ed5b56cf8d` |

These locations were read from the retained PDF bytes identified above, not inferred from the 374-page R2 assembled volume. Book II is unaffected.

The claims are: (C1) “What is assumed instead is the strictly weaker Axiom [1.41 or 1.43]: a circle meets every ray from its own centre”; (C2) the shared-endpoint transfer is “strictly weaker than Hilbert III.1, and the whole of the continuity that I.1–I.3 need”; (C3) it is “the strictly weaker statement to which this development reduces the usual transfer axiom”. The bracketed number in C1 is edition-specific as stated above; exact TeX is retained in `evidence/HISTORICAL_CLAIM_SOURCES/`.

## Nature of the error and corrected interpretation

A proper restriction of an axiom's formulation need not have lower deductive strength relative to a background theory. Over the plane, dimension and circle–circle axioms used here, the restricted and general nonzero existence principles are equivalent. The reduction is of primitive assumptions, not deductive strength. I.1–I.3 also use circle–circle continuity, so C2's exclusive continuity claim is independently false.

The axiom and theorem numbers in the following argument are those of 3e.4/3e.5; historical circle–ray numbering is listed above.

Let R be nonzero same-centre circle–ray transfer and S general nonzero segment-transfer existence on a nontrivial ray. Put T = ElemPlane + ElemDim + ElemCircleCircle. Then T proves R iff S.

S implies R by setting A = O, B = X, C = O and D = T (here the last T denotes the radius endpoint). Conversely, under T and R, given A ≠ B and C ≠ D, Proposition I.2 constructs E ≠ A with AE congruent to CD. Apply Axiom 1.43 to the circle centred at A through E and the ray A→B. It gives X ≠ A on that ray with AX congruent to AE. Common Notion 1 gives AX congruent to CD. This is Theorem 2.25, `segment_transfer`. Theorem 2.26, `segment_transfer_unique`, establishes uniqueness separately.

The proof uses circle–circle continuity through I.1. Its use in this proof does not establish that it is logically necessary. Whether ElemPlane + ElemDim + R proves S remains unresolved and is not investigated in this revision.

## Correcting authority and evidence

The proposed correcting edition is revision 3e.5, corrections `3e.5-C1`, `3e.5-C2`, `3e.5-C3`, in `elements-latex/v2/01-axioms.tex`. It remains pending joint acceptance; it is not yet an authoritative signed release. Its exact wording and comparison are in the root `3E5_CIRCLE_RAY_CORRECTION_REPORT.md` and `books/editions/3e5-circle-ray-correction/CORRECTIONS.json`. Independent evidence: C1 assessment at `a0a35ae13bb5f2221420ac72cdd863c4ecaa78dc`, blob `f4e5c18a7ad04722af1df1772ccaa1903567ae46`, retained unchanged in the candidate evidence. The future signed 3e.5 tag must identify the exact accepted descendant; no tag is created by this task.
