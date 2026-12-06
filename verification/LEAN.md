# Lean preservation and verification

The current `formalization/lean435` subtree reproduces upstream Git tree `4087a7f769796cfac92c8b140067e32c9d4e306b`, including all 136 Lean files, supporting documents, the Apache license, Lake files and toolchain. The [file register](../provenance/SOURCE_FILES.tsv) records each imported byte sequence. Both the current package and frozen 4.31 proof packages have empty Lake dependency lists.

| Locally executed check in disposable copies | Result |
|---|---|
| Metric proof library on 4.31 | Build passed (12 jobs). Original AxiomScan, Fields and Sweep metaprograms compiled and executed. |
| Frozen 4.31 and accepted 4.35 proof libraries | Both roots built (138 jobs). Versions 4.31.0 and 4.35.0, compiler commits 68218e876d2a38b1985b8590fff244a83c321783 and eb6cafb7290e8bd5f2937522d8d804f58f02bafc. |
| Source and order scans under each compiler | Books I and II passed the partitioned scans. All 62 canonicals resolved, with zero forward canonical pairs. Both combined scans walked 136 modules, 2,813 occurrences on 4.31 and 2,824 on 4.35. No reachable sorryAx, unapproved project axioms, unsafe, partial or opaque declarations were reported by SourceScan. |
| Native exports | Canonical JSON digests matched the original audit on all 3,528 historical and 3,533 current records. The latter include 2,816 project declarations and 717 external records. The exporter includes types, logical axioms, body or proof dependency information and flags. |
| Transport evidence | Same certificate compiled under each compiler. Both emitted the accepted 200-constant twin digest d6f94dc0f7bfa8e3862d26af464cac9ba42882fdea7a826f64f02ff2c2619397. The wrong-OddBy control failed under both compilers. |
| Original adjudication regressions | A disposable copy of the archived adjudication reproduced its positive control, rejection of nine original mutations and six additional failure controls. The five defective historical core classifications remain visible. [Original outcomes](../provenance/evidence/regression-results.json) |
| Historical models | The metric and metric-free aggregate models built on Lean 4.31 using all nine verified public dependency revisions. All three additional Book II targets passed explicitly, covering the four Book II model modules (2,552 jobs including dependencies). |

The normalised export digest is `64d7c75aff96352d36b1efc8a4baff628cca8f5b8fa81e26f387e8638bbc2e38` on 4.31 and `031c48e65915f7a1748a8a6df5e9e14fb6b6d6bbc1b9a70834357f57ddb92545` on 4.35. Non-comment source bytes were previously compared through both documentary revisions. The modern export matches the accepted baseline across every exported field.

Geometric primitives, named hypotheses and typeclass binders remain premises of the mathematics. The allowed logical primitives in the scan are propext, Classical.choice and Quot.sound. Lean emitted linter warnings in the accepted sources. The separate historical Comparator runs concerned submission packaging; this distribution repeats the proof-library and model checks. [Audit qualifications](../provenance/AUDITS.md)
