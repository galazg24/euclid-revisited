# Source history and acceptance

The distribution starts a new Git history. The complete development histories, review correspondence and receipts remain in the private archives. The [source inventory](SOURCE_MANIFEST.tsv) identifies the upstream repositories and trees. The [file register](SOURCE_FILES.tsv) maps distributed paths to Git blobs and SHA-256 digests. A path with `!` identifies a member of a tar archive held in the specified commit. For such a member, the blob ID is calculated from its exact bytes. The release manifest also covers distribution documentation and tools.

## Formal sources

Track 1 formalised a selection from *Mathematik für meinen kleinen Bruder* using metric primitives. Track 2 developed relational geometry for Books I and II. Its Book I candidate was `3b81a99356eee924f3ebb22d5593fc741c65557d` (handoff `5054ad3c0f0f4ed0737c452bf56ca23469fd584e`). The Book II candidate was `2cb87d0ba9119c096f80837583367b42b26da749` (closure `0fc2c8ea319f395597c48d6b9dc775210af2a06f`). The combined freeze `acf1947c861f851e28163c02dd9816d550d233e3` preserves the Book I source and agrees with the Book II candidate’s proof package.

The independent port audit compares that freeze with standalone source `4f2b02cba83ca0bde005499212121168989901d0`. The port uses Lean modules, four deprecated-name replacements, two Prop-valued declarations changed from definitions to theorems, and a change to the canonical-declaration tooling. The original [transformation register](../formalization/lean435/TRANSFORMS.md) documents the mechanical work. Review and adjudication at `7e4b2b6d7acd1b296305e50d4f2e4d8c3d48d059`, owner follow-up at `560d1b5ff4075d642b75d312c0c8fb6b7166a07f`, and handoff `4cdef975a28dbe9a36fc54f456ad51cd48c6e866` record the scope and qualifications. The handoff’s name alone establishes neither a signature nor approval for publication.

Six comment corrections at `a2d258797a4764b2c84c1e91f20ed1e9235a1efa` and two refinements at `9b8371fb0c0f976fae4ec5acd00122e744ad2772` produced the accepted 4.35 source. The exact bundle has SHA-256 `b09764ab9037d938d925ca18b5dd7c9cd06bdf37a184fb85235b708f53c3bf53`. Handoff `9897079d326703fc73ca9bd78c057637a51e67e9` and receipt `2010748153a24250d179f95ff29029b52468dad5` record byte preservation outside comments, builds and declaration comparisons. Fabian’s review with Claude at `1a916db707e23e72901171229acee8dacdf2a6da` accepts those eight comments with four non-gating observations. Joint acceptance is recorded at `304d40e02823c8b9f895221b78a12d5812b5b46b` and corroborated by its second-clone receipt `e6878e03911f7690e78133e860ad8184e2ca1541`. This is documentary acceptance. The separately signed edition cites the original port.

## From forensic review to the signed edition

First-edition sources were recorded at `29273c6a26e9feb543272fe1c44f04b811bd3678`. The second edition’s source was `2082cc5525ae28504b7247a1c2e3179792b6c713`, with release tags pointing to `f362c669acc46b7c96cfeee2ecb6661c8c63bb64`. Independent back-translation reviews compared the exposition against actual formal statements and proof dependencies. The October forensic reconciliation reproduced the 62 root counts and distinguished missing explanations from valid compression. Among the findings were the restricted shared-base argument at I.8, the dissection at I.43, the construction units at I.45, and the regrouping bridge at II.12–13. At I.47 some local steps were judged acceptable compression. These findings refer to the earlier editions. Closure of an inventory of statements had been insufficient to establish complete exposition.

The third-edition revisions addressed these discrepancies. Signed revision 3e.5, tag object `f4d9b5044110fefcff423944b420039bb7a52edb` at `3946dab23eac8c21bf348c70d626693458d3c722`, supplied the precursor to Edition 4.0. Edition 4.0 corrected the descriptor of `toNonAdjacentVertices` to “theorem”. Its November 6 closure `5319b33714770dca999623aa8b51a051129949b8` and receipt `6948582343b64a2ae1d6b4a84c0d8116fb0aa65b` precede the final corrected text.

| Edition 4.0 stage | Source | Receipt or evidence |
|---|---|---|
| Ten documentary changes concerning angle and measurement exposition | `0c2e5383d5a25c1d1a55d49eec43257db61d632c` | `07b672661885dec3297d1bd0d6ab7928cdce29e5` |
| Fifteen exposition changes, including withdrawal of the unsupported converse linking I.32 to Postulate 5 | `2dfadc55a34bb8358a83a05f81a50b63d58f3245` | `4715100a6a7aabdd21b14b7f084fce83b990582d` |
| I.48 cross-reference correction and final PDFs | `47aafc494da165621ec4a6a9d995e6d747f33d40` | `ebe298cb5c565a0ecd45ed18986bce8aa967fbce` (private verification), `797f99eb8ea5aba615e20bed0dd7802d0b03dd79` (Fabian’s documentary approval) |

Fernando’s November 6 documentary acceptance accompanies the joint-acceptance archive at `67aa8e1d5b414274bb0072609870ba18532d8f2b`. It predates these final edits. Fernando subsequently confirmed both authors’ scholarly closure in the November 23 distribution instruction. Fabian’s later SSH signature explicitly approves the ten, fifteen and final I.48 corrections, the edition label and the PDF digests. The original [signed tag content](signature/release.tag) and [historically enrolled public key](signature/allowed-signers) allow independent verification. The key matches the earlier signer-file blob `547480d93ee6014ad3cd15b51dabad7ed6a063cb`. No cryptographic signature from Fernando on the final trees is asserted. Neither the historical tag nor either author’s source acceptance approves the new repository for publication.

## Edition 4.1

Edition 4.1 carries the Fitzpatrick acknowledgement and scoped licence on the title pages. The [edition dossier](edition-4.1/README.md) records the verified relationship to Edition 4.0. The distributed TeX directory contains the complete effective source set for Edition 4.1.

The four file-register entries marked “this distribution” identify the corrected title input and its three PDF outputs directly by blob and SHA-256. [Final title-page verification](edition-4.1/FINAL_TITLE_PAGES.md)
