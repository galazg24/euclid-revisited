# Reading the formalisation

For source quotations in the Lean modules, see the [translator credit](../THIRD_PARTY_RIGHTS.md) and [passage concordance](../provenance/quotation/FITZPATRICK_CONCORDANCE.tsv).

For the current text, use [the Lean 4.35 proof library](../formalization/lean435). Its default Lake target builds both roots. Book I is organised into groups of propositions and supporting arguments. Book II has individual PII modules, supported by the vocabulary of rectangles, dissection and area. The [62-row index](../provenance/evidence/canon62.tsv) gives the precise declaration to inspect. The type records its premises. A class binder is a geometric assumption, even when Lean’s logical-axiom report lists only core axioms.

For example, run this from the package directory after building.

```sh
printf 'import Elements\nimport Elements.BookII\n#check Elements.prop_I_1\n#print axioms Elements.prop_I_1\n' | lake env lean --stdin
```

| Development | Mathematical role | Build from the linked directory |
|---|---|---|
| [Track 1, Lean 4.31](../formalization/lean431/lean) | Independent development from Fabian Januszewski’s German textbook, with distance and angle measure. Covers selected Book I material. | `lake build` |
| [Track 2, Lean 4.31](../formalization/lean431/elements) | Frozen metric-free Books I and II. Both roots are necessary. | `lake build Elements Elements.BookII` |
| [Track 2, Lean 4.35](../formalization/lean435) | Accepted module-system port with the final eight documentary changes. | `lake build` |
| [Track 1 model](../formalization/lean431/model) and [track 2 model](../formalization/lean431/elements-model) | Historical complex-plane witnesses, including Book II model files. Each model uses its neighbouring proof package. Track 2 includes the recorded frozen subset of track 1’s plane development. | `lake build` in each model directory |

Install the matching compiler through Elan with `elan toolchain install leanprover/lean4:v4.35.0` or `elan toolchain install leanprover/lean4:v4.31.0`. Lake selects it from the individual package. Preserve the directory relationships. The models pin Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Their lockfiles identify every transitive Git dependency. The proof libraries have no external packages. The separate model packages remain on 4.31 and fall outside the 4.35 equivalence claim.

The [original port overlay](../provenance/original-port) contains the four files that differ between the audited port and the comment-corrected successor. To reproduce the original package, copy `formalization/lean435` into an empty directory, then copy the contents of the overlay over that copy. In an empty Git index the resulting tree is `063ece29ad141d56eadd82e34ca95c4bfc3826cc`. The port’s README and transformation register describe its original generation. Later comment revisions are recorded in the [source history](../provenance/README.md).

The books cite Lean declarations but use mathematical descriptions, sometimes grouping several lemmas. The [fidelity ledgers](../provenance/evidence) distinguish the proposition in the text, its formal statement and the reasons for reformulating it.
