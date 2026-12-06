module

public import Elements.BookI_07
public import Elements.BookI_18_21
public import Elements.BookI_AngTri0

@[expose] public section


/-!
# Proposition 1.8 (SSS) — reduced to Hilbert III.4, and *equivalent* to it

> "If two triangles have two sides equal to two sides, respectively, and also have the base
> equal to the base, then they will also have equal the angles encompassed by the equal
> straight-lines."

> **V4 STATUS NOTE — READ FIRST.**  Two sentences in this header are **false as of V4**,
> and are marked in place below:
>
> * "*whether transfer is derivable without Postulate 5 remains open*" — it is derivable.
>   `Elements/BookI_08_neutral.lean` proves `Elements.angleTransferNeutral :
>   AngleTransferHyp P` from the eight neutral classes, no `[ElemParallel]`, no named
>   hypothesis.
> * "*There is no `prop_I_8` in this file*" — still true of *this file*, but there is now a
>   `prop_I_8` in the development: `Elements.prop_I_8`, FULL and neutral.  It cannot live
>   here, and the reason is the import graph, not a judgement: the neutral derivation
>   consumes I.10, I.12, I.14, I.15, I.16, I.18, I.19, I.20 and I.26, so it sits at the top
>   of the Book I module DAG while this file sits near the bottom.
>
> **Everything else in this file stands, unchanged and still load-bearing.**  The
> equivalence `SSSHyp ⟺ AngleTransferHyp` is what makes the neutral derivation *usable*:
> `I8Derivation.prop_I_8_neutral` is literally `prop_I_8_of_angle_transfer` applied to the
> neutrally-proved transfer term, so this file's forward direction is a step of the V4
> proof.  The `SSSHyp` binders at the consumer sites also stay — see
> `Elements/BookI_08_neutral.lean`'s header for why deleting them is not possible, and
> `docs/NOTE-I8.md` for why it would not be desirable either.

## What this file settles

`docs/PLAN-I7-I8.md` §6 recorded the verdict *"general SSS does not follow from I.7 in this
base"*, written when only I.1–I.6 existed.  Since then `prop_I_7` landed outright, segment
transfer became a theorem, and I.23 was proved.  This file re-runs the question with all of
that available.  The outcome is sharper than either "proved" or "underivable":

**`SSSHyp` and side-controlled angle transfer (Hilbert III.4) are EQUIVALENT over this
base**:

* `sssHyp_of_angle_transfer` : `AngleTransferHyp P → SSSHyp P`  (new; no other hypothesis)
* `angleTransfer_of_sss`     : `SSSHyp P → AngleTransferHyp P`

*(Stage V4.  The converse leg used to read `SSSHyp P → EquidistOffLineHyp P →
AngleTransferHyp P`, so the equivalence was stated "modulo `EquidistOffLineHyp`"; WS-E2
discharged that hypothesis for the whole development, and the qualification is withdrawn.
The equivalence is now unqualified.)*

The forward direction is the Hilbert route (his Satz 18) carried out in this base with
`prop_I_7` doing the uniqueness step, and it is *not* circular: it consumes transfer and
nothing else.  The backward direction is Euclid's own I.22 + I.23 (`prop_I_23_two_sided`),
which consumes SSS at exactly the step Euclid cites I.8.

So the residual debt of the fourteen `SSSHyp` sites is now **one named principle**, and that
principle is an axiom of Hilbert's system (III.4), not a proposition Euclid proves
independently — Euclid derives it at I.23 *from I.8*.  The choice-point PLAN §6.2 identified
is therefore real, and this file is where it is isolated: no chain of the base's principles
was found that produces `AngCong` between angles at *different vertices* except through
transfer, and the enumeration of inter-figure seeds in PLAN §6.2 (SAS needs an `AngCong`
input; `supplements_cong` likewise; I.5 is intra-figure; Post. 4 needs perpendicular feet,
whose construction `prop_I_11`/`prop_I_12` is itself conditional on `SSSHyp`) survives
review at this stage.

That search was conducted over the *neutral* fragment, and its scope should be read that
way.  `BookI_transfer.lean` (stage E33) derives `AngleTransferHyp` outright by admitting
Postulate 5 — `angleTransfer_side_controlled`, whence `prop_I_8_parallel` and
`sssHyp_parallel` — on a route this file did not consider, using an *erected* perpendicular
(`exists_perp`, unconditional, no `SSSHyp`) rather than a dropped one, so that Post. 4 does
become a usable cross-figure seed.  Nothing below changes: the `SSSHyp` binders stay, and
~~whether transfer is derivable *without* Postulate 5 remains open.~~  **[V4: it is —
`Elements.angleTransferNeutral`.  The clause just before the strike-through located the
question correctly: E33 used an *erected* perpendicular; the neutral route uses a
*dropped* one, which always exists (`I8Derivation.prop_I_12'`).  See the status note at the
top of this file.]**

## Status disclosure

There is **no `prop_I_8`** in this file.  Everything here carries a suffix and is therefore
PARTIAL in the sense of the naming rule: `sssHyp_of_angle_transfer` is I.8 *conditionally*,
and it does not discharge the fourteen `SSSHyp` parameters — it replaces the debt by a
strictly better-understood one.  **[V4: the debt is now paid.  `Elements.prop_I_8`
(`Elements/BookI_08_neutral.lean`) is FULL and neutral, and `Elements.sssHyp_neutral`
discharges every `SSSHyp` parameter in the development.  This file keeps its `_of_*`
suffixes because what it states really is conditional — that is the point of the
equivalence — and the unqualified name is taken by the theorem that is not.]**

No axiom is added; `AngleTransferHyp` is a named
hypothesis in the sense of `SSSHyp`, living in a plain `abbrev`, and every theorem that
consumes it says so in its signature.
-/

universe u

namespace Elements

variable {P : Type u} [ElemPlane P]

/-! ## The named hypothesis: side-controlled angle transfer (Hilbert III.4, existence) -/

/--
**Angle transfer with side control — a named hypothesis (Hilbert III.4, existence half).**

> Given a genuine angle `∠DCE`, a ray `A→R`, and a point `Q` off the line `AR`, there is a
> point `G` on `Q`'s side of that line with `∠RAG ≅ ∠DCE`.

Three remarks on the exact shape, each of which matters below.

* **The arm is the given ray point `R` itself**, not some `F` cut off along it as in
  `prop_I_23`; arm-invariance (`ElemAngleArm.arm`) moves freely between the two readings, and
  this form is the one the SSS proof consumes.
* **Side control is included** and is exactly what Euclid's own I.23 declines to assert
  ("no side control", `prop_I_23`'s doc-comment).  It is *not* an extra strength smuggled in:
  `prop_I_23_two_sided` shows (CC) already delivers both copies at once, so on this base
  side control is free once transfer is had at all.
* **Uniqueness is NOT assumed.**  Hilbert's III.4 asserts it; the proof below does not need
  it, because `prop_I_7` supplies the uniqueness that Euclid's superposition was standing in
  for.  This is the one place where I.7 earns its keep.

Stating the side clause with `∀ l`, rather than naming the line, keeps `line_unique`
bookkeeping out of the statement — the same convention as `InteriorAngle`.
-/
abbrev AngleTransferHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {A R Q C D E : P}, A ≠ R → ¬ Collinear D C E → ¬ Collinear A R Q →
    ∃ G : P, ¬ Collinear A R G ∧ AngCong D C E R A G ∧
      ∀ l : Line P, On A l → On R l → SameSide l G Q

/-! ## §1  Transfer ⟹ SSS -/

/--
AUXILIARY.  A non-origin point of the ray `A→G` is off any line through `A` that misses `G`.

Diagram-reading of the kind Euclid never remarks: the cut-off point stays off the base line.
-/
theorem not_on_of_onRay_of_not_on {A G X : P} {l : Line P}
    (hray : OnRay A G X) (hXA : X ≠ A) (hAl : On A l) (hGl : ¬ On G l) : ¬ On X l := by
  intro hXl
  rcases hray with rfl | rfl | hb | hb
  · exact hXA rfl
  · exact hGl hXl
  · exact hGl (on₃_of_btw hb hAl hXl)
  · exact hGl (onMid_of_btw hb hAl hXl)

/--
**Prop. 1.8 (SSS) from angle transfer — the Hilbert route, PARTIAL (conditional).**

Given the three side congruences, transfer `∠EDF` to the ray `A→B` **on `C`'s side**, cut off
along the transferred arm a segment equal to `DF` — call its far end `C'` — and observe:

1. `∠BAC' ≅ ∠EDF` by construction and arm-invariance, so `SAS` on `ABC' ↔ DEF` gives
   `BC' ≅ EF`  [Prop. 1.4];
2. hence `AC' ≅ AC` and `BC' ≅ BC`, both by C.N. 1 through the given congruences;
3. `C'` and `C` are on the same side of `AB` — `C'` inherits `C`'s side from `G` along the
   ray — so `C' = C`  [**Prop. 1.7**];
4. and the conclusion is (1) with `C'` rewritten to `C`.

Step 3 is precisely the step Euclid performs by superposition ("`A` must land on `D`, for
otherwise two lines equal to `BA`, `CA` would stand on `EF` at a second point on the same
side"), and `prop_I_7` is precisely what he cites there.  What superposition *also* gave him
— the existence of the applied figure, and that applying it preserves the apex angle — is
what `AngleTransferHyp` supplies here.  No motion, no metric, no coordinates.

Consumes: `AngleTransferHyp` and the class list of `prop_I_7` (so, inter alia, the
strengthened `ElemAngleCN5`).  **Not** `[ElemParallel]`: Post. 5 is untouched.
-/
theorem prop_I_8_of_angle_transfer [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P]
    (xfer : AngleTransferHyp P) {A B C D E F : P}
    (hABC : ¬ Collinear A B C) (hDEF : ¬ Collinear D E F)
    (hAB : SegCong A B D E) (hAC : SegCong A C D F) (hBC : SegCong B C E F) :
    AngCong B A C E D F := by
  have hAneB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hEDF : ¬ Collinear E D F := fun ⟨m, h₁, h₂, h₃⟩ => hDEF ⟨m, h₂, h₁, h₃⟩
  have hDF : D ≠ F := ne₁₃_of_not_collinear hDEF
  -- the transferred angle, on `C`'s side of `AB`  [Hilbert III.4]
  obtain ⟨G, hABG, hang, hside⟩ := xfer hAneB hEDF hABC
  have hAneG : A ≠ G := ne₁₃_of_not_collinear hABG
  -- cut off `AC' ≅ DF` along the transferred arm  [Prop. 1.3 — `segment_transfer`]
  obtain ⟨C', hC'ray, hC'A, hAC'⟩ := segment_transfer (P := P) hAneG hDF
  obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAneB
  have hGl : ¬ On G l := fun h => hABG ⟨l, hAl, hBl, h⟩
  have hCl : ¬ On C l := fun h => hABC ⟨l, hAl, hBl, h⟩
  have hC'l : ¬ On C' l := not_on_of_onRay_of_not_on hC'ray hC'A hAl hGl
  have hnABC' : ¬ Collinear A B C' := not_collinear_of_off_line hAneB hAl hBl hC'l
  -- (1) the angle at `A` of the constructed triangle is the given angle at `D`
  have harm : AngCong G A B C' A B := ElemAngleArm.arm hC'ray hC'A
  have hBAG : AngCong B A G B A C' :=
    angCong_trans' (ElemPlane.angCong_rev B A G)
      (angCong_trans' harm (ElemPlane.angCong_rev C' A B))
  have hangC' : AngCong B A C' E D F := angCong_symm (angCong_trans' hang hBAG)
  -- (2) SAS on `ABC' ↔ DEF`  [Prop. 1.4]
  obtain ⟨hBC', -, -⟩ := ElemSAS.sas hnABC' hDEF hAB hAC' hangC'
  -- (3) `C'` and `C` are equidistant from both ends of `AB`, and on one side of it
  have hAeq : SegCong A C' A C := segCong_trans' hAC' (segCong_symm hAC)
  have hBeq : SegCong B C' B C := segCong_trans' hBC' (segCong_symm hBC)
  have hss : SameSide l C' C :=
    sameSide_trans (sameSide_of_onRay hAl hC'ray hC'A hGl hC'l) (hside l hAl hBl)
  -- (4) Prop. 1.7 collapses the two apexes, and (1) is the conclusion
  have : C' = C := prop_I_7 hAneB hAl hBl hss hAeq hBeq
  exact this ▸ hangC'

/-- **`SSSHyp` is discharged by angle transfer.**  The packaged form of
`prop_I_8_of_angle_transfer`, in the exact shape the fourteen consumers of `SSSHyp` take it. -/
theorem sssHyp_of_angle_transfer [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P]
    (xfer : AngleTransferHyp P) : SSSHyp P :=
  fun hABC hDEF hAB hAC hBC => prop_I_8_of_angle_transfer xfer hABC hDEF hAB hAC hBC

/-! ## §2  SSS ⟹ transfer (the converse — so the two are equivalent) -/

/--
**Angle transfer from SSS — Euclid's own I.22/I.23, with the side clause kept.**

`prop_I_23_two_sided` already builds the two copies of the given angle, one on each side of
the ray's line; `ElemPlane.two_sides` picks the one on `Q`'s side, and arm-invariance moves
the arm point from the cut-off `F` back to the given `R`.

Consumes `SSSHyp` (Euclid cites I.8 at exactly this step).  It also consumed
`EquidistOffLineHyp` — only to discharge I.20, which certifies that the two circles of I.22
cut one another — until stage V4's WS-E2 discharged that hypothesis in place.
-/
theorem angleTransfer_of_sss [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P]
    : AngleTransferHyp P := by
  intro A R Q C D E hAR hnc hARQ
  obtain ⟨F, G, G', hFray, hAF, hAFG, hAFG', hG, hG', hsep⟩ :=
    prop_I_23_two_sided hAR hnc
  obtain ⟨l, hAl, hRl⟩ := ElemPlane.post_1 hAR
  have hFl : On F l := on_of_onRay hFray hAR hAl hRl
  have hQl : ¬ On Q l := fun h => hARQ ⟨l, hAl, hRl, h⟩
  obtain ⟨hGl, hG'l, hX⟩ := hsep l hAl hFl
  -- pick the copy on `Q`'s side  [plane separation]
  have hpick : ∃ H : P, AngCong D C E F A H ∧ ¬ On H l ∧ SameSide l H Q := by
    rcases sameSide_or_sep hGl hQl with hs | hs
    · exact ⟨G, hG, hGl, hs⟩
    · refine ⟨G', hG', hG'l, hG'l, hQl, ?_⟩
      exact ElemPlane.two_sides hGl hG'l hQl hX hs.2.2
  obtain ⟨H, hH, hHl, hHQ⟩ := hpick
  refine ⟨H, not_collinear_of_off_line hAR hAl hRl hHl, ?_, ?_⟩
  · exact angCong_trans' hH (angCong_symm (ElemAngleArm.arm hFray (Ne.symm' hAF)))
  · intro l' hAl' hRl'
    rw [ElemPlane.line_unique hAR hAl' hRl' hAl hRl]
    exact hHQ

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else.  Note that `AngleTransferHyp` is a *hypothesis*, so it cannot appear here —
it appears in the signatures above, which is the point. -/

/--
info: 'Elements.prop_I_8_of_angle_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_8_of_angle_transfer

/-- info: 'Elements.sssHyp_of_angle_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sssHyp_of_angle_transfer

/-- info: 'Elements.angleTransfer_of_sss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angleTransfer_of_sss

end Elements
