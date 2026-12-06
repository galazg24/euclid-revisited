module

public import Elements.BookI_09_12
public import Elements.BookI_13_15

@[expose] public section


/-!
# Book I, Propositions 12, 22, 23 — the perpendicular from a point, the triangle from
three straight-lines, and **angle transfer**

Stage E9.  Three constructions that all reduce to one geometric fact — *two circles whose
radii and the distance between whose centres satisfy the three triangle inequalities cut one
another* — and to Prop. 1.8 (SSS), which is still pending in this repository and is
threaded through as the named hypothesis `SSSHyp` of `Elements/BookI_09_12.lean`.

* `prop_I_12` — to drop a perpendicular to a given infinite straight-line from a point not
  on it.  Omitted at stage E5 (`docs/REPORT-E5.md` §6) because Euclid's own construction
  needs *line–circle* continuity, which this base deliberately lacks.  **A different
  construction is used here** and disclosed in the theorem's doc-comment; it needs only
  (CR) and (CC).
* `prop_I_22` — to construct a triangle from three given straight-lines, any two of which
  together exceed the third.
* `prop_I_23` — **to construct, at a given point of a given straight-line, an angle equal to
  a given angle.  This is angle transfer (Hilbert III.4), and it is here a THEOREM.**

## The headline: angle transfer is not assumed here, it is proved

`docs/REPORT-E2.md` declined to assume angle transfer, on the ground that Euclid proves it
at I.23 — exactly as segment transfer was not assumed, because Euclid proves it at I.2/I.3
and this track recovers it as `segment_transfer`.  `prop_I_23` below discharges that debt:
the right-hand substitution rule for `AngLt` that `ElemAngleCN5`'s doc-comment records as
"unassumed and underivable" is unassumed still, and angle transfer is a theorem of

    ElemPlane + ElemDim + ElemCircleRay + ElemCircleCircle  +  SSS  +  Prop. 1.20,

the last two as *named hypotheses*, not fields.  No `axiom` command; no field added to
`Elements/Axioms.lean`.

## The two named hypotheses (lesson-L5 protocol)

* **`SSSHyp`** — Prop. 1.8, imported from `Elements/BookI_09_12.lean`.  Still pending;
  `docs/PLAN-I7-I8.md` §6 records that I.8 is underivable in this base, so it stays a
  hypothesis until a stage decides how to close it.  Consumed by I.12 and I.23.
* **`TriIneqHyp`** — Prop. 1.20, the triangle inequality, in the metric-free rendering
  `SumSegGt` defined below.  Consumed by I.12 and I.23 (I.22 takes the three inequalities
  as hypotheses about its three given straight-lines, exactly as Euclid does).  A stage
  that proves I.20 discharges it — **subject to the reconciliation note below.**
  [STAGE-V6 NOTE (WS-B2): discharged in place by `triIneqHyp_order`, from the Euclid-order
  side-sum witness `EuclidOrderI8.sumSegGt_of_triangle`, *not* through I.20 — see the
  witness's doc-comment for why the reconciliation note's one-line route was not usable.
  The `tri` parameters are gone from every signature; this header's stage-E9 narration is
  otherwise left as the provenance record.]

## How "two taken together exceed the third" is rendered, with no segment addition

There is no segment addition in this base and no magnitude for a sum to be.  The rendering
here is Euclid's own picture of a sum — *two straight-lines laid end to end* — turned into a
relation:

    SumSegGt a₁a₂ b₁b₂ c₁c₂  :=  ∃ X Y Z, Btw X Y Z ∧ XY ≅ a₁a₂ ∧ YZ ≅ b₁b₂ ∧ SegLt c₁c₂ XZ

"there is a straight-line `XZ`, cut at `Y` into a part equal to `a` and a part equal to `b`,
which is greater than `c`".  It is a **definition**, not an assumption; `SegLt` is already
Euclid's "the less is equal to a part of the greater" (`Elements/Axioms.lean`), and `Btw`
plus C.N. 2 is already how the base expresses "the wholes are equal".

The **existential** form is deliberate: it makes `SumSegGt` the *weakest* reading, hence
`prop_I_22` the strongest theorem and `TriIneqHyp` the weakest hypothesis.  The price is
that a consumer must transport the layout it is handed onto the layout it wants; that is
`sumSegGt_congr` together with C.N. 2 and `segLt_congr_greater`, all below, and it costs
nothing further.  (`SumSegGt` is in fact independent of the layout — C.N. 2 plus uniqueness
of transfer — but no consumer needs that stated, so it is not stated: lesson L15.)

**RECONCILIATION — CHECKED, AND THE TWO RENDERINGS AGREE.**  Props. 1.19–1.21 were
formalized concurrently in `Elements/BookI_19_21.lean`, whose `prop_I_20_exists` fixes the
same notion independently and arrives at

    ∃ D, Btw B A D ∧ SegCong A D A C ∧ SegLt B C B D

for the triangle `ABC` — which is *literally* `SumSegGt B A A C B C`, i.e. `TriIneqHyp`'s
conclusion at `X := A`, `Y := B`, `Z := C`, with the layout `X := B`, `Y := A`, `Z := D` and
`SegCong B A B A` by reflexivity.  Two stages that could not see each other's work chose the
same rendering, which is the strongest evidence available here that it is the right one.

Consequently **`TriIneqHyp` is dischargeable today, in one line**, by
`fun h => ⟨_, _, _, (prop_I_20_exists i18 h).2.1 …⟩` — modulo *that* file's own pending
hypothesis `I18Hyp` (Prop. 1.18).  It is not discharged *here* only because this file must
not depend on a sibling file written in the same round; the wiring belongs to whichever
stage next touches the import chain.  Nothing in this file would change but the deletion of
the `tri` parameter.

## Invariants

Nothing here carries `[ElemParallel P]` (the Post.-5 neutrality invariant, checkable from
the signatures).  Nothing here carries `[ElemAngles P]`: neither Post. 4 nor crossbar is
consumed.  Everything quantifying over triangles carries `[ElemDim P]`.  No metric, no
distance, no numeric length.  No `sorry`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## Composition glue

Two one-line conveniences: the C.N.-1 fields are stated in Euclid's "two things equal to the
same thing" shape, and the proofs below want ordinary left-to-right chaining. -/

/-- AUXILIARY.  Chaining form of C.N. 1 for segments. -/
theorem segCong_comp {A B C D E F : P} (h₁ : SegCong A B C D) (h₂ : SegCong C D E F) :
    SegCong A B E F :=
  ElemPlane.segCong_trans (segCong_symm h₁) h₂

/-- AUXILIARY.  Chaining form of C.N. 1 for angles. -/
theorem angCong_comp {A B C D E F G H I : P}
    (h₁ : AngCong A B C D E F) (h₂ : AngCong D E F G H I) : AngCong A B C G H I :=
  ElemPlane.angCong_trans (angCong_symm h₁) h₂

/-! ## Comparison glue: congruence-invariance of `SegLt`

**`segLt_congr_left` and `segLt_flip_left` were proved here at stage E9 and MOVED, verbatim,
to `Elements/Order.lean` (§ "Comparison and order glue") at stage V4** — together with
`btw_inner` below — so that `Elements/BookI_Equidist.lean` can be imported by
`Elements/BookI_09_12.lean`.  Nothing changed but the file; they remain in scope here
through `Elements.BookI`.  See `docs/WS-E2-REPORT.md` §2. -/

/--
AUXILIARY.  **A congruent straight-line may replace the GREATER side of `<`.**

Unlike `segLt_congr_left` this is not free: the witnessing part of `CD` has to be carried
over to `EF`, which is segment transfer (a *theorem* here, Props. 1.2/1.3), and the two
degenerate landings — the transferred point falling *on* `F`, or *beyond* it — are killed
by C.N. 5 and by the Block B exclusivity field `seg_asymm` respectively.

The premise `E ≠ F` is genuine and not removable: `SegCong C D E E` is not refutable in this
base (nothing constrains degenerate congruences), while `SegLt A B E E` is outright false.
-/
theorem segLt_congr_greater [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E F : P} (h : SegLt A B C D) (hc : SegCong C D E F) (hEF : E ≠ F) :
    SegLt A B E F := by
  obtain ⟨W, hCWD, hABCW⟩ := h
  have hCW : C ≠ W := ne₁₂_of_btw hCWD
  obtain ⟨Y, hYray, hYE, hEY⟩ := segment_transfer (P := P) hEF hCW
  rcases hYray with rfl | rfl | hb | hb
  · exact absurd rfl hYE
  · -- the transferred point lands on `F`: then `CW ≅ CD`, against C.N. 5
    exact absurd (segCong_comp (segCong_symm hEY) (segCong_symm hc))
      (not_segCong_of_btw hCWD)
  · exact ⟨Y, hb, segCong_comp hABCW (segCong_symm hEY)⟩
  · -- the transferred point lands beyond `F`: `CD < EY` and `EY < CD`
    exact absurd (segLt_congr_left (segCong_symm hc) ⟨F, hb, segCong_refl E F⟩)
      (fun hlt => segLt_asymm hlt
        (segLt_congr_left (segCong_symm hEY) ⟨W, hCWD, segCong_refl C W⟩))

/-! ## Order glue: the inner betweenness law

**`btw_inner` was proved here at stage E9 and MOVED, verbatim, to `Elements/Order.lean`
(§ "Comparison and order glue") at stage V4**, for the reason given above; it remains in
scope here through `Elements.BookI`. -/

/-! ## "Two taken together exceed the third", without segment addition -/

/--
**Euclid's "the sum of `a` and `b` is greater than `c`", metric-free.**

> There is a straight-line cut into a part equal to `a₁a₂` and a part equal to `b₁b₂`, of
> which the straight-line `c₁c₂` is less.

A **definition**, not an assumption.  See the file header for why the existential form was
chosen and for the reconciliation note against the concurrent I.20 stage.
-/
def SumSegGt (a₁ a₂ b₁ b₂ c₁ c₂ : P) : Prop :=
  ∃ X Y Z : P, Btw X Y Z ∧ SegCong X Y a₁ a₂ ∧ SegCong Y Z b₁ b₂ ∧ SegLt c₁ c₂ X Z

/-- AUXILIARY.  `SumSegGt` respects congruence in each of its three slots (C.N. 1, three
times, plus `segLt_congr_left`). -/
theorem sumSegGt_congr {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : P}
    (h : SumSegGt a₁ a₂ b₁ b₂ c₁ c₂)
    (ha : SegCong a₁ a₂ a₁' a₂') (hb : SegCong b₁ b₂ b₁' b₂')
    (hc : SegCong c₁ c₂ c₁' c₂') :
    SumSegGt a₁' a₂' b₁' b₂' c₁' c₂' := by
  obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h
  exact ⟨X, Y, Z, hXYZ, segCong_comp hXY ha, segCong_comp hYZ hb,
    segLt_congr_left hc hlt⟩

/-- AUXILIARY.  `SumSegGt` is symmetric in the two straight-lines that are added: laying `a`
and `b` end to end and laying `b` and `a` end to end give congruent wholes.  (The layout is
simply read backwards; the `SegLt` slot then moves by `segLt_congr_greater`.) -/
theorem sumSegGt_comm [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {a₁ a₂ b₁ b₂ c₁ c₂ : P} (h : SumSegGt a₁ a₂ b₁ b₂ c₁ c₂) :
    SumSegGt b₁ b₂ a₁ a₂ c₁ c₂ := by
  obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h
  exact ⟨Z, Y, X, ElemPlane.btw_symm hXYZ, segCong_flip_left hYZ, segCong_flip_left hXY,
    segLt_congr_greater hlt (ElemPlane.segCong_rev X Z) (Ne.symm' (ne₁₃_of_btw hXYZ))⟩

/--
**Prop. 1.20 (the triangle inequality) as a named hypothesis — stage-E9 relic, DISCHARGED
at V6 (WS-B2) by `triIneqHyp_order` below.**

> "In any triangle, two sides taken together in any way are greater than the remaining side."

Stated in the shape the constructions below consume: for a triangle `XYZ`, the two sides
meeting at `X` together exceed the side opposite to `X`.  The three instances Euclid lists
are the three choices of `X`, obtained by permuting the argument triple.

Not a field and not an axiom: it is Euclid's own I.20, which he *proves* (from I.5 and
I.19).  It was carried as an explicit parameter by I.12 and I.23 (and by the trichotomy
chain of `Elements/BookI_AngTri0.lean`) from stage E9 until stage V6, when
`triIneqHyp_order` below discharged all five of those binders (`docs/PLAN-V6.md` WS-B2).
The abbreviation itself is kept, unchanged, because it is still the type of the discharge
witnesses and because deleting a definition nothing type-checks against is not this
workstream's business.
-/
abbrev TriIneqHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {X Y Z : P}, ¬ Collinear X Y Z → SumSegGt Y X X Z Y Z

/-! ## `triIneqHyp_order` — the V6/WS-B2 discharge, from the Euclid-order I.8 module

The file header's reconciliation note promised that a stage touching the import chain
could discharge `TriIneqHyp` "in one line" through `prop_I_20_exists` — but that route
runs through I.20 (and, through it, I.19/I.18/I.16), and canonical I.12 consumes the
hypothesis, so discharging it that way would put I.20 into I.12's transitive closure:
the exact proposition-order violation `docs/PLAN-V6.md` WS-B2 forbids
(`PROOF_ORDER_RECONCILIATION.tsv`, row I.12→I.20).  The witness used instead is
`EuclidOrderI8.sumSegGt_of_triangle` (`Elements/EuclidOrderI8/TriangleSum.lean`), the
same content proved on the proposition-order-pure route whose numbered closure is exactly
`{I.1, I.2, I.3, I.5, I.7}` — all below I.12.  It is in scope here through
`Elements.BookI_09_12` → `Elements.BookI_08_sss` → `Elements.BookI_08_euclid_order`. -/

/--
AUXILIARY — **the `SumSegGt` bridge.**  `EuclidOrderI8.SumSegGt`
(`Elements/EuclidOrderI8/Toolkit.lean` §5, blueprint note "Blueprint: `Elements.SumSegGt`")
and this file's `SumSegGt` are two verbatim copies of the same definition over the same
primitives, so the identity function is the bridge — no new mathematics.
-/
theorem sumSegGt_of_euclidOrder {a₁ a₂ b₁ b₂ c₁ c₂ : P}
    (h : EuclidOrderI8.SumSegGt a₁ a₂ b₁ b₂ c₁ c₂) : SumSegGt a₁ a₂ b₁ b₂ c₁ c₂ := h

/--
**`TriIneqHyp` — discharged, from the Euclid-order `EuclidOrderI8.sumSegGt_of_triangle`.**

`TriIneqHyp`'s defining quantifier is exactly `sumSegGt_of_triangle`'s statement modulo the
definitional `SumSegGt` bridge above, so this is that theorem under the abbreviation's name
— `ASSEMBLY_OF_PROVED_RESULTS`, not new mathematics.  Positioned here, above `prop_I_23`
and `prop_I_12` in this file and below `Elements/BookI_AngTri0.lean`, every former `tri`
parameter is replaced by an application of this constant.

**Not** derived through `Elements.triIneqHyp` (`Elements/BookI_18_21.lean`) or
`Elements.triIneqHyp_neutral`/`TriIneqNeutral.triIneqHyp_neutral`: both of those reach
I.20 content, and canonical I.12 consumes this witness (`docs/PLAN-V6.md` WS-B2, forbidden
witnesses).
-/
theorem triIneqHyp_order [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] : TriIneqHyp P :=
  fun hnc => sumSegGt_of_euclidOrder (EuclidOrderI8.sumSegGt_of_triangle hnc)

/-- info: 'Elements.triIneqHyp_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triIneqHyp_order

/--
AUXILIARY — **the subtraction step**, and the one genuinely delicate lemma of this file.

If `U` lies between `F` and `V`, and `FU` together with `c` exceeds `FV`, then the remainder
`UV` is less than `c`.  ("`FV − FU < c`", with no subtraction and no magnitude.)

Proof, entirely inside the base: lay `FU` and `c` end to end as `XY`, `YZ`, so that the
witness `S` of `FV < XZ` satisfies `XS ≅ FV`.  Ray trichotomy at `X` places `Y` strictly
between `X` and `S` (the two other placements contradict C.N. 5 and `seg_asymm`); C.N. 3
then gives `YS ≅ UV`, and inner transitivity gives `Btw Y S Z`, so `YS < YZ ≅ c`.
-/
theorem diff_lt_of_sum_gt [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {F U V c₁ c₂ : P} (hc : c₁ ≠ c₂) (hb : Btw F U V)
    (hsum : SumSegGt F U c₁ c₂ F V) : SegLt U V c₁ c₂ := by
  obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := hsum
  obtain ⟨S, hXSZ, hFV⟩ := hlt
  have hXS : SegCong X S F V := segCong_symm hFV
  have hFU : F ≠ U := ne₁₂_of_btw hb
  -- `Y ≠ S`, else `FU ≅ FV` against C.N. 5
  have hYS : Y ≠ S := by
    intro he
    subst he
    exact (not_segCong_of_btw hb) (segCong_comp (segCong_symm hXY) hXS)
  -- `Y` is strictly between `X` and `S`
  have hXYS : Btw X Y S := by
    rcases btw_or_btw_of_onRay (ne₁₃_of_btw hXYZ) (onRay_of_btw_mid hXYZ)
      (onRay_of_btw_mid hXSZ) (Ne.symm' (ne₁₂_of_btw hXYZ))
      (Ne.symm' (ne₁₂_of_btw hXSZ)) hYS with h | h
    · exact h
    · exact absurd (segLt_congr_greater (segLt_congr_left hXS ⟨S, h, segCong_refl X S⟩) hXY hFU)
        (fun hlt' => segLt_asymm hlt' ⟨U, hb, segCong_refl F U⟩)
  have hcong : SegCong Y S U V := ElemPlane.cn3_seg hXYS hb hXY hXS
  exact segLt_congr_greater
    (segLt_congr_left hcong ⟨S, btw_inner hXYS hXSZ, segCong_refl Y S⟩) hYZ hc

/-! ## The workhorse: when do two circles cut one another? -/

/--
**AUXILIARY — two circles whose centres are `A` and `B` cut one another, given the three
triangle inequalities.**

`K` is the circle with centre `A` through `p`, `K'` the circle with centre `B` through `q`
(both radii emanate from their own centres: the collapsing compass of Post. 3).  Given

* `AB` and `Bq` together greater than `Ap`,
* `Bq` and `Ap` together greater than `AB`,
* `AB` and `Ap` together greater than `Bq`,

the two circles meet in two points, one on each side of the line of centres [(CC)].

**What Euclid does instead**: nothing — he draws two circles and takes their intersection,
and Fitzpatrick's footnote at Prop. 1.1 already records that "the assumption that the
circles do indeed cut one another should be counted as an additional postulate".  That
postulate is (CC), which is stated in terms of an inside point and an outside point; the
work here is producing those two points from the inequalities.  The outside point is `q`'s
circle swung onto the production of `AB` beyond `B`; the inside point is the same circle
swung onto the ray `B→A`, where the subtraction lemma `diff_lt_of_sum_gt` does the work in
the two non-degenerate placements and the degenerate placement (`B`'s circle passing exactly
through `A`) is inside trivially, `A` being `K`'s own centre.
-/
theorem two_circles_cut [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B p q : P} {l : Line P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hp : p ≠ A) (hq : q ≠ B)
    (h₁ : SumSegGt A B B q A p) (h₂ : SumSegGt B q A p A B) (h₃ : SumSegGt A B A p B q) :
    ∃ C D M : P, ¬ On C l ∧ ¬ On D l ∧ On M l ∧ Btw C M D ∧
      SegCong A C A p ∧ SegCong B C B q ∧ SegCong A D A p ∧ SegCong B D B q := by
  let K : Circle P := ⟨A, p, hp⟩
  let K' : Circle P := ⟨B, q, hq⟩
  have hAp : A ≠ p := Ne.symm' hp
  -- ── the OUTSIDE point: swing `K'` onto the production of `AB` beyond `B`
  have hout : ∃ Y : P, K'.Mem Y ∧ K.Outside Y := by
    obtain ⟨W, hW⟩ := ElemPlane.btw_extend hAB
    obtain ⟨V, hVray, hVB, hVmem⟩ :=
      ElemCircleRay.circle_ray (P := P) K' (Ne.symm' (ne₂₃_of_btw hW))
    have hABV : Btw A B V := btw_of_onRay_extend hW hVray hVB
    obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₁
    have hsum : SegCong X Z A V :=
      ElemPlane.cn2_seg hXYZ hABV hXY (segCong_comp hYZ (segCong_symm hVmem))
    exact ⟨V, hVmem, segLt_congr_greater hlt hsum (ne₁₃_of_btw hABV)⟩
  -- ── the INSIDE point: swing `K'` onto the ray `B→A`
  have hin : ∃ X : P, K'.Mem X ∧ K.Inside X := by
    obtain ⟨U, hUray, hUB, hUmem⟩ :=
      ElemCircleRay.circle_ray (P := P) K' hAB
    refine ⟨U, hUmem, ?_⟩
    rcases hUray with rfl | rfl | hbtw | hbtw
    · exact absurd rfl hUB
    · exact Or.inl rfl
    · -- `Btw B U A`: the remainder `UA` is less than `Ap`  [`Bq` + `Ap` > `AB`]
      refine Or.inr (segLt_flip_left (diff_lt_of_sum_gt hAp hbtw ?_))
      obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₂
      exact ⟨X, Y, Z, hXYZ, segCong_comp hXY (segCong_symm hUmem), hYZ,
        segLt_congr_left (ElemPlane.segCong_rev A B) hlt⟩
    · -- `Btw B A U`: the remainder `AU` is less than `Ap`  [`AB` + `Ap` > `Bq`]
      refine Or.inr (diff_lt_of_sum_gt hAp hbtw ?_)
      obtain ⟨X, Y, Z, hXYZ, hXY, hYZ, hlt⟩ := h₃
      exact ⟨X, Y, Z, hXYZ, segCong_flip_right hXY, hYZ,
        segLt_congr_left (segCong_symm hUmem) hlt⟩
  obtain ⟨C, D, M, hCK, hCK', hDK, hDK', hCl, hDl, hMl, hCMD⟩ :=
    ElemCircleCircle.circle_circle (P := P) K K' hAB hAl hBl hin hout
  exact ⟨C, D, M, hCl, hDl, hMl, hCMD, hCK, hCK', hDK, hDK'⟩

/-! ## Proposition 1.22 -/

/--
**Proposition 1.22.**

> "To construct a triangle from three straight-lines which are equal to three given
> straight-lines.  It is necessary for two of them taken together in any way to be greater
> than the remaining one."

Given three straight-lines `a`, `b`, `c` with `a + b > c`, `b + c > a`, `c + a > b` (in the
metric-free `SumSegGt` sense of the file header), and given a ray `O→R`, there is a triangle
`OFG` with `F` on that ray, `OF ≅ a`, `FG ≅ b` and `GO ≅ c`.

**Euclid's construction, followed**: set out a straight-line terminated at one end and
infinite in the other; cut off from it a part equal to `a` [Prop. 1.3 — here
`segment_transfer`, which is I.2 + (CR)]; draw the circle with centre `O` and radius `c` and
the circle with centre `F` and radius `b`; their intersection is the third vertex.  That the
two circles *do* cut one another is `two_circles_cut` above, which is where all three of the
hypotheses go.

**DISCLOSED STRENGTHENING, not a narrowing.**  Euclid sets out his straight-line "at random"
and his triangle's base lies somewhere along it; the statement here *places* one vertex at
the given point `O` and the second on the given ray.  Euclid's own proof supports this (his
line is arbitrary and his first cut starts at its terminal point), and the placement is what
Prop. 1.23 needs — his own next use of this proposition.  Nothing is weakened: the
free-floating form follows by taking any ray at all.

**No side control.**  Which of the two intersection points is taken is not determined, so
`G` may fall on either side of the line `OF`; Euclid does not say either, and
`DESIGN.md` §8.4's open question about side-controlled construction is untouched here.
-/
theorem prop_I_22 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {O R a₁ a₂ b₁ b₂ c₁ c₂ : P} (hOR : O ≠ R)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂)
    (hab : SumSegGt a₁ a₂ b₁ b₂ c₁ c₂)
    (hbc : SumSegGt b₁ b₂ c₁ c₂ a₁ a₂)
    (hca : SumSegGt c₁ c₂ a₁ a₂ b₁ b₂) :
    ∃ F G : P, OnRay O R F ∧ ¬ Collinear O F G ∧
      SegCong O F a₁ a₂ ∧ SegCong F G b₁ b₂ ∧ SegCong G O c₁ c₂ := by
  -- cut off `OF ≅ a` on the given ray  [Prop. 1.3]
  obtain ⟨F, hFray, hFO, hOFa⟩ := segment_transfer (P := P) hOR ha
  have hOF : O ≠ F := Ne.symm' hFO
  -- the two radii, as segments emanating from their own centres  [Post. 3, collapsing]
  obtain ⟨p, -, hpO, hOpc⟩ := segment_transfer (P := P) hOR hc
  obtain ⟨q, -, hqF, hFqb⟩ := segment_transfer (P := P) hFO hb
  obtain ⟨l, hOl, hFl⟩ := ElemPlane.post_1 hOF
  obtain ⟨G, -, -, hGl, -, -, -, hOG, hFG, -, -⟩ :=
    two_circles_cut hOF hOl hFl hpO hqF
      (sumSegGt_congr hab (segCong_symm hOFa) (segCong_symm hFqb) (segCong_symm hOpc))
      (sumSegGt_congr hbc (segCong_symm hFqb) (segCong_symm hOpc) (segCong_symm hOFa))
      (sumSegGt_congr (sumSegGt_comm hca) (segCong_symm hOFa) (segCong_symm hOpc)
        (segCong_symm hFqb))
  exact ⟨F, G, hFray, not_collinear_of_off_line hOF hOl hFl hGl, hOFa,
    segCong_comp hFG hFqb, segCong_flip_left (segCong_comp hOG hOpc)⟩

/-! ## Proposition 1.23 — ANGLE TRANSFER -/

/--
**Proposition 1.23 — angle transfer, as a THEOREM.**

> "To construct a rectilinear angle equal to a given rectilinear angle at a given point on a
> given straight-line."

Given a genuine angle `∠DCE` (Def. 1.8's "not lying in a straight-line", carried by
`¬ Collinear D C E`) and a ray `A→R`, there are points `F` on that ray and `G` with
`∠DCE ≅ ∠FAG`.

**Euclid's construction, followed exactly**: take `D`, `E` at random on the two arms and
join `DE`; construct the triangle `AFG` from three straight-lines equal to `CD`, `DE`, `CE`
[Prop. 1.22]; then `DC`, `CE` equal `FA`, `AG` and the base `DE` equals the base `FG`, so
`∠DCE ≅ ∠FAG` [Prop. 1.8].

**This is Hilbert III.4, and the point of the whole exercise.**  `docs/REPORT-E2.md`
deliberately declined to *assume* angle transfer — the angle-comparison layer contains only
arm-invariance and the exclusivity of `AngLt` — precisely because Euclid proves it here, the
way segment transfer was not assumed because he proves it at I.2/I.3.  The debt is now
paid: transfer of angles, like transfer of segments, is a theorem of this development.

**What it consumes, stated plainly.**  Two named hypotheses, both Euclid's own propositions
and neither a field of `Elements/Axioms.lean`:

* `sss` — **Prop. 1.8**, which Euclid uses at exactly this step and which this repository
  does not yet have (`docs/PLAN-I7-I8.md` §6: underivable in this base as it stands).  This
  is expected and unavoidable: I.23 *is* an application of I.8.
* `tri` — **Prop. 1.20**, needed only to certify that the two circles of Prop. 1.22 cut one
  another, i.e. that the three sides of the given triangle `CDE` can be reassembled into a
  triangle at all.  Euclid takes this for granted at I.22 by *hypothesis* ("it is necessary
  for two taken together to be greater than the remaining one") and then, at I.23, silently
  discharges that hypothesis from I.20.  The hypothesis is that silent step, made visible.

Class-wise it consumes only `[ElemDim]`, `[ElemCircleRay]`, `[ElemCircleCircle]` — no SAS,
no Post. 4, no crossbar, and (of course) no `[ElemParallel]`.

**DISCLOSED NARROWING.**  Euclid's I.23 says nothing about *which side* of `AR` the new
angle falls on, and neither does this; Hilbert's III.4 does, and also asserts uniqueness.
Both clauses are absent here, because Euclid's construction cannot deliver either — (CC)
returns two intersection points with no way to name one.  This is the same open question
`DESIGN.md` §8.4 records, and `prop_I_9_apex`'s narrowing, unchanged.  (Prop. 1.9 itself has
since had its interiority clause restored — `prop_I_9` — but by taking a *different point of
the same bisecting straight-line* as witness, not by naming one of (CC)'s two intersection
points.  §8.4's question is untouched.)
-/
theorem prop_I_23 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A R C D E : P} (hAR : A ≠ R) (hnc : ¬ Collinear D C E) :
    ∃ F G : P, OnRay A R F ∧ ¬ Collinear A F G ∧ AngCong D C E F A G := by
  -- the five permutations of the given triangle that the three inequalities need
  have nDCE : ¬ Collinear D C E := hnc
  have nCDE : ¬ Collinear C D E := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₂, h₁, h₃⟩
  have nCED : ¬ Collinear C E D := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₃, h₁, h₂⟩
  have nEDC : ¬ Collinear E D C := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₂, h₃, h₁⟩
  have nDEC : ¬ Collinear D E C := fun ⟨m, h₁, h₂, h₃⟩ => hnc ⟨m, h₁, h₃, h₂⟩
  have hCD : C ≠ D := Ne.symm' (ne₁₂_of_not_collinear nDCE)
  have hDE : D ≠ E := ne₁₂_of_not_collinear nDEC
  have hCE : C ≠ E := ne₁₃_of_not_collinear nCDE
  -- the three triangle inequalities of `CDE`, in the orders Prop. 1.22 wants
  -- [Euclid-order side-sum witness; V6/WS-B2, formerly the `tri` parameter]
  have hab : SumSegGt C D D E C E := triIneqHyp_order nDCE
  have hbc : SumSegGt D E C E C D :=
    sumSegGt_congr (triIneqHyp_order nEDC) (segCong_refl D E) (ElemPlane.segCong_rev E C)
      (ElemPlane.segCong_rev D C)
  have hca : SumSegGt C E C D D E :=
    sumSegGt_congr (triIneqHyp_order nCED) (ElemPlane.segCong_rev E C) (segCong_refl C D)
      (ElemPlane.segCong_rev E D)
  obtain ⟨F, G, hFray, hnAFG, hAF, hFG, hGA⟩ :=
    prop_I_22 hAR hCD hDE hCE hab hbc hca
  -- SSS on `CDE ↔ AFG`  [Prop. 1.8, pending]
  exact ⟨F, G, hFray, hnAFG,
    sssHyp_neutral nCDE hnAFG (segCong_symm hAF) (segCong_symm (segCong_flip_left hGA))
      (segCong_symm hFG)⟩

/-! ## Proposition 1.12 -/

/--
AUXILIARY for Prop. 1.12 — **a point of the line of centres is equidistant from the two
circle intersections.**

If `A` and `B` are two distinct points of the line `l`, both equidistant from `C` and `D`
(which are off `l`), then *every* point `H` of `l` is equidistant from `C` and `D`.

Euclid does not state this; it is the perpendicular-bisector fact, and it is the exact dual
of `EquidistOffLineHyp` (`Elements/BookI_Equidist.lean` §0) — that one says the locus
*misses* the two points, this one says the locus *is* a straight-line.  Unlike that one it is
provable here without non-degeneracy side conditions, by SSS on `ABC ↔ ABD` followed by SAS on `AHC ↔ AHD`, with the ray on which `H` falls
handled by arm-invariance and, on the opposite ray, by `supplements_cong` (Prop. 1.13).
-/
theorem equidist_along_line [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {l : Line P} {A B C D H : P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hCl : ¬ On C l) (hDl : ¬ On D l) (hHl : On H l)
    (hA : SegCong A C A D) (hB : SegCong B C B D) :
    SegCong H C H D := by
  by_cases hHA : H = A
  · rw [hHA]; exact hA
  · have hAH : A ≠ H := fun h => hHA h.symm
    have hnABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
    have hnABD : ¬ Collinear A B D := not_collinear_of_off_line hAB hAl hBl hDl
    -- SSS on `ABC ↔ ABD`  [Prop. 1.8, pending]
    have hbase : AngCong B A C B A D := sssHyp_neutral hnABC hnABD (segCong_refl A B) hA hB
    -- carry the angle at `A` over to the ray `A→H`
    have hkey : AngCong H A C H A D := by
      have hpos : OnRay A B H ∨ Btw H A B := by
        by_cases hHB : H = B
        · refine Or.inl ?_; rw [hHB]; exact onRay_self A B
        · rcases ElemPlane.btw_total hAl hBl hHl hAB (Ne.symm' hHB) hAH with h | h | h
          · exact Or.inl (onRay_of_btw h)
          · exact Or.inr (ElemPlane.btw_symm h)
          · exact Or.inl (onRay_of_btw_mid h)
      rcases hpos with hray | hbtw
      · -- `H` on the ray `A→B`: the same angle, renamed  [arm-invariance]
        have h1 : AngCong B A C H A C := ElemAngleArm.arm hray (Ne.symm' hAH)
        have h2 : AngCong B A D H A D := ElemAngleArm.arm hray (Ne.symm' hAH)
        exact angCong_comp (angCong_symm h1) (angCong_comp hbase h2)
      · -- `H` on the opposite ray: supplements of equal angles  [Prop. 1.13]
        have hnBAC : ¬ Collinear B A C := fun ⟨m, h₁, h₂, h₃⟩ => hnABC ⟨m, h₂, h₁, h₃⟩
        have hnBAD : ¬ Collinear B A D := fun ⟨m, h₁, h₂, h₃⟩ => hnABD ⟨m, h₂, h₁, h₃⟩
        have hBAH : Btw B A H := ElemPlane.btw_symm hbtw
        exact angCong_comp (ElemPlane.angCong_rev H A C)
          (angCong_comp (supplements_cong hBAH hBAH hnBAC hnBAD hbase)
            (ElemPlane.angCong_rev D A H))
    -- SAS on `AHC ↔ AHD`  [Prop. 1.4]
    exact (ElemSAS.sas (not_collinear_of_off_line hAH hAl hHl hCl)
      (not_collinear_of_off_line hAH hAl hHl hDl) (segCong_refl A H) hA hkey).1

/--
AUXILIARY for Prop. 1.12 — **the foot is a right angle.**

If `C` and `D` are off `l`, the segment `CD` crosses `l` at `H`, and both `H` and some other
point `W` of `l` are equidistant from `C` and `D`, then `∠WHC` is a right-angle.

This is Euclid's own closing argument at I.12 ("`GH` is equal to `HE`, and `HC` common, and
the base `CG` equal to the base `CE`; thus `∠CHG ≅ ∠EHC`, and they are adjacent").

**REBASED at V6 (WS-B2) on `EuclidOrderI8.right_at_foot`** (T14b,
`Elements/EuclidOrderI8/Perpendicular.lean` — same statement, verbatim).  The stage-E9 body
did the adjacency step through vertical angles (Prop. 1.15) — a later-numbered proposition
inside canonical I.12's closure, one half of the O2 pair I.12→I.15
(`V6_COMPLETION_SPEC.md` §C.2, which sanctions exactly this rebase).  T14b does the same
step through the unnumbered `EuclidOrderI8.vertical_angles`, keeping I.12's numbered
closure at `{I.1, I.2, I.3, I.5, I.7, I.8}`.
-/
theorem right_at_foot [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {l : Line P} {C D H W : P} (hCl : ¬ On C l) (hDl : ¬ On D l)
    (hHl : On H l) (hWl : On W l) (hWH : W ≠ H)
    (hH : SegCong H C H D) (hW : SegCong W C W D) (hCHD : Btw C H D) :
    IsRight W H C :=
  EuclidOrderI8.right_at_foot hCl hDl hHl hWl hWH hH hW hCHD

/--
**Proposition 1.12.**

> "To draw a straight-line perpendicular to a given infinite straight-line from a given point
> which is not on it."

Given a line `l` and a point `C` not on it, there is a point `H` on `l` and a point `W` on
`l` distinct from `H` such that `∠WHC` is a right-angle (Def. 1.10) — i.e. `CH` stands
perpendicular on `l`.

**Omitted at stage E5, and here proved by a DIFFERENT construction — disclosed.**  Euclid
takes a point `D` at random on the far side of `l`, draws the circle with centre `C` through
`D`, and takes the two points where **that circle cuts `l`**.  The line misses the circle's
centre, so that step is *general line–circle continuity*, which this base deliberately does
not have (`DESIGN.md` §5.6 defers it to Book III) and which neither (CR) nor (CC) supplies.
`docs/REPORT-E5.md` §6 refused to add a continuity assumption with a single consumer, and
that refusal stands.

What is done instead is the **reflection** construction: take two points `A`, `B` of `l`;
the circle with centre `A` through `C` and the circle with centre `B` through `C` cut one
another [(CC), certified by `two_circles_cut` from the triangle inequality of `ABC`] in two
points lying on opposite sides of `l`; one of them, `D`, is separated from `C` by `l`, so
`CD` crosses `l` at a point `H`.  Then `A` and `B` are each equidistant from `C` and `D`,
hence so is `H` (`equidist_along_line`), and Euclid's own closing argument applies at `H`
(`right_at_foot`).  The two circles play the role Euclid's single circle plays, and the
crossing point `H` is his bisection point of the chord — reached without Prop. 1.10 and
without line–circle continuity.

**Honest accounting.**  The construction is not Euclid's, and it is *not* claimed to be a
formalization of his proof; it is a proof of his proposition inside his own postulates as
this track renders them.  Through V5 it consumed, besides the classes, the two named
hypotheses `sss` (Prop. 1.8) and `tri` (Prop. 1.20); V6 discharged both in place —
`sss` by `sssHyp_neutral` (WS-B1) and `tri` by `triIneqHyp_order` (WS-B2), both proved on
the Euclid-order route whose numbered closure is `{I.1, I.2, I.3, I.5, I.7}`.  Euclid's own
proof uses I.8 too, and does not use the triangle inequality; the side-sum use is the price
of replacing line–circle continuity by circle–circle continuity — and it is deliberately
*not* discharged through I.20, which would put a later proposition into I.12's closure.
-/
theorem prop_I_12 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {l : Line P} {C : P} (hCl : ¬ On C l) :
    ∃ H W : P, On H l ∧ On W l ∧ W ≠ H ∧ IsRight W H C := by
  obtain ⟨A, B, hAB, hAl, hBl⟩ := ElemPlane.line_two_points (P := P) l
  have hCA : C ≠ A := by intro h; exact hCl (by rw [h]; exact hAl)
  have hCB : C ≠ B := by intro h; exact hCl (by rw [h]; exact hBl)
  have nABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
  have nBAC : ¬ Collinear B A C := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₂, h₁, h₃⟩
  have nCBA : ¬ Collinear C B A := fun ⟨m, h₁, h₂, h₃⟩ => nABC ⟨m, h₃, h₂, h₁⟩
  -- the three triangle inequalities of `ABC`
  -- [Euclid-order side-sum witness; V6/WS-B2, formerly the `tri` parameter]
  have h₁ : SumSegGt A B B C A C := triIneqHyp_order nBAC
  have h₂ : SumSegGt B C A C A B :=
    sumSegGt_congr (triIneqHyp_order nCBA) (segCong_refl B C) (ElemPlane.segCong_rev C A)
      (ElemPlane.segCong_rev B A)
  have h₃ : SumSegGt A B A C B C :=
    sumSegGt_congr (triIneqHyp_order nABC) (ElemPlane.segCong_rev B A) (segCong_refl A C)
      (segCong_refl B C)
  -- the two circles cut one another, on opposite sides of `l`  [(CC)]
  obtain ⟨C', D', M, hC'l, hD'l, hMl, hC'MD', hAC', hBC', hAD', hBD'⟩ :=
    two_circles_cut hAB hAl hBl hCA hCB h₁ h₂ h₃
  -- pick the intersection point that `l` separates from `C`
  have hpick : ∃ D : P, ¬ On D l ∧ SegCong A C A D ∧ SegCong B C B D ∧ Sep l C D := by
    rcases sameSide_or_sep hCl hC'l with hs | hsp
    · have hsep : Sep l D' C := sep_of_sep_of_sameSide
        (sep_of_btw hMl hD'l hC'l (ElemPlane.btw_symm hC'MD')) (sameSide_symm hs)
      obtain ⟨-, -, X, hXl, hbtw⟩ := hsep
      exact ⟨D', hD'l, segCong_symm hAD', segCong_symm hBD',
        ⟨hCl, hD'l, X, hXl, ElemPlane.btw_symm hbtw⟩⟩
    · exact ⟨C', hC'l, segCong_symm hAC', segCong_symm hBC', hsp⟩
  obtain ⟨D, hDl, hAD, hBD, hsep⟩ := hpick
  obtain ⟨-, -, H, hHl, hCHD⟩ := hsep
  -- every point of `l` is equidistant from `C` and `D`; in particular `H` and a second point
  have hH : SegCong H C H D := equidist_along_line hAB hAl hBl hCl hDl hHl hAD hBD
  by_cases hHA : H = A
  · have hBH : B ≠ H := by rw [hHA]; exact Ne.symm' hAB
    exact ⟨H, B, hHl, hBl, hBH, right_at_foot hCl hDl hHl hBl hBH hH hBD hCHD⟩
  · have hAH : A ≠ H := fun h => hHA h.symm
    exact ⟨H, A, hHl, hAl, hAH, right_at_foot hCl hDl hHl hAl hAH hH hAD hCHD⟩

/-! ## Audit

`#print axioms`, per the file-level discipline of `Elements/BookI.lean`: **guard scope is
`axiom` and `sorry` only**.  It says nothing about the two named hypotheses `sss` and `tri`,
which are ordinary parameters and therefore visible in the signatures above. -/

/-- info: 'Elements.segLt_congr_greater' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segLt_congr_greater

/-- info: 'Elements.diff_lt_of_sum_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diff_lt_of_sum_gt

/-- info: 'Elements.two_circles_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_circles_cut

/-- info: 'Elements.prop_I_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_12

/-- info: 'Elements.prop_I_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_22

/-- info: 'Elements.prop_I_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_23

end Elements
