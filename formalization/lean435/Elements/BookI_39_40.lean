module

public import Elements.BookI_21_24_25
public import Elements.BookI_30
public import Elements.BookI_36_40

@[expose] public section


/-!
# Book I, Propositions 1.21 (completed), 1.39 and 1.40

Stage E24.

* `prop_I_21_sides` — **PROVED**.  The clause left open since stage E8: the two internal
  straight-lines are together **less** than the two sides.  Rendered by laying out, exactly
  as `prop_I_20` renders the triangle inequality; see §1's header note.
* `prop_I_21` — **PROVED**: both of Euclid's clauses in one statement, the sides clause of
  §1 together with `prop_I_21_angle` (`Elements/BookI_21_24_25.lean`).
* `prop_I_39`, `prop_I_40` — **PROVED**, and since V6 (work stream WS-A1) **unconditionally**:
  the one named hypothesis they used to carry, `ApexHyp`, is Props. 1.37/1.38 stated without
  their completing parallelograms, and that is now exactly `prop_I_38`
  (`Elements/BookI_36_40.lean`).  §2 argues why the hypothesis was the honest shape and
  records the discharge, `apexHyp_neutral`.

No `axiom`, no `sorry`, no metric, no numeric area, no segment or angle arithmetic.
Everything quantifying over triangles carries `[ElemDim P]`.

## §1's rendering: "taken together" is a laying-out, and both sums start at `B`

There is no addition of segments in this base.  `prop_I_20` (`Elements/BookI_19_21.lean`)
renders "`BA` and `AC` taken together" as Euclid's own construction kept as the statement:
produce `BA` beyond `A` to `F` with `AF ≅ AC`, and the single straight-line `BF` *is* the
two laid end to end.  Stage E10 judged that this rendering "does not survive" I.21, because
the two sums are laid along two different rays and comparing them would need an ordered
magnitude on segments.

**That judgement was too pessimistic, and this file records why.**  The two sums of I.21 do
not have to be compared as magnitudes: they can be laid out *from the same point*.  Produce
`BA` beyond `A` to `F` with `AF ≅ AC`, and produce `BD` beyond `D` to `G` with `DG ≅ DC`.
Then `BF` is "`BA` and `AC` taken together", `BG` is "`BD` and `DC` taken together`", both
issue from `B`, and `SegLt B G B F` — whose own definition is Euclid's "the less is equal to
a part of the greater" and needs no common ray — says exactly

> the two internal straight-lines are together less than the two sides.

The statement is universally quantified over the laying-out points `F` and `G`, and
`prop_I_21_sides_exists` produces them, so it is not vacuous; this is the same disclosure
`prop_I_20` carries.

**What replaces "add equals to both sides".**  Euclid's proof adds `EC` to `BA + AE > BE`
and adds `BD` to `CE + ED > CD`.  Neither addition is performed here.  The chain is instead
run through the *third* laid-out point `H` on the straight-line `B → D → E → H`, with
`EH ≅ EC`, so that `BH` is "`BE` and `EC` taken together":

* `BG < BH` is settled **on one ray**: Prop. 1.20 in the triangle `EDC` puts `DC`, hence its
  copy `DG`, strictly inside `DH`, and uniqueness of transfer on the ray `D→H`
  (`onRay_cong_unique`) identifies the two points.  No addition, and no comparison across
  rays.
* `BH < BF` is settled by **subtraction, not addition**: C.N. 3 (`cn3_seg`) gives
  `F'F ≅ EC ≅ EH` for the point `F'` of `BF` with `AF' ≅ AE`, Prop. 1.20 in the triangle
  `ABE` gives `BE < BF'` with witness `M`, and the remainder `F'F` — being a proper part of
  `MF`, since `M` precedes `F'` — is laid off inside `MF` as `MX`.  C.N. 2 (`cn2_seg`) then
  gives `BX ≅ BH` with `X` strictly inside `BF`.
* the two are chained by `exists_part_of_segCong` (C.N. 2 again), which is transitivity of
  `SegLt` in the only form needed.

So the sums clause costs **no new principle whatever**: C.N. 2, C.N. 3, Prop. 1.20 and
uniqueness of transfer, all already in the base.  What stage E10 read as a need for
`DESIGN.md` §5.5's Book V seam was an artefact of laying the two sums along different lines.

Euclid is cited by number against `vendor/fitzpatrick/Book01` (Props. 1.20, 1.21, 1.37–1.40)
and every statement is restated in this base's vocabulary.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ############################################################################
    # §1  Proposition 1.21 — the sides clause, and the whole proposition
    ############################################################################ -/

section TwentyOne

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.21, sides clause — PROVED.**

> "If two internal straight-lines are constructed on one of the sides of a triangle, from
> its ends, the constructed straight-lines are less than the two remaining sides of the
> triangle."

For a point `D` inside the triangle `ABC` — interior to the angle at `B` and to the angle at
`A`, the rendering `prop_I_21_angle` already uses — let `BA` be produced beyond `A` to *any*
`F` with `AF ≅ AC`, and `BD` produced beyond `D` to *any* `G` with `DG ≅ DC`.  Then
`BG < BF`.  Both sums are laid out from `B`; see the file header for the full disclosure of
the rendering and for what replaces Euclid's two "add equals to both" steps.

**Euclid's proof, followed, with the additions turned into subtractions.**  Produce `BD` to
meet `AC` at `E` [crossbar], `D` falling strictly between `B` and `E` because `D` is interior
at `A`.  Lay `EC` off beyond `E` on the same straight-line, at `H`.  In the triangle `EDC`,
`DC < DH` [Prop. 1.20], and the copy `DG` of `DC` on the ray `D→H` is therefore `G` itself
[uniqueness of transfer], so `Btw B G H`.  In the triangle `ABE`, `BE < BF'` where `AF' ≅ AE`
[Prop. 1.20]; the remainder `F'F` equals `EC` [C.N. 3], and being a part of `MF` it is laid
off inside it as `MX`, whence `BX ≅ BH` [C.N. 2] with `X` strictly inside `BF`.  Chaining the
two comparisons [C.N. 2, via `exists_part_of_segCong`] gives `BG < BF`.

**Consumes** exactly what `prop_I_21_angle` consumes — `[ElemDim] [ElemCircleRay]
[ElemCircleCircle] [ElemSAS] [ElemAngleArm] [ElemAngleCN5] [ElemAngles]` and the
inherited named hypothesis `sss` — and nothing else.  (A second, `bis`, was inherited too,
until stage V4's WS-E2 discharged it.)  **Not** consumed:
`[ElemParallel]`, so I.21 stays inside the Post.-5-neutral core.
-/
theorem prop_I_21_sides [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D F G : P}
    (hB : InteriorAngle A B C D) (hA : InteriorAngle B A C D)
    (hF : Btw B A F) (hAF : SegCong A F A C)
    (hG : Btw B D G) (hDG : SegCong D G D C) :
    SegLt B G B F := by
  have hnc : ¬ Collinear A B C := notColl_of_interior hB
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨q, hAq, hBq⟩ := ElemPlane.post_1 hAB
  have hDq : ¬ On D q := (hB.1 q hBq hAq).1
  obtain ⟨r, hAr, hCr⟩ := ElemPlane.post_1 hAC
  have hDr : ¬ On D r := (hA.2 r hAr hCr).1
  have hBr : ¬ On B r := fun h => hnc ⟨r, hAr, h, hCr⟩
  -- crossbar: `BD` produced meets the base `AC` at `E`
  obtain ⟨E, hAEC, hrayE⟩ := ElemAngles.crossbar hB
  have hEA : E ≠ A := Ne.symm' (ne₁₂_of_btw hAEC)
  have hEC : E ≠ C := ne₂₃_of_btw hAEC
  have hEr : On E r := onMid_of_btw hAEC hAr hCr
  -- interiority at `A` is what puts `D` strictly between `B` and `E`
  have hBDE : Btw B D E := by
    rcases hrayE with he | he | hb | hb
    · exact absurd (he ▸ hEr) hBr
    · exact absurd (he ▸ hEr) hDr
    · exact absurd ⟨E, hEr, ElemPlane.btw_symm hb⟩ (hA.2 r hAr hCr).2.2
    · exact hb
  have hBE : B ≠ E := ne₁₃_of_btw hBDE
  have hncABE : ¬ Collinear A B E := by
    intro hc
    obtain ⟨l, hAl, hBl, hEl⟩ := hc
    exact hBr (ElemPlane.line_unique (Ne.symm' hEA) hAl hEl hAr hEr ▸ hBl)
  have hncEDC : ¬ Collinear E D C := by
    intro hc
    obtain ⟨l, hEl, hDl, hCl⟩ := hc
    exact hDr (ElemPlane.line_unique (Ne.symm' hEC) hCl hEl hCr hEr ▸ hDl)
  -- the third laid-out point: `EC` produced beyond `E`, so that `BH` is `BE` and `EC`
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend hBE
  obtain ⟨H, hHray, hHE, hHcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ) hEC
  have hBEH : Btw B E H := btw_of_onRay_extend hZ hHray hHE
  -- ── `BG < BH`, settled on the one ray `B → D → E → H`
  have hDEH : Btw D E H := btw_inner hBDE hBEH
  have hBDH : Btw B D H := btw_outer hBDE hBEH
  have h20B : SegLt D C D H := prop_I_20_of_sss hncEDC hDEH hHcong
  obtain ⟨Y, hDYH, hDYcong⟩ := segLt_congr_left (segCong_symm hDG) h20B
  have hDH : D ≠ H := ne₁₃_of_btw hDYH
  have hGeqY : G = Y :=
    onRay_cong_unique hDH (onRay_of_btw_of_btw hBDH hG) (onRay_of_btw_mid hDYH)
      (Ne.symm' (ne₂₃_of_btw hG)) (Ne.symm' (ne₁₂_of_btw hDYH)) hDYcong
  have hDGH : Btw D G H := hGeqY ▸ hDYH
  have hBGH : Btw B G H :=
    ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hDGH) (ElemPlane.btw_symm hBDH))
  -- ── `BH < BF`, settled by subtraction
  have hAFne : A ≠ F := ne₂₃_of_btw hF
  have hltAE : SegLt A E A F :=
    segLt_congr_greater ⟨E, hAEC, segCong_refl A E⟩ (segCong_symm hAF) hAFne
  obtain ⟨F', hAF'F, hAF'AE⟩ := prop_I_3 (Ne.symm' hEA) hltAE
  have hF'FEC : SegCong F' F E C := ElemPlane.cn3_seg hAF'F hAEC hAF'AE hAF
  have hBAF' : Btw B A F' :=
    ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hAF'F) (ElemPlane.btw_symm hF))
  have h20A : SegLt B E B F' := prop_I_20_of_sss hncABE hBAF' hAF'AE
  obtain ⟨M, hBMF', hBEBM⟩ := h20A
  have hBF'F : Btw B F' F :=
    ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hAF'F) (ElemPlane.btw_symm hF))
  have hMF'F : Btw M F' F := btw_inner hBMF' hBF'F
  have hBMF : Btw B M F := btw_outer hBMF' hBF'F
  have hMF : M ≠ F := ne₁₃_of_btw hMF'F
  -- the remainder `F'F` is a part of `MF`, `M` preceding `F'`; lay it off inside `MF`
  have hEHMF : SegLt E H M F :=
    segLt_congr_left (segCong_trans' hF'FEC (segCong_symm hHcong))
      (segLt_congr_greater
        (segLt_flip_left ⟨F', ElemPlane.btw_symm hMF'F, segCong_refl F F'⟩)
        (ElemPlane.segCong_rev F M) hMF)
  obtain ⟨X, hMXF, hEHMX⟩ := hEHMF
  have hBMX : Btw B M X :=
    ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hMXF) (ElemPlane.btw_symm hBMF))
  have hBXBH : SegCong B X B H :=
    ElemPlane.cn2_seg hBMX hBEH (segCong_symm hBEBM) (segCong_symm hEHMX)
  have hBXF : Btw B X F :=
    ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hMXF) (ElemPlane.btw_symm hBMF))
  -- ── chain the two comparisons  [C.N. 2, in the form `exists_part_of_segCong`]
  obtain ⟨W, hBWX, hBGBW⟩ := exists_part_of_segCong (ne₁₂_of_btw hBXF) hBGH (segCong_symm hBXBH)
  exact ⟨W, btw_outer hBWX hBXF, hBGBW⟩

/--
**Proposition 1.21, sides clause, existence of the laid-out points** — so that
`prop_I_21_sides` is not vacuous.

Given the configuration there are points `F` and `G` realising the two layings-out: produce
`BA` beyond `A` [Post. 2] and transfer `AC` onto the production [`segment_transfer`], and the
same for `BD` and `DC`.  By uniqueness of transfer on a ray each is unique, so the
universally quantified form and this existential form say the same thing.
-/
theorem prop_I_21_sides_exists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P}
    (hB : InteriorAngle A B C D) (hA : InteriorAngle B A C D) :
    ∃ F G : P, Btw B A F ∧ SegCong A F A C ∧ Btw B D G ∧ SegCong D G D C ∧
      SegLt B G B F := by
  have hnc : ¬ Collinear A B C := notColl_of_interior hB
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨q, hAq, hBq⟩ := ElemPlane.post_1 hAB
  have hDq : ¬ On D q := (hB.1 q hBq hAq).1
  have hDB : D ≠ B := fun he => hDq (he ▸ hBq)
  obtain ⟨r, hAr, hCr⟩ := ElemPlane.post_1 hAC
  have hDr : ¬ On D r := (hA.2 r hAr hCr).1
  have hDC : D ≠ C := fun he => hDr (he ▸ hCr)
  obtain ⟨Z₁, hZ₁⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  obtain ⟨F, hFray, hFA, hFcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ₁) hAC
  obtain ⟨Z₂, hZ₂⟩ := ElemPlane.btw_extend (Ne.symm' hDB)
  obtain ⟨G, hGray, hGD, hGcong⟩ := segment_transfer (P := P) (ne₂₃_of_btw hZ₂) hDC
  have hBAF : Btw B A F := btw_of_onRay_extend hZ₁ hFray hFA
  have hBDG : Btw B D G := btw_of_onRay_extend hZ₂ hGray hGD
  exact ⟨F, G, hBAF, hFcong, hBDG, hGcong,
    prop_I_21_sides hB hA hBAF hFcong hBDG hGcong⟩

/--
**Proposition 1.21 — BOTH clauses, PROVED.**

> "If two internal straight-lines are constructed on one of the sides of a triangle, from
> its ends, the constructed straight-lines are less than the two remaining sides of the
> triangle, but encompass a greater angle."

The sides clause is `prop_I_21_sides` (laid out from `B`, see the file header); the angle
clause is `prop_I_21_angle` (`Elements/BookI_21_24_25.lean`).  Euclid's proposition is now
complete on this base.
-/
theorem prop_I_21 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D F G : P}
    (hB : InteriorAngle A B C D) (hA : InteriorAngle B A C D)
    (hF : Btw B A F) (hAF : SegCong A F A C)
    (hG : Btw B D G) (hDG : SegCong D G D C) :
    SegLt B G B F ∧ AngLt B A C B D C :=
  ⟨prop_I_21_sides hB hA hF hAF hG hDG, prop_I_21_angle hB hA⟩

end TwentyOne

/-! ############################################################################
    # §2  Propositions 1.39 and 1.40 — the converses of 1.37 and 1.38
    ############################################################################ -/

section ThirtyNineForty

variable {P : Type u} [ElemPlane P]

/--
**Props. 1.37/1.38 without their completing parallelograms, PENDING — taken as a named
hypothesis, not assumed as a field and not an `axiom`.**

> Triangles standing on equal bases of one of two parallel straight-lines, with their apexes
> on the other, are equal.

`prop_I_38` (`Elements/BookI_36_40.lean`) is exactly this statement *plus* two given
completing parallelograms `p₁ ∥ q₁`, `p₂ ∥ q₂` with their four vertices and their order on
`g`; `prop_I_37` is its same-base case.  Euclid draws those completions himself, by
Prop. 1.31 — but Prop. 1.31 gives the parallel and not its **meet** with `g`, and earlier
stages called that meet a Post.-5 obligation this repository had not discharged
(`REPORT-E19.md` §7).  **That is wrong, and this file says so twelve lines below**: the meet
follows from Def. 1.23 alone.  Stage E25 made it a theorem
(`lines_meet_of_not_parallel` / `exists_parallel_completion`,
`lines_meet_of_not_parallel` and `exists_parallel_completion`, now `Elements/Meet.lean`)
and stage E27 added the position fact (`parallelogram_completion_order`,
`Elements/BookI_diagram.lean`).  The debt named here
is therefore the *positional bookkeeping* only, not the meet.

The converses cannot carry the completions in their hypotheses, for the reason
`BookI_36_40.lean` §4 records: the second apex is *produced by the proof*, in the branch the
proposition is refuting, so nothing about it can be assumed in advance.  What can be named is
the completion-free statement itself, and that is `ApexHyp`.

**This is a genuine debt, and it is the whole debt of §2.**  It is not the conclusion of
either converse — it is Prop. 1.38, which Euclid proves and which this repository proves in
every configuration where the completions are given.  Discharging it needs only the meets:
`prop_I_31` gives the parallel to `AC` through `B`, that parallel is not parallel to `g` (it
would otherwise make `AC ∥ g` by Prop. 1.30, against `A` lying on both), and `Parallel` is
defined here as *distinct and not meeting* — so the meet exists.  What remains is the
positional bookkeeping (the four points in Euclid's order on `g`) which `prop_I_37` and
`prop_I_38` currently take as data.  Recorded for the stage that does it.

> **DISCHARGED (V6, work stream WS-A1).**  The stage that does it is this one.  `prop_I_38`
> (`Elements/BookI_36_40.lean`) now takes the two parallels, the two apexes, the two equal
> bases and nothing else: the completions are constructed
> (`exists_parallel_completion`, `Elements/Meet.lean`) and the positional bookkeeping is
> proved (`Elements/BookI_35_order.lean`).  `apexHyp_neutral` just below is `prop_I_38`
> eta-expanded, and **no proposition in this file carries the hypothesis any more**.  The
> abbreviation is kept, unchanged, as the name the audit ledgers and the C12 register cite.
-/
abbrev ApexHyp (P : Type u) [ElemPlane P] [ElemArea P] : Prop :=
  ∀ {g m : Line P} {X Y B C E F : P}, Parallel g m →
    On X g → On Y g → On B m → On C m → On E m → On F m →
    B ≠ C → E ≠ F → SegCong B C E F →
    FigEq ([X, B, C] : Fig P) [Y, E, F]

/--
**`ApexHyp` is a theorem** — it is Prop. 1.38, unrestricted, and nothing else.

Compare `prop_I_38` (`Elements/BookI_36_40.lean`): the two statements are the same up to the
names of the bound variables, so the discharge is an eta-expansion with no mathematical
content of its own.  That is the point — the debt `ApexHyp` recorded was never a missing
theorem but a missing *generality*, and work stream WS-A1 supplied it at Props. 1.35–1.38.

Carries `[ElemAreaHalves P]`, which Prop. 1.38 needs for "the halves of equal things are
equal"; that class is the only addition to the signatures of Props. 1.39 and 1.40 below,
which lose the named hypothesis in exchange.
-/
theorem apexHyp_neutral [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P] : ApexHyp P :=
  fun hpar hXg hYg hBm hCm hEm hFm hBC hEF hbase =>
    prop_I_38 hpar hXg hYg hBm hCm hEm hFm hBC hEF hbase

/-- AUXILIARY.  Two points of a parallel to `m` name a straight-line parallel to `m`
[`line_unique`].  This is what turns the conclusion "`D` stands on the parallel through `A`"
into Euclid's own "`AD` is parallel to `BC`". -/
theorem parallel_of_both_on {g m n : Line P} {A D : P}
    (hpar : Parallel g m) (hAg : On A g) (hDg : On D g) (hAD : A ≠ D)
    (hAn : On A n) (hDn : On D n) : Parallel n m :=
  ElemPlane.line_unique hAD hAn hDn hAg hDg ▸ hpar

/--
AUXILIARY — **the converse argument of Props. 1.39 and 1.40, stated once.**

Euclid proves I.39 and I.40 by one and the same argument (his I.39 is I.40's proof with the
two bases coinciding), and until V4/WS-H this repository expressed that by having the
numbered `prop_I_39` call the numbered `prop_I_40` — which made 1.39 → 1.40 a forward
proposition edge, one of the two direct rows of `tools/forward-edges.ledger`.  The shared
argument now lives here, unnumbered; `prop_I_40` is this theorem verbatim and `prop_I_39` is
its equal-bases instantiation, so neither numbered proposition's closure contains the other.
**No statement changed** (`docs/PLAN-V4.md` D3(ii)).

The triangles are `ABC` on the base `BC` and `DEF` on the equal base `EF`, both bases lying
on `m`; `g` is the parallel to `m` through the apex `A`, and `D` is on the same side of `m`
as `A`.  The conclusion is that `D` too stands on `g` — whence, by `parallel_of_both_on`,
the straight-line `AD` is parallel to `m`, which is Euclid's own words.

**Euclid's proof, followed.**  Suppose `D` were not on `g`.  Join `ED`; that straight-line
meets `g`, at `G` say — for if it did not it would be *parallel* to `g` (Def. 1.23 is
"distinct, and not meeting", so this needs no meet-postulate), hence parallel to `m` or equal
to it [Prop. 1.30], and it is neither, `E` lying on `m` and `D` off it.  Now `AGB…`: the
triangles `ABC` and `GEF` stand on the equal bases `BC`, `EF` with both apexes on `g`, so
they are equal [`ApexHyp` — Prop. 1.38 without its completions; see the doc-comment there].
Hence `GEF` is equal to `DEF`.  But `G` and `D` are on one side of `m` — `G` lies on `g`,
which does not meet `m` — so `E` does not fall between them, and one of `G`, `D` therefore
falls strictly inside the other's cevian from `F`: the one triangle is a *part* of the other,
and "the greater is equal to the lesser, which is impossible" [C.N. 5,
`not_figEq_tri_of_btw_apex`].

**Consumes** `[ElemParallel P]` — through Prop. 1.30 alone, and Prop. 1.30 *is* a form of the
parallel postulate, so this is expected and correct for a converse.  Plus `[ElemArea P]`,
`[ElemAreaCN5 P]` (its second proposition-level consumer), `[ElemAreaHalves P]` (through
Prop. 1.38, which replaced the named `apex` at V6) and the inherited `sss` (`sss` and `bis`,
until stage V4's WS-E2 discharged the latter).  **No named hypothesis.**
-/
theorem apex_on_parallel_of_figEq [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaCN5 P] [ElemAreaHalves P]
    {g m : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hAg : On A g)
    (hBm : On B m) (hCm : On C m) (hEm : On E m) (hFm : On F m)
    (hBC : B ≠ C) (hEF : E ≠ F) (hbase : SegCong B C E F)
    (hside : SameSide m A D)
    (heq : FigEq ([A, B, C] : Fig P) [D, E, F]) :
    On D g := by
  by_contra hDg
  have hAm : ¬ On A m := hside.1
  have hDm : ¬ On D m := hside.2.1
  have hEg : ¬ On E g := fun h => hpar.2 ⟨E, h, hEm⟩
  have hED : E ≠ D := fun he => hDm (he ▸ hEm)
  obtain ⟨k, hEk, hDk⟩ := ElemPlane.post_1 hED
  -- the straight-line `ED` meets `g`: it is not parallel to it  [Def. 1.23, Prop. 1.30]
  have hkne : k ≠ g := by rintro rfl; exact hEg hEk
  have hmeet : ∃ X : P, On X k ∧ On X g := by
    by_contra hno
    rcases prop_I_30 ⟨hkne, hno⟩ (parallel_symm hpar) with he | hp
    · exact hDm (he ▸ hDk)
    · exact hp.2 ⟨E, hEk, hEm⟩
  obtain ⟨G, hGk, hGg⟩ := hmeet
  have hGm : ¬ On G m := fun h => hpar.2 ⟨G, hGg, h⟩
  have hGE : G ≠ E := fun he => hGm (he ▸ hEm)
  have hGD : G ≠ D := fun he => hDg (he ▸ hGg)
  -- the two triangles on the equal bases, both apexes on `g`  [Prop. 1.38, completion-free]
  have hchain : FigEq ([G, E, F] : Fig P) [D, E, F] :=
    figEq_trans (figEq_symm (apexHyp_neutral hpar hAg hGg hBm hCm hEm hFm hBC hEF hbase)) heq
  have hFEG : FigEq ([F, E, G] : Fig P) [F, E, D] :=
    figEq_trans (figEq_reverse ([F, E, G] : Fig P))
      (figEq_trans hchain (figEq_symm (figEq_reverse ([F, E, D] : Fig P))))
  -- the two apexes are on one side of `m`, so `E` does not fall between them
  have hncFED : ¬ Collinear F E D := fun ⟨l, hFl, hEl, hDl⟩ =>
    hDm (ElemPlane.line_unique (Ne.symm' hEF) hFl hEl hFm hEm ▸ hDl)
  have hncFEG : ¬ Collinear F E G := fun ⟨l, hFl, hEl, hGl⟩ =>
    hGm (ElemPlane.line_unique (Ne.symm' hEF) hFl hEl hFm hEm ▸ hGl)
  have hsideAG : SameSide m A G := by
    by_cases he : A = G
    · exact he ▸ sameSide_refl hAm
    exact ⟨hAm, hGm, fun ⟨X, hXm, hAXG⟩ => hpar.2 ⟨X, onMid_of_btw hAXG hAg hGg, hXm⟩⟩
  have hsideGD : SameSide m G D := sameSide_trans (sameSide_symm hsideAG) hside
  rcases ElemPlane.btw_total hEk hGk hDk (Ne.symm' hGE) hGD hED with hb | hb | hb
  · exact not_figEq_tri_of_btw_apex hncFED hb hFEG
  · exact hsideGD.2.2 ⟨E, hEm, hb⟩
  · exact not_figEq_tri_of_btw_apex hncFEG hb (figEq_symm hFEG)

/--
**Proposition 1.40.**

> Equal triangles standing on equal bases, and on the same side, are also between the same
> parallels.

The proposition **is** `apex_on_parallel_of_figEq` above, whose doc-comment carries Euclid's
proof, the configuration reading and the consumption ledger; the statement here is
unchanged, and this is the declaration the edition and the designation register cite for
Prop. 1.40.
-/
theorem prop_I_40 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaCN5 P] [ElemAreaHalves P]
    {g m : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hAg : On A g)
    (hBm : On B m) (hCm : On C m) (hEm : On E m) (hFm : On F m)
    (hBC : B ≠ C) (hEF : E ≠ F) (hbase : SegCong B C E F)
    (hside : SameSide m A D)
    (heq : FigEq ([A, B, C] : Fig P) [D, E, F]) :
    On D g :=
  apex_on_parallel_of_figEq hpar hAg hBm hCm hEm hFm hBC hEF hbase hside heq

/--
**Proposition 1.39.**

> Equal triangles standing on the same base, and on the same side, are also between the same
> parallels.

The same-base case, and Euclid argues it the same way (his own proof of I.39 is the special
case of I.40's with the two bases coinciding).  `g` is the parallel to `m` through `A`; the
conclusion is that `D` stands on `g`, i.e. that `AD` is parallel to `BC`
[`parallel_of_both_on`].

The shared argument is `apex_on_parallel_of_figEq`, taken here at `E := B`, `F := C` with
`SegCong B C B C` by reflexivity.  It is **not** taken from the numbered `prop_I_40`: that
call was a forward proposition edge (1.39 → 1.40) and V4/WS-H removed it by factoring, with
no change to either statement.

Carries the same named hypothesis `apex` as `prop_I_40`; see `ApexHyp`.
-/
theorem prop_I_39 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaCN5 P] [ElemAreaHalves P]
    {g m : Line P} {A B C D : P}
    (hpar : Parallel g m) (hAg : On A g) (hBm : On B m) (hCm : On C m) (hBC : B ≠ C)
    (hside : SameSide m A D)
    (heq : FigEq ([A, B, C] : Fig P) [D, B, C]) :
    On D g :=
  apex_on_parallel_of_figEq hpar hAg hBm hCm hBm hCm hBC hBC (segCong_refl B C)
    hside heq

end ThirtyNineForty

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and nothing
else; the semantic guard is `Elements/Model.lean`.  **Post.-5 neutrality** of §1 is readable
off the signatures: no declaration in §1 carries `[ElemParallel P]`. -/

/-- info: 'Elements.prop_I_21_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_21_sides

/--
info: 'Elements.prop_I_21_sides_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_I_21_sides_exists

/-- info: 'Elements.prop_I_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_21

/--
info: 'Elements.parallel_of_both_on' does not depend on any axioms
-/
#guard_msgs in
#print axioms parallel_of_both_on

/--
info: 'Elements.apex_on_parallel_of_figEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms apex_on_parallel_of_figEq

/-- info: 'Elements.prop_I_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_40

/-- info: 'Elements.prop_I_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_39

/-- info: 'Elements.apexHyp_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apexHyp_neutral

end Elements
