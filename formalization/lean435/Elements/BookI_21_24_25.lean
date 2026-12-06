module

public import Elements.BookI_18_21
public import Elements.BookI_AngTri0
public import Elements.BookI_19_21
public import Elements.BookI_16_18
public import Elements.BookI_12_22_23

@[expose] public section


/-!
# Book I, Propositions 21, 24, 25 — closing the angle-magnitude gaps

Stage E12.  The three propositions left open in the neutral core.

The whole file rests on one new result, proved in §1 and recorded here as this stage's
finding:

> **Right-hand substitution of `AngCong` into `AngLt`, and hence TRANSITIVITY of `AngLt`,
> are THEOREMS of this base.**

`ElemAngleCN5`'s doc-comment, `REPORT-E8.md` §5, `REPORT-E10.md` §5 and `REPORT-E11.md` §6
all record them as underivable, each on the same ground: transporting `AngLt`'s interior
witness across a congruence looks like the *uniqueness* clause of angle transfer
(Hilbert III.4), which `prop_I_23` cannot supply.  That reading is too pessimistic, and the
reason is precise: **uniqueness would be needed only to recognise a witness one is handed.
It is not needed to build one.**  Given `∠abc < ∠def` and `∠def ≅ ∠ghi`, one does not have
to identify which ray inside `∠ghi` copies the given interior ray of `∠def`; one *lays out*
a congruent triangle on the arms of `∠ghi` (segment transfer), carries the crossbar point of
`∠def` into it as a point of the corresponding base (C.N. 2 for segments, via
`exists_part_of_segCong`), and reads the copied angle off SAS.  No ray is ever recognised;
one is constructed.  See `angLt_congr_right`.

Transitivity then follows by nesting the constructed witness (`interiorAngle_nest`), and
with transitivity in hand Euclid's own proofs of I.21 (angle clause), I.24 and I.25 go
through essentially verbatim.

* `angLt_congr_right`, `angLt_trans` — **PROVED** (§1).
* `prop_I_21_angle` — **PROVED** (§2).  **The sides clause of I.21 is not in this file**; it
  is `prop_I_21_sides` (`Elements/BookI_39_40.lean`, stage E24), and `prop_I_21` (same file)
  is Euclid's proposition entire.  See "Disclosed narrowing" below, whose stage-E12 reason
  for the split is **refuted** there.
* `prop_I_24` — **PROVED** (§3), *including* the repair of the gap in Euclid's own proof.
* `prop_I_25` — **PROVED** (§4), unconditionally: the angle trichotomy it needs is now the
  theorem `angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`), fed by `sss`.

## Disclosed narrowing — I.21 is HALF proved *in this file*, and this is said loudly

**Scope, and a correction.**  Euclid's I.21 has two clauses, and only the angle clause is in
this file (`prop_I_21_angle`, and its name says so).  Euclid's proposition is nevertheless
**complete on this base**: the sides clause is `prop_I_21_sides`
(`Elements/BookI_39_40.lean`) and the two together are `prop_I_21` (same file), both at
stage E24.

> **THE DIAGNOSIS BELOW WAS WRONG WHEN IT WAS WRITTEN — flagged, not silently rewritten.**
> It says the sides clause needs "an ordered-magnitude layer on segments modulo congruence
> (`DESIGN.md` §5.5's Book V seam), which this base deliberately does not have".  It does
> not.  `Elements/BookI_39_40.lean`'s header calls that judgement **"too pessimistic"** and
> its §1 discussion gives the accounting: the clause "costs **no new principle whatever**: C.N. 2,
> C.N. 3, Prop. 1.20 and uniqueness of transfer, all already in the base".  All four were in
> the base at stage E12, and this file imports every one of them.
>
> The mistake was in the *rendering*, not the mathematics.  The clause was read as a
> comparison of two sums laid along **different** rays, which would indeed want an ordered
> magnitude.  Laid out instead **from the same point `B`** — produce `BA` to `F` with
> `AF ≅ AC`, produce `BD` to `G` with `DG ≅ DC` — the clause is literally `SegLt B G B F`,
> whose own definition is Euclid's "the less is equal to a part of the greater" and needs no
> common ray.  Euclid's two "add equals to both sides" steps become one comparison settled on
> a single ray and one settled by **subtraction** (C.N. 3).  Nothing was added to the base.
>
> The three-term-sum observation below is a correct description of *Euclid's own* proof.
> The inference drawn from it — that the clause is therefore unreachable — is what is wrong.
> The stage-E12 text follows unchanged and is otherwise unreviewed.

The reason for the split, as recorded at stage E12, is
`REPORT-E10.md` §5's, unchanged by anything in this file: Euclid's proof of the sum clause
passes through a **three**-term sum (`BA + AE + EC`) and adds equals to both sides twice.
`SumSegGt` is a two-term laying-out and `diff_lt_of_sum_gt` does not iterate; closing the
clause needs an ordered-magnitude layer on segments modulo congruence (`DESIGN.md` §5.5's
Book V seam), which this base deliberately does not have.  Inventing segment addition is
forbidden, and a hypothesis restating the clause would be worthless.  So half of I.21 is
here and half is not, and the file does not pretend otherwise.

*End of the stage-E12 text.*  The half that was not here is now `prop_I_21_sides`, and no
segment addition was invented to get it — see the box above.

## Post.-5 neutrality

**No declaration in this file takes `[ElemParallel P]`**, and that is readable off every
signature below.  I.21, I.24 and I.25 are neutral geometry.  Everything quantifying over
triangles carries `[ElemDim P]`.  No `axiom` command, no `sorry`, no metric, no distance,
no segment addition.

## Named hypotheses

* `sss : SSSHyp P` — inherited, not introduced: it comes in through `prop_I_16_*` and
  `prop_I_18` (Prop. 1.8 is underivable here, `PLAN-I7-I8.md` §6).
* `bis : EquidistOffLineHyp P` — **no longer**: it came in by the same route until stage V4,
  when WS-E2 discharged it for the whole development (`Elements/BookI_Equidist.lean` §0).
  `[ElemAngleCN5 P]` in the signatures below is what took its place.
* `atri : AngTotalityHyp P` — **no longer**: discharged by `angTrichotomy_raw`
  (`Elements/BookI_AngTri0.lean`) from `sss` and `triIneqHyp`.  The abbreviation
  `AngTotalityHyp` is kept in §4 as a name for the statement.

## Sources

Statements checked against `vendor/fitzpatrick/Book01`, Props. 1.21, 1.24, 1.25, and
restated in this base's vocabulary.  Prop. 1.24's known defect (the configuration Euclid
reads off his figure does not always hold) is repaired here, not assumed; see §3.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ############################################################################
    # §0  Collinearity and interiority conveniences
    ############################################################################ -/

section Aux

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  Swap the first two points of a collinear triple. -/
private theorem coll₁₂' {A B C : P} (h : Collinear A B C) : Collinear B A C :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

/-- AUXILIARY.  Reverse a collinear triple. -/
private theorem coll₁₃' {A B C : P} (h : Collinear A B C) : Collinear C B A :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

/-- AUXILIARY.  **Move the third point of a triple along the line of the first and third.**
If `A ≠ X` and `A`, `C`, `X` are collinear, then `¬ Collinear A B C` gives
`¬ Collinear A B X`.  The step "the cut point lies off the third side" that every
cut-the-longer-side argument reads off the diagram. -/
private theorem notColl_third {A B C X : P} (hAX : A ≠ X)
    (hcol : Collinear A C X) (hnc : ¬ Collinear A B C) : ¬ Collinear A B X := by
  intro hc
  obtain ⟨l, hAl, hBl, hXl⟩ := hc
  obtain ⟨g, hAg, hCg, hXg⟩ := hcol
  have : l = g := ElemPlane.line_unique hAX hAl hXl hAg hXg
  exact hnc ⟨g, hAg, this ▸ hBl, hCg⟩

end Aux

/-! ############################################################################
    # §1  The angle-magnitude toolkit: right substitution, and transitivity
    ############################################################################ -/

section Toolkit

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY.  **Nesting of angle interiors.**  If `Z` is interior to `∠ghi` and `Y` is
interior to `∠ghZ`, then `Y` is interior to `∠ghi`.

Euclid reads this off the figure.  Here: crossbar runs `h→Z` down to a point `Z'` of `gi`;
`Y` is interior to `∠ghZ'` too (interiority is a property of the ray), so crossbar runs
`h→Y` down to a point `W` of `gZ'`; and `Btw g W Z'` with `Btw g Z' i` gives `Btw g W i`
by **outer transitivity of betweenness** (`btw_outer`, stage E10).  A point of the base is
interior to the opposite angle, and `Y` is on the ray `h→W`.
-/
theorem interiorAngle_nest [ElemDim P] [ElemAngles P] {g h i Z Y : P}
    (hZ : InteriorAngle g h i Z) (hY : InteriorAngle g h Z Y) : InteriorAngle g h i Y := by
  have hncghi : ¬ Collinear g h i := notColl_of_interior hZ
  have hncghZ : ¬ Collinear g h Z := notColl_of_interior hY
  have hgh : g ≠ h := ne₁₂_of_not_collinear hncghi
  obtain ⟨p, hgp, hhp⟩ := ElemPlane.post_1 hgh
  have hZh : Z ≠ h := fun he => (hZ.1 p hhp hgp).1 (he ▸ hhp)
  have hYh : Y ≠ h := fun he => (hY.1 p hhp hgp).1 (he ▸ hhp)
  -- crossbar on the outer angle
  obtain ⟨Z', hgZ'i, hrayZ⟩ := ElemAngles.crossbar hZ
  have hZ'h : Z' ≠ h := by
    intro he
    obtain ⟨m, hgm, hZ'm, him⟩ := ElemPlane.btw_collinear hgZ'i
    exact hncghi ⟨m, hgm, he ▸ hZ'm, him⟩
  -- `Y` is interior to `∠ghZ'` as well
  have hY' : InteriorAngle g h Z' Y := interiorAngle_arm' hY hrayZ hZ'h hZh
  obtain ⟨W, hgWZ', hrayY⟩ := ElemAngles.crossbar hY'
  have hgWi : Btw g W i := btw_outer hgWZ' hgZ'i
  have hWh : W ≠ h := by
    intro he
    obtain ⟨m, hgm, hWm, him⟩ := ElemPlane.btw_collinear hgWi
    exact hncghi ⟨m, hgm, he ▸ hWm, him⟩
  have hWint : InteriorAngle g h i W :=
    interiorAngle_symm (interiorAngle_of_btw (fun hc => hncghi hc.perm₂₃) hgWi)
  -- `Y` lies on the ray `h→W`
  exact interiorAngle_of_onRay hWint (onRay_swap hrayY hWh) hYh

/--
**TRANSITIVITY OF `AngLt` — a THEOREM.**

`∠abc < ∠def` and `∠def < ∠ghi` give `∠abc < ∠ghi`.

Refused as an assumption at stage E2 and recorded as underivable ever since; it is a
corollary of `angLt_congr_right`.  The witness `Z` interior to `∠ghi` with `∠def ≅ ∠ghZ`
turns the first hypothesis into `∠abc < ∠ghZ` by right substitution, whose own witness `Y`
is interior to `∠ghZ` — and `interiorAngle_nest` puts it inside `∠ghi`.

Euclid uses exactly this at I.21, I.24 and I.25, citing nothing; it is one of the
magnitude principles he never states.
-/
theorem angLt_trans [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngles P] {a b c d e f g h i : P}
    (h₁ : AngLt a b c d e f) (h₂ : AngLt d e f g h i) : AngLt a b c g h i := by
  obtain ⟨Z, hZint, hZcong⟩ := h₂
  have hncghi : ¬ Collinear g h i := notColl_of_interior hZint
  have hgh : g ≠ h := ne₁₂_of_not_collinear hncghi
  obtain ⟨p, hgp, hhp⟩ := ElemPlane.post_1 hgh
  have hncghZ : ¬ Collinear g h Z := by
    intro hc
    obtain ⟨l, hgl, hhl, hZl⟩ := hc
    have : l = p := ElemPlane.line_unique hgh hgl hhl hgp hhp
    exact (hZint.1 p hhp hgp).1 (this ▸ hZl)
  obtain ⟨Y, hYint, hYcong⟩ := angLt_congr_right hncghZ h₁ hZcong
  exact ⟨Y, interiorAngle_nest hZint hYint, hYcong⟩

end Toolkit

/-! ############################################################################
    # §2  Proposition 1.21 — the angle clause
    ############################################################################ -/

section TwentyOne

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.21, angle clause — PROVED.**

> "If two internal straight-lines are constructed on one of the sides of a triangle, from
> its ends, the constructed straight-lines … encompass a greater angle than the base."

For a point `D` inside the triangle `ABC` — rendered, as Euclid's figure requires and as
this base can say, by `D` being interior to the angle at `B` **and** interior to the angle
at `A` — the angle `∠BDC` is greater than `∠BAC`.

Euclid's proof verbatim.  Produce `BD` to meet `AC`; crossbar on the angle at `B` supplies
the meeting point `E` with `Btw A E C`, and interiority at `A` is what puts `D` *strictly
between* `B` and `E` rather than beyond `E` (that step is Euclid's diagram).  Then `∠BEC`
is an exterior angle of `ABE` and `∠BDC` an exterior angle of `DEC`, so I.16 twice gives
`∠BAC < ∠BEC < ∠BDC`, and `angLt_trans` closes the chain.

**The sum clause `BD + DC < BA + AC` is not here** — see the file header.
-/
theorem prop_I_21_angle [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D : P}
    (hB : InteriorAngle A B C D) (hA : InteriorAngle B A C D) :
    AngLt B A C B D C := by
  have hnc : ¬ Collinear A B C := notColl_of_interior hB
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  obtain ⟨q, hAq, hBq⟩ := ElemPlane.post_1 hAB
  have hDq : ¬ On D q := (hB.1 q hBq hAq).1
  have hDB : D ≠ B := fun he => hDq (he ▸ hBq)
  obtain ⟨r, hAr, hCr⟩ := ElemPlane.post_1 hAC
  have hDr : ¬ On D r := (hA.2 r hAr hCr).1
  have hBr : ¬ On B r := fun h => hnc ⟨r, hAr, h, hCr⟩
  -- crossbar: produce `BD` to the side `AC`
  obtain ⟨E, hAEC, hrayE⟩ := ElemAngles.crossbar hB
  have hEA : E ≠ A := Ne.symm' (ne₁₂_of_btw hAEC)
  have hEC : E ≠ C := ne₂₃_of_btw hAEC
  have hEr : On E r := onMid_of_btw hAEC hAr hCr
  -- `D` is strictly between `B` and `E`
  have hBDE : Btw B D E := by
    rcases hrayE with he | he | hb | hb
    · exact absurd (he ▸ hEr) hBr
    · exact absurd (he ▸ hEr) hDr
    · exact absurd ⟨E, hEr, ElemPlane.btw_symm hb⟩ (hA.2 r hAr hCr).2.2
    · exact hb
  have hDE : D ≠ E := ne₂₃_of_btw hBDE
  -- the two triangles the exterior-angle theorem is applied to
  have hncBAE : ¬ Collinear B A E := by
    intro hc
    obtain ⟨l, hBl, hAl, hEl⟩ := hc
    have : l = r := ElemPlane.line_unique (Ne.symm' hEA) hAl hEl hAr hEr
    exact hBr (this ▸ hBl)
  have hncCED : ¬ Collinear C E D := by
    intro hc
    obtain ⟨l, hCl, hEl, hDl⟩ := hc
    have : l = r := ElemPlane.line_unique (Ne.symm' hEC) hCl hEl hCr hEr
    exact hDr (this ▸ hDl)
  -- `∠BAC < ∠BEC`  [I.16 on triangle `ABE`, side `AE` produced to `C`]
  have s1 : AngLt B A C C E B :=
    angLt_congr_left (prop_I_16_adjacent hncBAE hAEC)
      (angCong_flip_right (angCong_flip_left
        (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hAEC) hEA))))
  -- `∠BEC < ∠BDC`  [I.16 on triangle `CED`, side `ED` produced to `B`]
  have s2 : AngLt C E B B D C :=
    angLt_congr_left (prop_I_16_adjacent hncCED (ElemPlane.btw_symm hBDE))
      (angCong_flip_right (angCong_flip_left
        (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hBDE))
          hDE))))
  exact angLt_trans s1 s2

end TwentyOne

/-! ############################################################################
    # §3  Proposition 1.24 — and the repair of Euclid's own figure
    ############################################################################ -/

section TwentyFour

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY (the heart of I.24).  **Laid-out form.**  In a triangle `ABC`, let `Y` be a point
of the base and let `Z` be the point of the ray `A→Y` **beyond** `Y` with `AZ ≅ AC`.  Then
`BZ < BC`.

This is Euclid's closing chain, in the configuration he draws:
`∠BCZ < ∠ACZ ≅ ∠AZC < ∠BZC` (the outer two by C.N. 5 for angles, the middle by I.5 on the
isosceles triangle `ACZ`), then I.19.  The chaining is where every previous attempt stopped;
it is `angLt_congr_right` and `angLt_trans` of §1.
-/
private theorem I24_laid_out [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C Y Z : P}
    (hnc : ¬ Collinear A B C) (hBYC : Btw B Y C) (hAYZ : Btw A Y Z)
    (hAZ : SegCong A Z A C) : SegLt B Z B C := by
  have hYZ : Y ≠ Z := ne₂₃_of_btw hAYZ
  have hAZne : A ≠ Z := ne₁₃_of_btw hAYZ
  have hYC : Y ≠ C := ne₂₃_of_btw hBYC
  have hBC : B ≠ C := ne₁₃_of_btw hBYC
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  have hYl : On Y l := onMid_of_btw hBYC hBl hCl
  have hAl : ¬ On A l := fun h => hnc ⟨l, h, hBl, hCl⟩
  obtain ⟨g, hAg, hYg, hZg⟩ := ElemPlane.btw_collinear hAYZ
  have hZl : ¬ On Z l := by
    intro hZl
    have : l = g := ElemPlane.line_unique hYZ hYl hZl hYg hZg
    exact hAl (this ▸ hAg)
  have hncBCZ : ¬ Collinear B C Z := by
    intro hc
    obtain ⟨m, hBm, hCm, hZm⟩ := hc
    have : m = l := ElemPlane.line_unique hBC hBm hCm hBl hCl
    exact hZl (this ▸ hZm)
  have hncAZC : ¬ Collinear A Z C := by
    intro hc
    obtain ⟨m, hAm, hZm, hCm⟩ := hc
    have hmg : m = g := ElemPlane.line_unique hAZne hAm hZm hAg hZg
    have : g = l := ElemPlane.line_unique hYC hYg (hmg ▸ hCm) hYl hCl
    exact hAl (this ▸ hAg)
  -- I.5 on the isosceles triangle `ACZ`
  have hI5 : AngCong A C Z A Z C :=
    prop_I_5 (fun hc => hncAZC hc.perm₂₃) (segCong_symm hAZ)
  -- `∠ZCB < ∠ZCA`: `B` is on the ray `C→Y`, and `Y` is inside the angle
  have hlt1 : AngLt Z C B Z C A :=
    cn5_angLt_of_interior
      (interiorAngle_of_onRay (interiorAngle_of_btw hncAZC hAYZ)
        (Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hBYC)))) hBC)
  -- `∠CZA < ∠CZB`: `A` is on the ray `Z→Y`, and `Y` is inside the angle
  have hlt2 : AngLt C Z A C Z B :=
    cn5_angLt_of_interior
      (interiorAngle_of_onRay (interiorAngle_of_btw hncBCZ hBYC)
        (Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hAYZ)))) hAZne)
  -- the chain
  have hstep : AngLt Z C B C Z A :=
    angLt_congr_right (fun hc => hncAZC (coll₁₃' hc)) hlt1
      (angCong_flip_right (angCong_flip_left hI5))
  have hfin : AngLt B C Z C Z B :=
    angLt_congr_left (angLt_trans hstep hlt2) (ElemPlane.angCong_rev Z C B)
  exact prop_I_19 (fun hc => hncBCZ hc.perm₂₃) hfin

/--
AUXILIARY.  **Prop. 1.24 under Simson's condition** `AB ≤ AC` — i.e. the side of the
triangle that carries the laid-out ray is not the greater one.

This condition is the repair of the **defect in Euclid's own proof**, which is real
mathematics and not a formalization artefact (Simson; Heath's note ad loc.).  Euclid reads
off his figure that the copied point falls beyond the base; with the copied arm short
relative to the other it falls *inside* the triangle and all three of his angle comparisons
reverse.  Here the position is not read off a figure but **proved**: with `AB ≤ AC`, the
exterior-angle theorem and I.18/I.5 give `∠ACY < ∠AYC` for every point `Y` of the base,
hence `AY < AC` by I.19, hence — the laid-off point `Z` having `AZ ≅ AC` — `Btw A Y Z`.
That is exactly the configuration `I24_laid_out` needs.
-/
private theorem I24_half [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hncABC : ¬ Collinear A B C) (hncDEF : ¬ Collinear D E F)
    (hABDE : SegCong A B D E) (hACDF : SegCong A C D F)
    (hle : ¬ SegLt A C A B) (hlt : AngLt E D F B A C) : SegLt E F B C := by
  have hABne : A ≠ B := ne₁₂_of_not_collinear hncABC
  have hACne : A ≠ C := ne₁₃_of_not_collinear hncABC
  obtain ⟨X, hXint, hXcong⟩ := hlt
  obtain ⟨Y, hBYC, hrayY⟩ := ElemAngles.crossbar hXint
  have hBY : B ≠ Y := ne₁₂_of_btw hBYC
  have hYC : Y ≠ C := ne₂₃_of_btw hBYC
  have hBC : B ≠ C := ne₁₃_of_btw hBYC
  obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
  have hYl : On Y l := onMid_of_btw hBYC hBl hCl
  have hAl : ¬ On A l := fun h => hncABC ⟨l, h, hBl, hCl⟩
  have hAY : A ≠ Y := fun he => hAl (he ▸ hYl)
  have hncABY : ¬ Collinear A B Y := by
    intro hc
    obtain ⟨m, hAm, hBm, hYm⟩ := hc
    have : m = l := ElemPlane.line_unique hBY hBm hYm hBl hYl
    exact hAl (this ▸ hAm)
  have hncAYC : ¬ Collinear A Y C := by
    intro hc
    obtain ⟨m, hAm, hYm, hCm⟩ := hc
    have : m = l := ElemPlane.line_unique hYC hYm hCm hYl hCl
    exact hAl (this ▸ hAm)
  -- the transferred angle survives the move onto the ray `A→Y`
  have hYA : Y ≠ A := Ne.symm' hAY
  have hcongY : AngCong E D F B A Y :=
    angCong_trans' hXcong
      (angCong_flip_right (angCong_flip_left (ElemAngleArm.arm hrayY hYA)))
  -- `AY < AC`  [Simson's step]
  have hABC_lt : AngLt A B C C Y A :=
    angLt_congr_left (prop_I_16_adjacent hncABY hBYC)
      (angCong_flip_right (angCong_flip_left
        (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid hBYC) (Ne.symm' hBY)))))
  have hACB_lt : AngLt A C B C Y A := by
    rcases segLt_trichotomy (P := P) hABne hACne with h | h | h
    · exact angLt_trans (prop_I_18 hncABC h) hABC_lt
    · exact angLt_congr_left hABC_lt (prop_I_5 hncABC h)
    · exact absurd h hle
  have hAYAC : SegLt A Y A C :=
    prop_I_19 hncAYC
      (angLt_congr_left hACB_lt
        (angCong_flip_right (angCong_flip_left
          (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hBYC)) hYC))))
  -- lay `AC` off on the ray `A→Y`; it lands beyond `Y`
  obtain ⟨Z, hZray, hZA, hZcong⟩ := segment_transfer (P := P) hAY hACne
  have hAYZ : Btw A Y Z := by
    rcases hZray with he | he | hb | hb
    · exact absurd he hZA
    · rw [he] at hZcong; exact absurd hAYAC (not_segLt_of_segCong hZcong)
    · exact absurd (segLt_congr_right (P := P) (Ne.symm' hZA) hAYAC (segCong_symm hZcong))
        (fun hlt' => segLt_asymm ⟨Z, hb, segCong_refl A Z⟩ hlt')
    · exact hb
  -- the congruent triangle, and the laid-out comparison
  have hncABZ : ¬ Collinear A B Z := by
    refine notColl_third (Ne.symm' hZA) ?_ hncABY
    obtain ⟨m, hAm, hYm, hZm⟩ := ElemPlane.btw_collinear hAYZ
    exact ⟨m, hAm, hYm, hZm⟩
  have hBAZ : AngCong B A Z E D F :=
    angCong_symm (angCong_trans' hcongY
      (angCong_flip_right (angCong_flip_left (ElemAngleArm.arm hZray hZA))))
  have hsas := ElemSAS.sas hncABZ hncDEF hABDE (segCong_trans' hZcong hACDF) hBAZ
  exact segLt_congr_left hsas.1
    (I24_laid_out hncABC hBYC hAYZ hZcong)

/--
**Proposition 1.24 — PROVED.**

> "If two triangles have two sides equal to two sides, respectively, but have one of the
> angles enclosed by the equal straight-lines greater than the other, then they will also
> have the base greater than the base."

`AB ≅ DE`, `AC ≅ DF` and `∠EDF < ∠BAC` give `EF < BC`.

The statement is Euclid's, unweakened.  The proof is his, with the **gap in it repaired**:
`I24_half` proves it when `AB` is not the greater of the two equal pairs, and the two arms
at each vertex may be exchanged — `angLt_congr_right` is what makes the exchange legitimate
in `AngLt`, whose definition is not symmetric in the arms of the greater angle — so the
remaining case is the same theorem with the labels swapped.
-/
theorem prop_I_24 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hncABC : ¬ Collinear A B C) (hncDEF : ¬ Collinear D E F)
    (hABDE : SegCong A B D E) (hACDF : SegCong A C D F)
    (hlt : AngLt E D F B A C) : SegLt E F B C := by
  by_cases hle : SegLt A C A B
  · have h1 : ¬ Collinear A C B := fun hc => hncABC hc.perm₂₃
    have h2 : ¬ Collinear D F E := fun hc => hncDEF hc.perm₂₃
    have hCAB : ¬ Collinear C A B := fun ⟨m, h₁, h₂, h₃⟩ => hncABC ⟨m, h₂, h₃, h₁⟩
    have hlt' : AngLt F D E C A B :=
      angLt_congr_left (angLt_congr_right hCAB hlt (ElemPlane.angCong_rev B A C))
        (ElemPlane.angCong_rev E D F)
    have hkey : SegLt F E C B :=
      I24_half h1 h2 hACDF hABDE (fun h => segLt_asymm hle h) hlt'
    have hBC : B ≠ C := ne₁₃_of_not_collinear (fun hc => hncABC (coll₁₂' hc))
    exact segLt_congr_right (P := P) hBC (segLt_flip_left hkey)
      (ElemPlane.segCong_rev C B)
  · exact I24_half hncABC hncDEF hABDE hACDF hle hlt

end TwentyFour

/-! ############################################################################
    # §4  Proposition 1.25
    ############################################################################ -/

section TwentyFive

variable {P : Type u} [ElemPlane P]

/--
**Angle trichotomy** — two genuine angles compare in exactly one of the three ways.

**PROVED**, and no longer a hypothesis: `angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`)
gives this statement (up to re-association of the `Or`) from `sss` and `tri`.  `prop_I_25`
below discharges it on the spot.  The historical argument for naming it is kept below,
because it names precisely the piece — a side-controlled angle transfer — that
`prop_I_23_two_sided` had to supply.

**Why it was a hypothesis and not a theorem here.**  Its segment analogue
(`segLt_trichotomy`) is a theorem because segment transfer is a theorem *with* a uniqueness
clause: `segment_transfer` lands the copy on a named ray and `onRay_cong_unique` pins it
there, so ray trichotomy decides the comparison.  For angles this base has `prop_I_23`
(transfer, existence only) and its own `DISCLOSED NARROWING`: the circle–circle intersection
it is built from returns two points with no way to name one, so the copy of `∠EDF` at `A` on
the ray `A→B` cannot be required to fall on the same side of `AB` as `C`.  Without side
control there is no ray to run trichotomy on.

Note what this hypothesis is **not**: it is not I.25 in disguise, and it is not
`angLt_trans` or `angLt_congr_right` (both are theorems, §1).  It is the *totality* half of
angle comparison; `ElemAngleCN5` already supplies the exclusivity half.  Discharging it
needed a side-controlled angle transfer — supplied, from Euclid's own materials, by
`prop_I_23_two_sided`.
-/
abbrev AngTotalityHyp (P : Type u) [ElemPlane P] : Prop :=
  ∀ {a b c d e f : P}, ¬ Collinear a b c → ¬ Collinear d e f →
    AngLt a b c d e f ∨ AngCong a b c d e f ∨ AngLt d e f a b c

/--
**Proposition 1.25 — PROVED, unconditionally** (from `sss` only).

> "If two triangles have two sides equal to two sides, respectively, but have the base
> greater than the base, then they will also have one of the angles enclosed by the equal
> straight-lines greater than the other."

`AB ≅ DE`, `AC ≅ DF` and `EF < BC` give `∠EDF < ∠BAC`.

Euclid's proof exactly: trichotomy on the two angles, the equal case killed by I.4 and the
reversed case by I.24.  All three ingredients are theorems: the trichotomy is
`angTrichotomy_raw` (`Elements/BookI_AngTri0.lean`), assumption-free since V6/WS-B1–B2.
-/
theorem prop_I_25 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B C D E F : P}
    (hncABC : ¬ Collinear A B C) (hncDEF : ¬ Collinear D E F)
    (hABDE : SegCong A B D E) (hACDF : SegCong A C D F)
    (hlt : SegLt E F B C) : AngLt E D F B A C := by
  have hEDF : ¬ Collinear E D F := fun hc => hncDEF (coll₁₂' hc)
  have hBAC : ¬ Collinear B A C := fun hc => hncABC (coll₁₂' hc)
  rcases angTrichotomy_raw hEDF hBAC with h | h | h
  · exact absurd hlt (not_segLt_of_segCong
      (ElemSAS.sas hncDEF hncABC (segCong_symm hABDE) (segCong_symm hACDF) h).1)
  · exact h
  · exact (segLt_asymm hlt
      (prop_I_24 hncDEF hncABC (segCong_symm hABDE) (segCong_symm hACDF) h)).elim

end TwentyFive

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these results, and nothing
else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.angLt_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms angLt_trans

/-- info: 'Elements.prop_I_21_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_21_angle

/-- info: 'Elements.prop_I_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_24

/-- info: 'Elements.prop_I_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_25

end Elements
