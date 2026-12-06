module

public import Elements.BookI

@[expose] public section


/-!
# Proposition 1.7 — the uniqueness of the two-circle apex

Everything here is **proved**; this file adds no assumptions.  What it *consumes* that
earlier files did not is the stage-E6 strengthening of `ElemAngleCN5`: its single field is
now the exclusivity of angle comparison (`angLt_asymm`) rather than C.N. 5's diagonal, and
`prop_I_7` is that strengthening's **first** consumer.  (It was written "first and only";
"only" has since lapsed — `angLt_asymm` is also consumed by `prop_I_19`
(`Elements/BookI_19_21.lean`), by `diagonal_sep` (`Elements/BookI_30_34.lean`) and twice in
`Elements/BookI_diagram.lean`.)  The diagonal
survives as the
theorem `ElemAngleCN5.cn5_ang`, so no earlier proof changed.

> **Prop. 1.7.**  On the same straight-line, from its two ends, two other straight-lines
> equal respectively to two given ones cannot be constructed meeting at two *different*
> points on the same side.  Contrapositive, and the form proved here: if `A ≠ B` lie on `l`,
> if `C` and `D` are on the same side of `l`, and if `AC ≅ AD` and `BC ≅ BD`, then `C = D`.

**No configuration hypothesis.**  `REPORT-E1b2.md` §3 concluded that I.7 is blocked because
Euclid's figure — `B` interior to `∠ACD` — does not follow from his hypotheses.  The first
half of that is right and is re-proved below (Case S is exactly the figure he omits, and
his own chain does fail there); the conclusion is not.  The configuration *dichotomy* does
follow, from `sameSide_or_sep` applied to the line `CD`, and each branch has a valid chain:
Euclid's own for the branch he draws, Heath's/Simson's supplementary-angle route for the
branch he does not.

## Layout

* §1 the auxiliary layer — five lemmas whose intended home is `Elements/Order.lean`
  (this stage does not own that file; see the note there).
* §2 the two non-collinearity preliminaries and the case split.
* §3 Case NS (`SameSide (CD) A B`): the dichotomy at a vertex, the impossibility of the two
  "mixed" combinations, and Euclid's chain.
* §4 Case S (`Sep (CD) A B`): Heath's chain through the two supplements.
* §5 the assembly.

Postulate-5 neutrality: nothing here takes `[ElemParallel P]`.
-/

namespace Elements

universe u

/-! ############################################################################
    # §1  The auxiliary layer
    #
    # INTENDED HOME: `Elements/Order.lean`, beside the plane-separation toolkit
    # these lemmas extend.  They are here because stage E6 does not own that
    # file; promote them verbatim when the two files are next touched together.
    ############################################################################ -/

section Aux

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  `Sep` is symmetric. -/
theorem sep_symm {l : Line P} {A B : P} (h : Sep l A B) : Sep l B A :=
  ⟨h.2.1, h.1, by obtain ⟨X, hX, hb⟩ := h.2.2; exact ⟨X, hX, ElemPlane.btw_symm hb⟩⟩

/-- AUXILIARY (A4).  **Two points separated from a common third are on one side.**  If `g`
separates `A` from `B` and `A` from `C`, then `B` and `C` are on the same side of `g`.
`two_sides` followed by `sameSide_or_sep`; it is the working form in which Case S and
Case NS both consume the "a line has at most two sides" field. -/
theorem sameSide_of_sep_of_sep {g : Line P} {A B C : P}
    (h₁ : Sep g A B) (h₂ : Sep g A C) : SameSide g B C := by
  rcases sameSide_or_sep h₁.2.1 h₂.2.1 with hs | hsep
  · exact hs
  · exact absurd hsep.2.2 (ElemPlane.two_sides h₁.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2)

/-- AUXILIARY (A1).  **The arms of an angle may be exchanged in `InteriorAngle`.**  The
definition is the conjunction of the two arm conditions, and swapping the arms swaps them.
Needed constantly below, because `cn5_angLt_of_interior` reads off the part sharing the
*first* arm: which arm one wants dictates whether this swap is applied. -/
theorem interiorAngle_symm {A C B X : P} (h : InteriorAngle A C B X) :
    InteriorAngle B C A X := ⟨h.2, h.1⟩

/-- AUXILIARY (A3).  **`InteriorAngle` from two chosen lines.**  The definition quantifies
over *all* lines through the vertex and an arm point; to supply it one collapses the two
`∀`s with `line_unique`.  That is the single most repeated step of Prop. 1.7, so it is
written once here.  (`Order.interiorAngle_of_btw` builds its `∀`s by hand; this generalises
the idiom.) -/
theorem interiorAngle_mk {A C B X : P} {g h : Line P} (hAC : A ≠ C) (hBC : B ≠ C)
    (hCg : On C g) (hAg : On A g) (hCh : On C h) (hBh : On B h)
    (h₁ : SameSide g X B) (h₂ : SameSide h X A) : InteriorAngle A C B X := by
  constructor
  · intro k hCk hAk
    have hkg : k = g := ElemPlane.line_unique hAC hAk hCk hAg hCg
    subst hkg; exact h₁
  · intro k hCk hBk
    have hkh : k = h := ElemPlane.line_unique hBC hBk hCk hBh hCh
    subst hkh; exact h₂

/-- AUXILIARY (A2).  **Interiority is a property of the ray, not of the point.**  If `X` is
interior to `∠ACB` and `Y` is a non-vertex point of the ray `C→X`, then `Y` is interior too.
For each of the two lines through the vertex: `sameSide_of_onRay` puts `Y` on `X`'s side,
and `sameSide_trans` finishes.  The work is the off-line obligations, which are read off the
hypothesis's own `SameSide`s together with `line_unique`. -/
theorem interiorAngle_of_onRay {A C B X Y : P} (h : InteriorAngle A C B X)
    (hray : OnRay C X Y) (hYC : Y ≠ C) : InteriorAngle A C B Y := by
  -- `X ≠ C`: the vertex is on both lines of the definition, `X` is on neither.
  have key : ∀ (k : Line P), On C k → ¬ On X k → SameSide k Y X := by
    intro k hCk hXk
    have hXC : X ≠ C := fun he => hXk (he ▸ hCk)
    obtain ⟨n, hCn, hXn⟩ := ElemPlane.post_1 (Ne.symm' hXC)
    have hYn : On Y n := on_of_onRay hray (Ne.symm' hXC) hCn hXn
    have hYk : ¬ On Y k := by
      intro hYk
      have : n = k := ElemPlane.line_unique hYC hYn hCn hYk hCk
      exact hXk (this ▸ hXn)
    exact sameSide_of_onRay hCk hray hYC hXk hYk
  refine ⟨fun k hCk hAk => ?_, fun k hCk hBk => ?_⟩
  · have hs := h.1 k hCk hAk
    exact sameSide_trans (key k hCk hs.1) hs
  · have hs := h.2 k hCk hBk
    exact sameSide_trans (key k hCk hs.1) hs

/-! ### (A5) Angle-token normalisation

`AngCong` is a relation on six *points*; the chains of §3 and §4 need its two angles' arms
in a particular order, and shuffling them by hand drowns the chains in `angCong_trans'`.
Both flips are pure C.N. 1 plus `angCong_rev`. -/

/-- AUXILIARY (A5).  Exchange the arms of the *left* angle. -/
theorem angCong_flip_left {A B C D E F : P} (h : AngCong A B C D E F) : AngCong C B A D E F :=
  angCong_trans' (ElemPlane.angCong_rev C B A) h

/-- AUXILIARY (A5).  Exchange the arms of the *right* angle. -/
theorem angCong_flip_right {A B C D E F : P} (h : AngCong A B C D E F) : AngCong A B C F E D :=
  angCong_trans' h (ElemPlane.angCong_rev D E F)

end Aux

/-! ############################################################################
    # §2  The preliminaries: the two apex triangles are genuine
    ############################################################################ -/

section Prelim

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY (P1/P2).  **An end of the base is not collinear with the two apexes.**  If `A` is
on `l`, the apexes `C ≠ D` are on the same side of `l`, and `AC ≅ AD`, then `A`, `C`, `D` do
not lie on one line.

Euclid never contemplates the degenerate figure; here it is dispatched without touching the
angle layer.  Of the three orders `btw_total` allows on a line through `A`, `C`, `D`: the
middle-`A` case makes `l` cross `CD`, against `SameSide l C D`; each of the other two makes
one of `AC`, `AD` a proper part of the other, against C.N. 5 for segments
(`Basic.not_segLt_of_segCong`).
-/
theorem apex_not_collinear {l : Line P} {A C D : P} (hAl : On A l)
    (hAC : A ≠ C) (hAD : A ≠ D) (hCD : C ≠ D) (hss : SameSide l C D)
    (hA : SegCong A C A D) : ¬ Collinear A C D := by
  intro hcol
  obtain ⟨g, hAg, hCg, hDg⟩ := hcol
  rcases ElemPlane.btw_total hCg hAg hDg (Ne.symm' hAC) hAD hCD with hb | hb | hb
  · exact hss.2.2 ⟨A, hAl, hb⟩
  · exact not_segLt_of_segCong hA ⟨C, hb, segCong_refl A C⟩
  · exact not_segLt_of_segCong (segCong_symm hA)
      ⟨D, ElemPlane.btw_symm hb, segCong_refl A D⟩

end Prelim

/-! ############################################################################
    # §3  Case NS — the line `CD` does not separate `A` from `B`
    #
    # This is Euclid's own figure.  Nothing in this section consumes the
    # circles or arm-invariance: Case NS is a self-contained, cheaper theorem.
    ############################################################################ -/

section CaseNS

variable {P : Type u} [ElemPlane P]

/--
**Claim NS-1: the dichotomy at a vertex.**  With `m` the line `CD` not separating `A` from
`B`, either `B` is interior to `∠ACD` or `A` is interior to `∠BCD`.

This is the step `REPORT-E1b2.md` §3 judged unavailable — Euclid's figure assumed rather
than derived.  It *is* derivable, and the argument is the plane-separation toolkit alone.
The second conjunct of either conclusion is the case hypothesis itself; so the content is
the first, and only one branch has any: if `A`, `D` are separated by `CB` *and* `B`, `D` by
`CA`, produce `DC` beyond `C` to `D'`.  Then `two_sides` (twice) puts `D'` on `B`'s side of
`CA` and on `A`'s side of `CB`, i.e. `D'` interior to `∠ACB`; `crossbar` sends the ray
`C→D'` across `AB`; and that crossing point lies on `m`, so `m` separates `A` from `B`
after all.
-/
theorem prop_I_7_dichotomy [ElemDim P] [ElemAngles P] {m : Line P} {A B C D : P}
    (hCD : C ≠ D) (hCm : On C m) (hDm : On D m)
    (hncABC : ¬ Collinear A B C) (hncACD : ¬ Collinear A C D) (hncBCD : ¬ Collinear B C D)
    (hs : SameSide m A B) :
    InteriorAngle A C D B ∨ InteriorAngle B C D A := by
  have hAC : A ≠ C := ne₁₂_of_not_collinear hncACD
  have hBC : B ≠ C := ne₁₂_of_not_collinear hncBCD
  obtain ⟨ca, hCca, hAca⟩ := ElemPlane.post_1 (Ne.symm' hAC)
  obtain ⟨cb, hCcb, hBcb⟩ := ElemPlane.post_1 (Ne.symm' hBC)
  have hBca : ¬ On B ca := fun h => hncABC ⟨ca, hAca, h, hCca⟩
  have hDca : ¬ On D ca := fun h => hncACD ⟨ca, hAca, hCca, h⟩
  have hAcb : ¬ On A cb := fun h => hncABC ⟨cb, h, hBcb, hCcb⟩
  have hDcb : ¬ On D cb := fun h => hncBCD ⟨cb, hBcb, hCcb, h⟩
  by_cases h1 : SameSide ca B D
  · exact Or.inl (interiorAngle_mk hAC (Ne.symm' hCD) hCca hAca hCm hDm h1 (sameSide_symm hs))
  by_cases h2 : SameSide cb A D
  · exact Or.inr (interiorAngle_mk hBC (Ne.symm' hCD) hCcb hBcb hCm hDm h2 hs)
  exfalso
  have hsep1 : Sep ca B D := (sameSide_or_sep hBca hDca).resolve_left h1
  have hsep2 : Sep cb A D := (sameSide_or_sep hAcb hDcb).resolve_left h2
  -- produce `DC` beyond `C`
  obtain ⟨D', hD'⟩ := ElemPlane.btw_extend (Ne.symm' hCD)
  have hCD' : C ≠ D' := ne₂₃_of_btw hD'
  have hD'm : On D' m := on₃_of_btw hD' hDm hCm
  have hD'ca : ¬ On D' ca := fun h => hDca (on₃_of_btw (ElemPlane.btw_symm hD') h hCca)
  have hD'cb : ¬ On D' cb := fun h => hDcb (on₃_of_btw (ElemPlane.btw_symm hD') h hCcb)
  -- `two_sides`, twice
  have s1 : SameSide ca B D' :=
    sameSide_of_sep_of_sep (sep_symm hsep1) (sep_of_btw hCca hDca hD'ca hD')
  have s2 : SameSide cb A D' :=
    sameSide_of_sep_of_sep (sep_symm hsep2) (sep_of_btw hCcb hDcb hD'cb hD')
  have hint : InteriorAngle A C B D' :=
    interiorAngle_mk hAC hBC hCca hAca hCcb hBcb (sameSide_symm s1) (sameSide_symm s2)
  obtain ⟨X, hAXB, hray⟩ := ElemAngles.crossbar hint
  exact hs.2.2 ⟨X, on_of_onRay hray hCD' hCm hD'm, hAXB⟩

/--
**Claim NS-3: `B` cannot be interior at both apexes.**  If `B` is interior to `∠ACD` and to
`∠ADC`, then `B` is interior to the angle at `A` of the triangle `ACD` — *by definition and
with no work*: the two conjuncts wanted at `A` are, respectively, the first conjuncts of the
two hypotheses.  `crossbar` then sends the ray `A→B` across `CD`, and that crossing point is
on `l`, against `SameSide l C D`.

Applied twice below: as stated, and with `A` and `B` exchanged (killing "`A` interior at
both apexes"), the hypotheses of Prop. 1.7 being symmetric in `A`, `B`.
-/
theorem prop_I_7_both_absurd [ElemAngles P] {l : Line P} {A B C D : P}
    (hAB : A ≠ B) (hAl : On A l) (hBl : On B l) (hss : SameSide l C D)
    (h₁ : InteriorAngle A C D B) (h₂ : InteriorAngle A D C B) : False := by
  have hint : InteriorAngle C A D B :=
    ⟨fun g hAg hCg => h₁.1 g hCg hAg, fun g hAg hDg => h₂.1 g hDg hAg⟩
  obtain ⟨W, hCWD, hray⟩ := ElemAngles.crossbar hint
  exact hss.2.2 ⟨W, on_of_onRay hray hAB hAl hBl, hCWD⟩

/--
**Euclid's chain, with the "much greater" step removed.**  Given that `B` is interior to
`∠ACD` and `A` is interior to `∠BDC`, the two isosceles triangles `ACD` and `BCD` produce a
pair of angles each less than the other.

Euclid: "since `AC` is equal to `AD`, the angle `ACD` is equal to `ADC` [Prop. 1.5]. Thus
`ADC` is greater than `DCB`. Thus `CDB` is much greater than `DCB`. … the very thing is
absurd."  His "much greater" is a transitivity of angle comparison, which this base does
not have and must not assume.  It is *replaced* here by a second left-substitution
(`angLt_congr_left`, which consumes nothing), landing the two comparisons on the single
pair `∠CDB` versus `∠DCA` — where **`ElemAngleCN5.angLt_asymm`** closes it.  That trade is
the whole reason the field was strengthened; see its doc-comment.

Consumes `[ElemDim] [ElemSAS]` (via `prop_I_5`) and `[ElemAngleCN5]` — no circles, no
arm-invariance, no crossbar.
-/
theorem prop_I_7_ns_chain [ElemDim P] [ElemSAS P] [ElemAngleCN5 P] {A B C D : P}
    (hncACD : ¬ Collinear A C D) (hncBCD : ¬ Collinear B C D)
    (hA : SegCong A C A D) (hB : SegCong B C B D)
    (h₁ : InteriorAngle A C D B) (h₂ : InteriorAngle B D C A) : False := by
  have n1 : AngLt D C B D C A := cn5_angLt_of_interior (interiorAngle_symm h₁)
  have n2 : AngLt C D A C D B := cn5_angLt_of_interior (interiorAngle_symm h₂)
  have n3 : AngCong A C D A D C := prop_I_5 hncACD hA
  have n4 : AngCong B C D B D C := prop_I_5 hncBCD hB
  have n5 : AngLt C D B D C A :=
    angLt_congr_left n1 (angCong_flip_right (angCong_flip_left n4))
  have n6 : AngLt D C A C D B :=
    angLt_congr_left n2 (angCong_symm (angCong_flip_right (angCong_flip_left n3)))
  exact ElemAngleCN5.angLt_asymm n5 n6

end CaseNS

/-! ############################################################################
    # §4  Case S — the line `CD` separates `A` from `B`
    #
    # The figure Euclid never draws, and the subject of Heath's long note at
    # I.7: one apex lies INSIDE the triangle on the other.  Euclid's own chain
    # genuinely fails here (REPORT-E1b2 §3 was right about that); the chain
    # below is Heath's/Simson's, through the two supplements.
    ############################################################################ -/

section CaseS

variable {P : Type u} [ElemPlane P]

/--
**Case S, one half: `D` inside the triangle `ABC`.**  The crossing point `X` of `AB` with
the line `CD` satisfies `Btw X D C`, i.e. `D` lies between the base and `C`.

The chain (Heath, after Simson).  Produce `AC` beyond `C` to `E` and `AD` beyond `D` to `F`.
Then

* `D` is interior to `∠ACB` (`interiorAngle_of_btw` at `X`, moved along the ray `C→X` to
  `D`), hence also interior to the angle at `A`; `crossbar` there gives the foot `Pp` on
  `BC` with `Btw A D Pp`;
* `B` is interior to `∠ECD` — the supplement at `C` — because `B` and `D` are on one side of
  `CA` (previous item) and `B` and `E` are on one side of `CD` (`two_sides`, both being
  separated from `A`);
* `F` is interior to `∠BDC` — the supplement at `D` — by the same `two_sides` move together
  with the transit `F` → `Pp` → `C` along the line `DB`.

So `∠DCB < ∠DCE` and `∠CDF < ∠CDB`.  But `∠DCE ≅ ∠CDF` (the supplements of the equal base
angles of the isosceles `ACD` — `prop_I_5_under_base`) and `∠DCB ≅ ∠CDB` (`prop_I_5` on the
isosceles `BCD`), so after two left-substitutions the pair `∠CDB`, `∠DCE` is each less than
the other: **`angLt_asymm`**.

Stated with all its points explicit and instantiated twice at Prop. 1.7 — once as written,
once with `C` and `D` exchanged, which is the other half (`Btw X C D`, i.e. `C` inside the
triangle `ABD`).
-/
theorem prop_I_7_s_chain [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P]
    {l m : Line P} {A B C D X : P}
    (hAB : A ≠ B) (hAl : On A l) (hBl : On B l) (hss : SameSide l C D)
    (hCm : On C m) (hDm : On D m) (hAm : ¬ On A m)
    (hncABC : ¬ Collinear A B C) (hncABD : ¬ Collinear A B D)
    (hncACD : ¬ Collinear A C D) (hncBCD : ¬ Collinear B C D)
    (hA : SegCong A C A D) (hB : SegCong B C B D)
    (hsep : Sep m A B) (hAXB : Btw A X B) (hXDC : Btw X D C) : False := by
  have hAC : A ≠ C := ne₁₂_of_not_collinear hncACD
  have hAD : A ≠ D := ne₁₃_of_not_collinear hncACD
  have hBC : B ≠ C := ne₁₂_of_not_collinear hncBCD
  have hBD : B ≠ D := ne₁₃_of_not_collinear hncBCD
  have hDC : D ≠ C := ne₂₃_of_btw hXDC
  have hCD : C ≠ D := Ne.symm' hDC
  -- the three lines of the figure through the apexes
  obtain ⟨ca, hCca, hAca⟩ := ElemPlane.post_1 (Ne.symm' hAC)
  obtain ⟨cb, hCcb, hBcb⟩ := ElemPlane.post_1 (Ne.symm' hBC)
  obtain ⟨db, hDdb, hBdb⟩ := ElemPlane.post_1 (Ne.symm' hBD)
  have hAcb : ¬ On A cb := fun h => hncABC ⟨cb, h, hBcb, hCcb⟩
  have hCdb : ¬ On C db := fun h => hncBCD ⟨db, hBdb, h, hDdb⟩
  -- S1: `D` is interior to `∠ACB`
  have hS1 : InteriorAngle B C A D :=
    interiorAngle_of_onRay (interiorAngle_of_btw hncABC hAXB)
      (onRay_of_btw_mid (ElemPlane.btw_symm hXDC)) hDC
  have hsCA : SameSide ca D B := hS1.2 ca hCca hAca
  have hsCB : SameSide cb D A := hS1.1 cb hCcb hBcb
  -- S2: `D` is interior to the angle at `A`; S3: the foot `Pp` on `BC`, with `Btw A D Pp`
  have hS2 : InteriorAngle B A C D :=
    interiorAngle_mk (Ne.symm' hAB) (Ne.symm' hAC) hAl hBl hAca hCca (sameSide_symm hss) hsCA
  obtain ⟨Pp, hBPpC, hrayPp⟩ := ElemAngles.crossbar hS2
  have hPpcb : On Pp cb := onMid_of_btw hBPpC hBcb hCcb
  have hADPp : Btw A D Pp := by
    rcases hrayPp with he | he | hb | hb
    · exact absurd (he ▸ hPpcb) hAcb
    · exact absurd (he ▸ hPpcb) hsCB.1
    · exact absurd ⟨Pp, hPpcb, ElemPlane.btw_symm hb⟩ hsCB.2.2
    · exact hb
  -- S4: the two productions
  obtain ⟨E, hACE⟩ := ElemPlane.btw_extend hAC
  obtain ⟨F, hADF⟩ := ElemPlane.btw_extend hAD
  have hEm : ¬ On E m := fun h => hAm (on₃_of_btw (ElemPlane.btw_symm hACE) h hCm)
  have hFm : ¬ On F m := fun h => hAm (on₃_of_btw (ElemPlane.btw_symm hADF) h hDm)
  -- S5: `B` is interior to the supplement `∠ECD`
  have hS5 : InteriorAngle E C D B :=
    interiorAngle_mk (Ne.symm' (ne₂₃_of_btw hACE)) hDC hCca (on₃_of_btw hACE hAca hCca)
      hCm hDm (sameSide_symm hsCA)
      (sameSide_of_sep_of_sep hsep (sep_of_btw hCm hAm hEm hACE))
  -- S6: `F` is interior to `∠BDC` — the one step Heath's note really costs
  have hsdbPpC : SameSide db Pp C :=
    sameSide_of_btw_end (ElemPlane.btw_symm hBPpC) hBdb hCdb
  have hFdb : ¬ On F db := fun h =>
    hncABD ⟨db, on₃_of_btw (ElemPlane.btw_symm hADF) h hDdb, hBdb, hDdb⟩
  have hS6 : InteriorAngle B D C F :=
    interiorAngle_mk hBD hCD hDdb hBdb hDm hCm
      (sameSide_trans
        (sameSide_of_onRay hDdb (onRay_of_btw_of_btw hADPp hADF)
          (Ne.symm' (ne₂₃_of_btw hADF)) hsdbPpC.1 hFdb)
        hsdbPpC)
      (sameSide_symm (sameSide_of_sep_of_sep hsep (sep_of_btw hDm hAm hFm hADF)))
  -- the chain
  have s1 : AngLt D C B D C E := cn5_angLt_of_interior (interiorAngle_symm hS5)
  have s2 : AngLt C D F C D B := cn5_angLt_of_interior (interiorAngle_symm hS6)
  have s4 : AngCong D C E C D F :=
    angCong_flip_right (angCong_flip_left (prop_I_5_under_base hncACD hA hACE hADF))
  have s5 : AngCong B C D B D C := prop_I_5 hncBCD hB
  have s6 : AngLt C D B D C E :=
    angLt_congr_left s1 (angCong_flip_right (angCong_flip_left s5))
  have s7 : AngLt D C E C D B := angLt_congr_left s2 (angCong_symm s4)
  exact ElemAngleCN5.angLt_asymm s6 s7

end CaseS

/-! ############################################################################
    # §5  Proposition 1.7
    ############################################################################ -/

section Assembly

variable {P : Type u} [ElemPlane P]

/--
**Proposition 1.7.**

> "On the same straight-line, two other straight-lines equal, respectively, to two (given)
> straight-lines (which meet) cannot be constructed (meeting) at a different point on the
> same side (of the straight-line), but having the same ends as the given straight-lines."

Contrapositive, which is the form proved: if `A ≠ B` lie on `l`, if `C` and `D` lie on the
same side of `l`, and if `AC ≅ AD` and `BC ≅ BD`, then `C = D`.

**No configuration hypothesis, and none is hidden in the premises.**  `SameSide l C D`
already carries `¬ On C l` and `¬ On D l`, so the two "genuine triangle" conditions come
free (`Order.not_collinear_of_off_line`); `l` is carried as a parameter only to keep
`line_unique` bookkeeping out of the statement.

**The case analysis** (`m` is the line `CD`, legitimate because the proof is a reductio):

* `SameSide m A B` — Euclid's own figure.  §3's dichotomy, applied at `C` and again at `D`,
  leaves four combinations; the two in which the *same* point is interior at both apexes die
  by `crossbar` at that point (`prop_I_7_both_absurd`), and the two survivors are mirror
  images under `A ↔ B`, both settled by Euclid's chain (`prop_I_7_ns_chain`).
* `Sep m A B` — the figure Euclid omits and Heath's note discusses.  The crossing point `X`
  of `AB` cannot lie between `C` and `D` (it is on `l`), so one apex lies inside the
  triangle on the other, and `prop_I_7_s_chain` applies — once as stated, once with `C` and
  `D` exchanged.

**What the proof consumes, and the one thing that is new.**  `[ElemDim]` (throughout the
order toolkit), `[ElemAngles]` (crossbar, three times), `[ElemSAS]` (via `prop_I_5`),
`[ElemAngleArm] [ElemCircleRay] [ElemCircleCircle]` (via `prop_I_5_under_base`, Case S
only), and `[ElemAngleCN5]` — **in its stage-E6 strengthened form**.  This proposition is
the **first** consumer of that strengthening (it was "the sole consumer" when written; later
stages added more — see the file header): both chains end on `angLt_asymm`, and the diagonal
C.N. 5 that sufficed up to Prop. 1.14 does not suffice here.  The trade is disclosed in
`ElemAngleCN5`'s doc-comment: one Block B exclusivity principle in place of Euclid's C.N. 5
*plus* his unstated transitivity of "greater than".

**Post. 5 neutrality**: no `[ElemParallel P]`.

**What this does NOT discharge**: `EquidistOffLineHyp` (`Elements/BookI_Equidist.lean` §0;
declared in `Elements/BookI_09_12.lean` when this was written) asserts non-collinearity
in the degenerate branch where an apex lies *on* the base line, which `SameSide l C D`
excludes; I.7 therefore leaves `SSSHyp` and Props. I.9–I.11 exactly as they were.  *(Stage
V4: that hypothesis is no longer carried by anything — WS-E2 discharged it at its two
application sites through `equidist_off_line`.  I.7 is still not the route by which it
falls.)*
-/
theorem prop_I_7 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngles P] [ElemAngleArm P] [ElemAngleCN5 P]
    {l : Line P} {A B C D : P} (hAB : A ≠ B) (hAl : On A l) (hBl : On B l)
    (hss : SameSide l C D) (hA : SegCong A C A D) (hB : SegCong B C B D) : C = D := by
  by_contra hne
  have hCl : ¬ On C l := hss.1
  have hDl : ¬ On D l := hss.2.1
  have hncABC : ¬ Collinear A B C := not_collinear_of_off_line hAB hAl hBl hCl
  have hncABD : ¬ Collinear A B D := not_collinear_of_off_line hAB hAl hBl hDl
  have hncBAC : ¬ Collinear B A C := not_collinear_of_off_line (Ne.symm' hAB) hBl hAl hCl
  have hncBAD : ¬ Collinear B A D := not_collinear_of_off_line (Ne.symm' hAB) hBl hAl hDl
  -- P1/P2: neither end of the base is collinear with the two apexes
  have hncACD : ¬ Collinear A C D :=
    apex_not_collinear hAl (ne₁₃_of_not_collinear hncABC) (ne₁₃_of_not_collinear hncABD)
      hne hss hA
  have hncBCD : ¬ Collinear B C D :=
    apex_not_collinear hBl (ne₁₃_of_not_collinear hncBAC) (ne₁₃_of_not_collinear hncBAD)
      hne hss hB
  have hncADC : ¬ Collinear A D C := fun h => hncACD h.perm₂₃
  have hncBDC : ¬ Collinear B D C := fun h => hncBCD h.perm₂₃
  -- the line `CD`, and the case split on it
  obtain ⟨m, hCm, hDm⟩ := ElemPlane.post_1 hne
  have hAm : ¬ On A m := fun h => hncACD ⟨m, h, hCm, hDm⟩
  have hBm : ¬ On B m := fun h => hncBCD ⟨m, h, hCm, hDm⟩
  rcases sameSide_or_sep hAm hBm with hs | hsep
  · -- Case NS: Euclid's figure
    rcases prop_I_7_dichotomy hne hCm hDm hncABC hncACD hncBCD hs with h1 | h1 <;>
      rcases prop_I_7_dichotomy (Ne.symm' hne) hDm hCm hncABD hncADC hncBDC hs
        with h2 | h2
    · exact prop_I_7_both_absurd hAB hAl hBl hss h1 h2
    · exact prop_I_7_ns_chain hncACD hncBCD hA hB h1 h2
    · exact prop_I_7_ns_chain hncBCD hncACD hB hA h1 h2
    · exact prop_I_7_both_absurd (Ne.symm' hAB) hBl hAl hss h1 h2
  · -- Case S: the figure Euclid omits
    obtain ⟨X, hXm, hAXB⟩ := hsep.2.2
    have hXl : On X l := onMid_of_btw hAXB hAl hBl
    have hXC : X ≠ C := fun he => hCl (he ▸ hXl)
    have hXD : X ≠ D := fun he => hDl (he ▸ hXl)
    rcases ElemPlane.btw_total hCm hXm hDm (Ne.symm' hXC) hXD hne with hb | hb | hb
    · exact hss.2.2 ⟨X, hXl, hb⟩
    · exact prop_I_7_s_chain hAB hAl hBl (sameSide_symm hss) hDm hCm hAm hncABD hncABC
        hncADC hncBDC (segCong_symm hA) (segCong_symm hB) hsep hAXB hb
    · exact prop_I_7_s_chain hAB hAl hBl hss hCm hDm hAm hncABC hncABD hncACD hncBCD
        hA hB hsep hAXB (ElemPlane.btw_symm hb)

end Assembly

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.prop_I_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_7

/-- info: 'Elements.prop_I_7_ns_chain' does not depend on any axioms -/
#guard_msgs in
#print axioms prop_I_7_ns_chain

/-- info: 'Elements.prop_I_7_s_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_7_s_chain

end Elements
