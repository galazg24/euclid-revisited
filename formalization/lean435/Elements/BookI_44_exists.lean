module

public import Elements.BookI_42_exists

@[expose] public section


/-!
# Book I, Proposition 1.44 as a construction — the existential form

Work stream **WS-A3** of `docs/PLAN-V6.md`.  `prop_I_44_exists` is **new at V6**: no form of
it existed in the frozen V5 tree.  What existed was `prop_I_44_of_I43`
(`Elements/BookI_43_45.lean`), `prop_I_44` (`Elements/BookI_43_44.lean`) and
`prop_I_44_median` (`Elements/BookI_38_median.lean`) — three theorems that receive Euclid's
completed diagram, receive Prop. 1.42's parallelogram as a `FigEq` premise, and receive the
applied angle as a premise too.  This file receives none of that: the given straight-line
`AB`, the given triangle `XYZ` and the given angle are the whole input.

## The construction

Euclid's own.  His letters are kept, so that his text can be read against the proof.

1. **Halve the given triangle** at the mid-point `E₀` of `YZ` [Props. 1.10, 1.38]; the
   triangle is *double* the half-triangle `XE₀Z`.
2. **Transfer that half-triangle** to the given straight-line: produce `AB` beyond `B`
   [Post. 2] and construct, on the ray so obtained, a triangle `A'BE` congruent to `XE₀Z`
   [Prop. 1.22, `exists_congruent_triangle_on_ray` below].  This is where Euclid says "*and
   let it have been placed so that `BE` is on a straight-line with `AB`*": the placing is a
   congruent re-construction, not a motion.
3. **Prop. 1.42 at `B`**: the parallelogram `BEFG` — here `G`, `F` in Euclid's letters, `Ge`,
   `Fe` in the proof — double the triangle `A'BE`, hence equal to `XYZ`, standing on `BE` in
   the given angle `∠GBE` (`exists_parallelogram_double_of_triangle`,
   `Elements/BookI_42_exists.lean`).
4. **`AH` parallel to `BG`** through `A` [Prop. 1.31], meeting the straight-line `FG` at `H`.
5. **`HB` produced meets `FE` produced at `K`.**  Euclid cites **Postulate 5** here, and this
   is the one place in Book I besides Prop. 1.29 where he does.  It is not needed: `HB` meets
   `FE` because they are distinct and non-parallel, which is Def. 1.23 through Prop. 1.30
   (`lines_meet_of_not_parallel`, `Elements/Meet.lean`) — the same reduction that
   `exists_parallel_completion` already makes.  What Postulate 5 would have bought in
   addition, the *side* on which the meet falls, is proved below from plane separation
   instead: see §"the five orders".
6. **`KL` parallel to `EA`** through `K` [Prop. 1.31], with `HA` and `GB` produced to meet it
   at `L` and `M`.
7. `HLKF` is a parallelogram with diagonal `HK`; `LABM` and `BEFG` are its two complements,
   hence equal [Prop. 1.43]; and `∠ABM` is vertically opposite `∠GBE` [Prop. 1.15], hence is
   the given angle [`prop_I_44_of_I43`].

## The five orders

`prop_I_43` asks for five betweennesses — `Btw H B K`, `Btw H G F`, `Btw H A L`, `Btw F E K`,
`Btw L M K` — and `prop_I_44_of_I43` for a sixth, `Btw M B G`.  Euclid reads all six off the
diagram.  They are proved here, and every one of them comes from the same three-line pattern:
a separation, `sameSide_of_parallel` to carry it along a parallel, and `btw_of_sep_of_meet`
(`Elements/BookI_35_order.lean`) to turn it into a betweenness at the crossing point.

The root separation is `Sep fe A E` — the straight-line `BG` separates the given
straight-line's far end `A` from the far end `E` of the parallelogram's base, because `B` is
between them.  Everything else follows: `AH` and `FE` are parallel to `BG`, so `H` stays on
`A`'s side and `F`, `K` stay on `E`'s side, which gives `Sep fe H K` and with it `Btw H B K`;
that in turn separates `H` from `K` across the base line `m`, and the remaining four orders
are read off along the parallels `g` and `KL`.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section Fortyfour

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

omit [ElemParallel P] [ElemAreaHalves P] in
/--
AUXILIARY.  **A congruent copy of a given triangle, at a given point, on a given ray.**

Given the triangle `VWU` and a ray `O→R`, there are `W'` on that ray and `U'` off it with
`OW'U'` congruent to `VWU` side for side, hence *equal* to it as a figure [Prop. 1.4's
whole-figure clause, in the form `figEq_triangle`].

This is Prop. 1.22 — "to construct a triangle from three straight-lines equal to three given
straight-lines" — read as a transfer: the three given straight-lines are the three sides of
`VWU`, and its own three triangle inequalities [Prop. 1.20, in the Euclid-order form
`triIneqHyp_order`] are what Prop. 1.22 asks for.  It is the formal content of Euclid's
"*let it have been placed so that…*" at Prop. 1.44.
-/
theorem exists_congruent_triangle_on_ray {V W U O R : P}
    (hnc : ¬ Collinear V W U) (hOR : O ≠ R) :
    ∃ W' U' : P, OnRay O R W' ∧ ¬ Collinear O W' U' ∧
      FigEq ([V, W, U] : Fig P) [O, W', U'] := by
  have nWVU : ¬ Collinear W V U := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₂, h₁, h₃⟩
  have nUWV : ¬ Collinear U W V := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₃, h₂, h₁⟩
  have nVUW : ¬ Collinear V U W := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₁, h₃, h₂⟩
  have nWUV : ¬ Collinear W U V := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₃, h₁, h₂⟩
  have nUVW : ¬ Collinear U V W := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₂, h₃, h₁⟩
  have hVW : V ≠ W := ne₁₂_of_not_collinear hnc
  have hWU : W ≠ U := ne₁₂_of_not_collinear nWUV
  have hUV : U ≠ V := ne₁₂_of_not_collinear nUVW
  -- the three triangle inequalities of `VWU`, in the orders Prop. 1.22 wants  [Prop. 1.20]
  have hab : SumSegGt V W W U U V :=
    sumSegGt_congr (triIneqHyp_order nWVU) (segCong_refl V W) (segCong_refl W U)
      (ElemPlane.segCong_rev V U)
  have hbc : SumSegGt W U U V V W :=
    sumSegGt_congr (triIneqHyp_order nUWV) (segCong_refl W U) (segCong_refl U V)
      (ElemPlane.segCong_rev W V)
  have hca : SumSegGt U V V W W U :=
    sumSegGt_congr (triIneqHyp_order nVUW) (segCong_refl U V) (segCong_refl V W)
      (ElemPlane.segCong_rev U W)
  obtain ⟨W', U', hray, hncO, h₁, h₂, h₃⟩ := prop_I_22 hOR hVW hWU hUV hab hbc hca
  exact ⟨W', U', hray, hncO,
    figEq_triangle (segCong_symm h₁) (segCong_symm h₂)
      (segCong_flip_right (segCong_flip_left (segCong_symm h₃)))⟩

omit [ElemParallel P] [ElemAreaHalves P] in
/--
AUXILIARY (**V6, work stream WS-A4**).  **The congruent copy, on both sides of the ray at
once.**

The same transfer as `exists_congruent_triangle_on_ray`, with Prop. 1.22's construction
opened up one step: the two circles of Prop. 1.22 cut one another in *two* points, one on
each side of the straight-line through their centres [`two_circles_cut`, Block C's
`circle_circle`], and Prop. 1.22 keeps only one of them.  Both are kept here, so that a
caller who needs the copy on a *named* side of the ray can take the one that falls there.

This is `prop_I_23_two_sided`'s manoeuvre (`Elements/BookI_AngTri0.lean`) applied to the
triangle transfer rather than to the angle transfer, and for the same reason: Euclid's
construction cannot *name* one of the two intersections, but it does deliver both, and that
is enough to place a figure on a prescribed side.  Prop. 1.45 needs it, because the
parallelogram applied to a side of the figure already built must fall *outside* that figure
and not on top of it (`Elements/BookI_45_exists.lean`, WS-A4).
-/
theorem exists_congruent_triangle_on_ray_two_sided {V W U O R : P}
    (hnc : ¬ Collinear V W U) (hOR : O ≠ R) :
    ∃ W' U' U'' : P, OnRay O R W' ∧ O ≠ W' ∧
      ¬ Collinear O W' U' ∧ ¬ Collinear O W' U'' ∧
      FigEq ([V, W, U] : Fig P) [O, W', U'] ∧ FigEq ([V, W, U] : Fig P) [O, W', U''] ∧
      ∀ l : Line P, On O l → On W' l → Sep l U' U'' := by
  have nWVU : ¬ Collinear W V U := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₂, h₁, h₃⟩
  have nUWV : ¬ Collinear U W V := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₃, h₂, h₁⟩
  have nVUW : ¬ Collinear V U W := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₁, h₃, h₂⟩
  have nWUV : ¬ Collinear W U V := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₃, h₁, h₂⟩
  have nUVW : ¬ Collinear U V W := fun ⟨l, h₁, h₂, h₃⟩ => hnc ⟨l, h₂, h₃, h₁⟩
  have hVW : V ≠ W := ne₁₂_of_not_collinear hnc
  have hWU : W ≠ U := ne₁₂_of_not_collinear nWUV
  have hUV : U ≠ V := ne₁₂_of_not_collinear nUVW
  have hab : SumSegGt V W W U U V :=
    sumSegGt_congr (triIneqHyp_order nWVU) (segCong_refl V W) (segCong_refl W U)
      (ElemPlane.segCong_rev V U)
  have hbc : SumSegGt W U U V V W :=
    sumSegGt_congr (triIneqHyp_order nUWV) (segCong_refl W U) (segCong_refl U V)
      (ElemPlane.segCong_rev W V)
  have hca : SumSegGt U V V W W U :=
    sumSegGt_congr (triIneqHyp_order nVUW) (segCong_refl U V) (segCong_refl V W)
      (ElemPlane.segCong_rev U W)
  -- Prop. 1.22's own construction, with **both** circle intersections retained
  obtain ⟨W', hW'ray, hW'O, hOW'a⟩ := segment_transfer (P := P) hOR hVW
  have hOW' : O ≠ W' := Ne.symm' hW'O
  obtain ⟨p, -, hpO, hOpc⟩ := segment_transfer (P := P) hOR hUV
  obtain ⟨q, -, hqW', hW'qb⟩ := segment_transfer (P := P) hW'O hWU
  obtain ⟨l, hOl, hW'l⟩ := ElemPlane.post_1 hOW'
  obtain ⟨G, G', M, hGl, hG'l, hMl, hGMG', hOG, hW'G, hOG', hW'G'⟩ :=
    two_circles_cut hOW' hOl hW'l hpO hqW'
      (sumSegGt_congr hab (segCong_symm hOW'a) (segCong_symm hW'qb) (segCong_symm hOpc))
      (sumSegGt_congr hbc (segCong_symm hW'qb) (segCong_symm hOpc) (segCong_symm hOW'a))
      (sumSegGt_congr (sumSegGt_comm hca) (segCong_symm hOW'a) (segCong_symm hOpc)
        (segCong_symm hW'qb))
  have hn : ¬ Collinear O W' G := not_collinear_of_off_line hOW' hOl hW'l hGl
  have hn' : ¬ Collinear O W' G' := not_collinear_of_off_line hOW' hOl hW'l hG'l
  refine ⟨W', G, G', hW'ray, hOW', hn, hn', ?_, ?_, ?_⟩
  · exact figEq_triangle (segCong_symm hOW'a)
      (segCong_symm (segCong_comp hW'G hW'qb))
      (segCong_flip_right (segCong_flip_left
        (segCong_symm (segCong_flip_left (segCong_comp hOG hOpc)))))
  · exact figEq_triangle (segCong_symm hOW'a)
      (segCong_symm (segCong_comp hW'G' hW'qb))
      (segCong_flip_right (segCong_flip_left
        (segCong_symm (segCong_flip_left (segCong_comp hOG' hOpc)))))
  · intro l' hOl' hW'l'
    rw [ElemPlane.line_unique hOW' hOl' hW'l' hOl hW'l]
    exact ⟨hGl, hG'l, M, hMl, hGMG'⟩

/--
**Proposition 1.44 — the existential form, and the SELECTED PRIMARY for Prop. 1.44.**

> To apply to a given straight-line a parallelogram equal to a given triangle, in a given
> rectilinear angle.

Given a straight-line `AB`, a triangle `XYZ` and a nondegenerate angle `d₁d₂d₃`, and given
**nothing else**, there are a parallelogram `ABML` — standing on the given straight-line
itself, `A` and `B` its own two vertices — equal to the given triangle, whose angle `∠ABM` at
`B` is the given angle.

`prop_I_44`, `prop_I_44_median` and `prop_I_44_of_I43` are retained as family variants for
callers who already hold a diagram (`docs/STAGE-DESIGNATION.md` §8).  This theorem receives
none: Euclid's `H`, `K`, `L`, `M`, his parallels, his Prop. 1.42 parallelogram and all six of
his betweennesses are constructed or proved inside.
-/
theorem prop_I_44_exists_side {A B X Y Z d₁ d₂ d₃ Q : P} {m₀ : Line P}
    (hAB : A ≠ B) (hT : ¬ Collinear X Y Z) (hd : ¬ Collinear d₁ d₂ d₃)
    (hAm₀ : On A m₀) (hBm₀ : On B m₀) (hQm₀ : ¬ On Q m₀) :
    ∃ (kl ah fe : Line P) (L M : P),
      Parallel m₀ kl ∧ Parallel ah fe ∧
      On L kl ∧ On M kl ∧
      On A ah ∧ On L ah ∧ On B fe ∧ On M fe ∧
      ¬ Collinear A B M ∧ Sep m₀ Q L ∧ Sep m₀ Q M ∧
      FigEq ([X, Y, Z] : Fig P) [A, B, M, L] ∧ AngCong A B M d₁ d₂ d₃ := by
  -- ## §1 — the given triangle is double its own half  [Props. 1.10, 1.38]
  have hXY : X ≠ Y := ne₁₂_of_not_collinear hT
  obtain ⟨xy, hXxy, hYxy⟩ := ElemPlane.post_1 hXY
  have hYZ : Y ≠ Z := fun he => hT ⟨xy, hXxy, hYxy, he ▸ hYxy⟩
  obtain ⟨n, hYn, hZn⟩ := ElemPlane.post_1 hYZ
  obtain ⟨E₀, hYE₀Z, hmid⟩ := prop_I_10 hYZ
  have hE₀n : On E₀ n := onMid_of_btw hYE₀Z hYn hZn
  have hE₀Z : E₀ ≠ Z := ne₂₃_of_btw hYE₀Z
  have hhalf : ¬ Collinear X E₀ Z := fun ⟨l, hXl, hE₀l, hZl⟩ =>
    hT ⟨n, ElemPlane.line_unique hE₀Z hE₀l hZl hE₀n hZn ▸ hXl, hYn, hZn⟩
  have hdblT : Double ([X, Y, Z] : Fig P) [X, E₀, Z] :=
    ⟨[X, Y, E₀], [E₀, Z, X], dissect_cevian hT hYE₀Z, prop_I_38_median hT hYE₀Z hmid,
      figEq_rot ⟨[E₀, Z], [X], rfl, rfl⟩⟩
  -- ## §2 — the half-triangle transferred to the production of `AB` beyond `B`
  obtain ⟨R, hABR⟩ := ElemPlane.btw_extend hAB
  have hBR : B ≠ R := ne₂₃_of_btw hABR
  have hhalf' : ¬ Collinear E₀ Z X := fun ⟨l, h₁, h₂, h₃⟩ => hhalf ⟨l, h₃, h₁, h₂⟩
  have hRm₀ : On R m₀ := on₃_of_btw hABR hAm₀ hBm₀
  obtain ⟨E, A'₁, A'₂, hEray, hBE', hncBEA'₁, hncBEA'₂, hcong₁, hcong₂, hsplit⟩ :=
    exists_congruent_triangle_on_ray_two_sided hhalf' hBR
  have hEm₀ : On E m₀ := on_of_onRay hEray hBR hBm₀ hRm₀
  -- **the copy is taken on the prescribed side** of the given straight-line: the two
  -- intersections of Prop. 1.22's circles lie on opposite sides of it, and `Q` names one
  obtain ⟨A', hncBEA', hcong, hside⟩ :
      ∃ A' : P, ¬ Collinear B E A' ∧ FigEq ([E₀, Z, X] : Fig P) [B, E, A'] ∧
        SameSide m₀ Q A' := by
    have hsep := hsplit m₀ hBm₀ hEm₀
    rcases sameSide_or_sep hQm₀ hsep.1 with hs | hs
    · exact ⟨A'₁, hncBEA'₁, hcong₁, hs⟩
    · exact ⟨A'₂, hncBEA'₂, hcong₂, sameSide_of_sep_of_sep (sep_symm hs) hsep⟩
  have hBE : B ≠ E := ne₁₂_of_not_collinear hncBEA'
  have hABE : Btw A B E := btw_of_onRay_extend hABR hEray (Ne.symm' hBE)
  have hAE : A ≠ E := ne₁₃_of_btw hABE
  have hdbl' : Double ([X, Y, Z] : Fig P) [A', B, E] := by
    have hfe : FigEq ([X, E₀, Z] : Fig P) [A', B, E] :=
      figEq_trans (figEq_rot ⟨[X], [E₀, Z], rfl, rfl⟩)
        (figEq_trans hcong (figEq_rot ⟨[B, E], [A'], rfl, rfl⟩))
    obtain ⟨G₁, G₂, hdis, h₁, h₂⟩ := hdblT
    exact ⟨G₁, G₂, hdis, figEq_trans h₁ hfe, figEq_trans h₂ hfe⟩
  -- ## §3 — Prop. 1.42 at `B`: the parallelogram `BEFG`, in the given angle
  have hncA'BE : ¬ Collinear A' B E := fun ⟨l, h₁, h₂, h₃⟩ => hncBEA' ⟨l, h₂, h₃, h₁⟩
  obtain ⟨g, m, fe, gc, Ge, Fe, hpargm, hparfegc, hA'g, hGeg, hFeg, hBm, hEm, hGefe, hBfe,
    hFegc, hEgc, hncGeBE, hdblP, hangGBE⟩ :=
    exists_parallelogram_double_of_triangle hncA'BE hd
  have hrev : FigEq ([Ge, B, E, Fe] : Fig P) [Fe, E, B, Ge] := figEq_reverse _
  have hrot : FigEq ([Fe, E, B, Ge] : Fig P) [Ge, Fe, E, B] :=
    figEq_rot ⟨[Fe, E, B], [Ge], rfl, rfl⟩
  have hI42 : FigEq ([X, Y, Z] : Fig P) [Ge, Fe, E, B] :=
    figEq_trans (double_congr hdbl' hdblP (figEq_refl _)) (figEq_trans hrev hrot)
  -- ## §4 — the given straight-line lies along the base `m`
  have hAm : On A m := by
    obtain ⟨l, hAl, hBl, hEl⟩ := ElemPlane.btw_collinear hABE
    rwa [ElemPlane.line_unique hBE hBl hEl hBm hEm] at hAl
  have hAg : ¬ On A g := off_of_parallel (parallel_symm hpargm) hAm
  -- ## §5 — the straight-line `BG` misses `A` and `E`
  have hGem : ¬ On Ge m := off_of_parallel hpargm hGeg
  have hFem : ¬ On Fe m := off_of_parallel hpargm hFeg
  have hAfe : ¬ On A fe := fun hx => hGem
    (ElemPlane.line_unique hAB hx hBfe hAm hBm ▸ hGefe)
  have hEfe : ¬ On E fe := fun hx => hGem
    (ElemPlane.line_unique (Ne.symm' hBE) hx hBfe hEm hBm ▸ hGefe)
  have hsepAE : Sep fe A E := sep_of_btw hBfe hAfe hEfe hABE
  -- ## §6 — `AH` parallel to `BG`, and the meet `H` with `FG`
  obtain ⟨ah, hAah, hparahfe⟩ := prop_I_31 hAfe
  have hahg : ah ≠ g := fun he => hAg (he ▸ hAah)
  have hnpahg : ¬ Parallel ah g := by
    intro hp
    rcases prop_I_30 hp (parallel_symm hpargm) with he | hp'
    · exact (he ▸ hparahfe : Parallel m fe).2 ⟨B, hBm, hBfe⟩
    · exact hp'.2 ⟨A, hAah, hAm⟩
  obtain ⟨H, hHah, hHg⟩ := lines_meet_of_not_parallel hahg hnpahg
  have hHm : ¬ On H m := off_of_parallel hpargm hHg
  have hHfe : ¬ On H fe := off_of_parallel hparahfe hHah
  -- `AH` is parallel to `FE` as well  [Prop. 1.30]
  have hparahgc : Parallel ah gc := by
    rcases prop_I_30 hparahfe (parallel_symm hparfegc) with he | hp
    · exact absurd (ElemPlane.line_unique hAE (he ▸ hAah) hEgc hAm hEm ▸ hFegc) hFem
    · exact hp
  -- ## §7 — `HB` produced meets `FE` produced, at `K`
  have hHB : H ≠ B := ne_of_parallel hpargm hHg hBm
  obtain ⟨hb, hHhb, hBhb⟩ := ElemPlane.post_1 hHB
  have hBgc : ¬ On B gc := fun hx => hFem
    (ElemPlane.line_unique hBE hx hEgc hBm hEm ▸ hFegc)
  have hhbgc : hb ≠ gc := fun he => hBgc (he ▸ hBhb)
  have hnphbgc : ¬ Parallel hb gc := by
    intro hp
    rcases prop_I_30 hp hparfegc with he | hp'
    · exact hHfe (he ▸ hHhb)
    · exact hp'.2 ⟨B, hBhb, hBfe⟩
  obtain ⟨K, hKhb, hKgc⟩ := lines_meet_of_not_parallel hhbgc hnphbgc
  -- ## §8 — the root separation, and the first two orders
  have hssAH : SameSide fe A H := sameSide_of_parallel (parallel_symm hparahfe) hAah hHah
  have hssEK : SameSide fe E K := sameSide_of_parallel hparfegc hEgc hKgc
  have hssEFe : SameSide fe E Fe := sameSide_of_parallel hparfegc hEgc hFegc
  have hsepHK : Sep fe H K :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide hsepAE hssEK)) hssAH)
  have hsepHFe : Sep fe H Fe :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm (sep_of_sep_of_sameSide hsepAE hssEFe)) hssAH)
  have hfehb : fe ≠ hb := fun he => hsepHK.1 (he ▸ hHhb)
  have hBg : ¬ On B g := off_of_parallel (parallel_symm hpargm) hBm
  have hfeg : fe ≠ g := fun he => hBg (he ▸ hBfe)
  have hBtwHBK : Btw H B K := btw_of_sep_of_meet hfehb hBfe hBhb hHhb hKhb hsepHK
  have hBtwHGeFe : Btw H Ge Fe := btw_of_sep_of_meet hfeg hGefe hGeg hHg hFeg hsepHFe
  -- ## §9 — `KL` parallel to the base, and the meets `L`, `M`
  have hKm : ¬ On K m := by
    intro hKm
    have hKE : K = E := by
      by_contra hne
      exact hFem (ElemPlane.line_unique hne hKgc hEgc hKm hEm ▸ hFegc)
    exact hHm (ElemPlane.line_unique hBE hBm hEm hBhb (hKE ▸ hKhb) ▸ hHhb)
  obtain ⟨kl, hKkl, hparklm⟩ := prop_I_31 hKm
  have hKfe : ¬ On K fe := hsepHK.2.1
  have hnpklfe : ¬ Parallel kl fe := by
    intro hp
    rcases prop_I_30 (parallel_symm hparklm) (parallel_symm hp) with he | hp'
    · exact hGem (he ▸ hGefe)
    · exact hp'.2 ⟨B, hBm, hBfe⟩
  have hklfe : kl ≠ fe := fun he => hKfe (he ▸ hKkl)
  obtain ⟨M, hMkl, hMfe⟩ := lines_meet_of_not_parallel hklfe hnpklfe
  have hAkl : ¬ On A kl := off_of_parallel (parallel_symm hparklm) hAm
  have hklah : kl ≠ ah := fun he => hAkl (he ▸ hAah)
  have hnpklah : ¬ Parallel kl ah := by
    intro hp
    rcases prop_I_30 hp (parallel_symm hparahfe) with he | hp'
    · exact hKfe (he ▸ hKkl)
    · exact hnpklfe hp'
  obtain ⟨L, hLkl, hLah⟩ := lines_meet_of_not_parallel hklah hnpklah
  have hLm : ¬ On L m := off_of_parallel hparklm hLkl
  have hMm : ¬ On M m := off_of_parallel hparklm hMkl
  -- ## §10 — the remaining four orders
  have hsepmHK : Sep m H K := sep_of_btw hBm hHm hKm hBtwHBK
  have hssmKL : SameSide m K L := sameSide_of_parallel (parallel_symm hparklm) hKkl hLkl
  have hssmKM : SameSide m K M := sameSide_of_parallel (parallel_symm hparklm) hKkl hMkl
  have hssmHFe : SameSide m H Fe := sameSide_of_parallel (parallel_symm hpargm) hHg hFeg
  have hssmHGe : SameSide m H Ge := sameSide_of_parallel (parallel_symm hpargm) hHg hGeg
  have hmah : m ≠ ah := fun he => hHm (he ▸ hHah)
  have hmgc : m ≠ gc := fun he => hFem (he ▸ hFegc)
  have hfekl : fe ≠ kl := Ne.symm' hklfe
  have hmfe : m ≠ fe := fun he => hGem (he ▸ hGefe)
  have hBtwHAL : Btw H A L :=
    btw_of_sep_of_meet hmah hAm hAah hHah hLah (sep_of_sep_of_sameSide hsepmHK hssmKL)
  have hBtwFeEK : Btw Fe E K :=
    btw_of_sep_of_meet hmgc hEm hEgc hFegc hKgc
      (sep_symm (sep_of_sep_of_sameSide (sep_symm hsepmHK) hssmHFe))
  have hBtwLMK : Btw L M K :=
    btw_of_sep_of_meet hfekl hMfe hMkl hLkl hKkl
      (sep_symm (sep_of_sep_of_sameSide (sep_symm hsepHK)
        (sameSide_trans (sameSide_symm hssAH)
          (sameSide_of_parallel (parallel_symm hparahfe) hAah hLah))))
  have hBtwMBGe : Btw M B Ge :=
    btw_of_sep_of_meet hmfe hBm hBfe hMfe hGefe
      (sep_symm (sep_of_sep_of_sameSide
        (sep_symm (sep_of_sep_of_sameSide (sep_symm hsepmHK) hssmHGe)) hssmKM))
  -- ## §11 — the completed parallelogram `HLKF`, and Prop. 1.43
  have hpargkl : Parallel g kl := by
    rcases prop_I_30 hpargm hparklm with he | hp
    · exact absurd (sameSide_of_parallel (parallel_symm hpargm) hHg (he ▸ hKkl))
        (fun hs => hs.2.2 hsepmHK.2.2)
    · exact hp
  have hI43 : FigEq ([Ge, Fe, E, B] : Fig P) [A, B, M, L] :=
    prop_I_43 hpargkl hparahgc hHg hFeg hKkl hLkl hHah hLah hFegc hKgc hHhb hKhb hBtwHBK
      hpargm (parallel_symm hparklm) hparahfe hparfegc hAm hBm hEm hGefe hBfe hMfe
      hBtwHGeFe hBtwHAL hBtwFeEK hBtwLMK
  -- ## §12 — Prop. 1.44 proper: C.N. 1 and the vertical angle  [Prop. 1.15]
  have hncABM : ¬ Collinear A B M := not_collinear_of_off_line hAB hAm hBm hMm
  obtain ⟨hfig, hang⟩ :=
    prop_I_44_of_I43 hI42 hangGBE (figEq_symm hI43) hABE hBtwMBGe hncABM
  -- ## §13 — the applied parallelogram falls on the far side of the given straight-line
  have hmm₀ : m = m₀ := ElemPlane.line_unique hAB hAm hBm hAm₀ hBm₀
  have hssA'H : SameSide m H A' :=
    sameSide_symm (sameSide_of_parallel (parallel_symm hpargm) hA'g hHg)
  have hsepA'K : Sep m A' K := sep_symm (sep_of_sep_of_sameSide (sep_symm hsepmHK) hssA'H)
  have hsepA'L : Sep m A' L := sep_of_sep_of_sameSide hsepA'K hssmKL
  have hsepA'M : Sep m A' M := sep_of_sep_of_sameSide hsepA'K hssmKM
  subst hmm₀
  exact ⟨kl, ah, fe, L, M, parallel_symm hparklm, hparahfe, hLkl, hMkl,
    hAah, hLah, hBfe, hMfe, hncABM,
    sep_symm (sep_of_sep_of_sameSide (sep_symm hsepA'L) (sameSide_symm hside)),
    sep_symm (sep_of_sep_of_sameSide (sep_symm hsepA'M) (sameSide_symm hside)),
    hfig, hang⟩

/--
**Proposition 1.44 — the existential form, and the SELECTED PRIMARY for Prop. 1.44.**

> To apply to a given straight-line a parallelogram equal to a given triangle, in a given
> rectilinear angle.

Given a straight-line `AB`, a triangle `XYZ` and a nondegenerate angle `d₁d₂d₃`, and given
**nothing else**, there are a parallelogram `ABML` — standing on the given straight-line
itself, `A` and `B` its own two vertices — equal to the given triangle, whose angle `∠ABM` at
`B` is the given angle.

`prop_I_44`, `prop_I_44_median` and `prop_I_44_of_I43` are retained as family variants for
callers who already hold a diagram (`docs/STAGE-DESIGNATION.md` §8).  This theorem receives
none: Euclid's `H`, `K`, `L`, `M`, his parallels, his Prop. 1.42 parallelogram and all six of
his betweennesses are constructed or proved inside.

**V6/WS-A4.**  The statement is unchanged from WS-A3; it is now the corollary of
`prop_I_44_exists_side`, obtained by taking for the excluded side any point off the given
straight-line at all [`exists_off_line`, `ElemDim`].
-/
theorem prop_I_44_exists {A B X Y Z d₁ d₂ d₃ : P}
    (hAB : A ≠ B) (hT : ¬ Collinear X Y Z) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (m kl ah fe : Line P) (L M : P),
      Parallel m kl ∧ Parallel ah fe ∧
      On A m ∧ On B m ∧ On L kl ∧ On M kl ∧
      On A ah ∧ On L ah ∧ On B fe ∧ On M fe ∧
      ¬ Collinear A B M ∧
      FigEq ([X, Y, Z] : Fig P) [A, B, M, L] ∧ AngCong A B M d₁ d₂ d₃ := by
  obtain ⟨m, hAm, hBm⟩ := ElemPlane.post_1 hAB
  obtain ⟨Q, hQ⟩ := exists_off_line (P := P) m
  obtain ⟨kl, ah, fe, L, M, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -, -, h₁₀, h₁₁⟩ :=
    prop_I_44_exists_side hAB hT hd hAm hBm hQ
  exact ⟨m, kl, ah, fe, L, M, h₁, h₂, hAm, hBm, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

end Fortyfour

end Elements

/-! ## Audit -/

namespace Elements

/--
info: 'Elements.exists_congruent_triangle_on_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_congruent_triangle_on_ray

/-- info: 'Elements.prop_I_44_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_44_exists

/--
info: 'Elements.exists_congruent_triangle_on_ray_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_congruent_triangle_on_ray_two_sided

/-- info: 'Elements.prop_I_44_exists_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_44_exists_side

/-! The elaborated type, pinned: the only premises are the given straight-line, the given
triangle and the given angle.  No `FigEq` premise standing for Prop. 1.42 or Prop. 1.43, no
completed diagram, no order fact. -/

/--
info: @prop_I_44_exists : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [inst_9 : ElemArea P] [ElemAreaHalves P]
  {A B X Y Z d₁ d₂ d₃ : P},
  A ≠ B →
    ¬Collinear X Y Z →
      ¬Collinear d₁ d₂ d₃ →
        ∃ m kl ah fe L M,
          Parallel m kl ∧
            Parallel ah fe ∧
              On A m ∧
                On B m ∧
                  On L kl ∧
                    On M kl ∧
                      On A ah ∧
                        On L ah ∧
                          On B fe ∧ On M fe ∧ ¬Collinear A B M ∧ FigEq [X, Y, Z] [A, B, M, L] ∧ AngCong A B M d₁ d₂ d₃
-/
#guard_msgs in
#check @prop_I_44_exists

end Elements
