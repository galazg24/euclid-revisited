module

public import Elements.Meet

@[expose] public section


/-!
# Where the second parallelogram falls — the positional theorems of Props. 1.35–1.41

Work stream **WS-A1** of `docs/PLAN-V6.md`.  Props. 1.35–1.38 and 1.41 used to carry
Euclid's *pictured* order of the four points on the upper parallel (`Btw A D E`,
`Btw A E F`, …) as hypotheses.  The enunciations quantify over every configuration, so those
hypotheses were a narrowing of the source.  This file removes the narrowing at its root, by
**proving** the positional content that the pictured case used to assume.

Nothing here is about area: the whole file sits below `Elements/Area.lean` and uses only

* plane separation (`Elements/Order.lean`) and the **crossbar** field of `ElemAngles`;
* Prop. 1.30 (parallels to one straight-line), Prop. 1.34 (opposite sides are equal);
* C.N. 5 for straight-lines, in its derived forms `not_segCong_of_btw` and `segLt_asymm`.

## The three theorems

1. `base_not_interior` — **the base does not enter the angle at its own vertex.**  Two
   straight-lines drawn from `B` on `m` to the two points `A`, `E` of the parallel `g` make
   an angle at `B` whose interior misses the whole of `m`; so any other point `C` of `m`
   lies *outside*, and that is a disjunction of two separations.  The proof is crossbar:
   an interior `C` would put the ray `BC`, which lies in `m`, across the segment `AE`, which
   lies in `g`, and `g` does not meet `m`.

2. `parallelogram_pair_far` — if the second parallelogram's foot `E` falls beyond `A`
   (`Btw A E F`), then so does its own far vertex (`Btw A D F`).  This is the step that
   rules out the two configurations in which one of the two upper sides would properly
   contain the other: they are refuted by C.N. 5 for straight-lines, the upper sides being
   equal (Prop. 1.34) to the one base.

3. `parallelogram_pair_order` — the two together: **for two parallelograms on one base,
   with distinct feet, the four upper points stand in one of exactly two mirror orders.**
   No case of the source is excluded, and no order is assumed.

`parallelogram_completion_unique` closes the remaining case, `E = A`: the completion of a
given foot is unique, so the two parallelograms then coincide.

The one previously available positional theorem, `parallelogram_completion_order`
(`Elements/BookI_diagram.lean`), is **not** used and could not be: it sits above Prop. 1.47
in the import order, and its hypothesis `Btw X Y Z` holds in none of the overlapping
configurations.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Separation across a line met once -/

/--
AUXILIARY.  **A line that meets `g` only at `O` turns separation into betweenness.**  If
`n ≠ g` meets `g` at `O`, and `n` separates two points `X`, `Y` of `g`, then the crossing is
`O` itself, i.e. `Btw X O Y`.

This is the step `Elements/BookI_diagram.lean` performs privately as `btw_of_sep_on_line`;
it is restated here because that file sits far above this one in the import order.
-/
theorem btw_of_sep_of_meet {g n : Line P} {O X Y : P}
    (hng : n ≠ g) (hOn : On O n) (hOg : On O g)
    (hXg : On X g) (hYg : On Y g) (hsep : Sep n X Y) : Btw X O Y := by
  obtain ⟨-, -, Z, hZn, hXZY⟩ := hsep
  have hZg : On Z g := onMid_of_btw hXZY hXg hYg
  have hZO : Z = O := by
    by_contra hZO
    exact hng (ElemPlane.line_unique hZO hZn hOn hZg hOg)
  exact hZO ▸ hXZY

/-! ## §2  The base does not enter the angle at its vertex -/

/--
**The base misses the interior of the angle it subtends** — a THEOREM, by crossbar.

`g` and `m` are parallel; `A` and `E` are distinct points of `g`; `B` and `C` are distinct
points of `m`; `l` is the straight-line `AB` and `k` the straight-line `EB`.  Then `C` is
**not** interior to the angle `∠ABE`: either `l` separates `E` from `C`, or `k` separates
`A` from `C`.

*Proof.*  Were `C` interior to `∠ABE`, the ray `BC` would meet the segment `AE` [crossbar].
That meeting point lies on `m` (the ray `BC` does) and on `g` (the segment `AE` does), and
`g` does not meet `m` [Def. 1.23].

This is the whole of the positional content that Props. 1.35–1.41 used to assume, and it is
neutral: no postulate beyond the crossbar field of `ElemAngles` is used, and in particular
Post. 5 does not enter here.
-/
theorem base_not_interior [ElemDim P] [ElemAngles P]
    {g m l k : Line P} {A E B C : P}
    (hpar : Parallel g m)
    (hAg : On A g) (hEg : On E g) (hBm : On B m) (hCm : On C m)
    (hAE : A ≠ E) (hBC : B ≠ C)
    (hAl : On A l) (hBl : On B l) (hEk : On E k) (hBk : On B k) :
    Sep l E C ∨ Sep k A C := by
  have hAm : ¬ On A m := fun h => hpar.2 ⟨A, hAg, h⟩
  have hEm : ¬ On E m := fun h => hpar.2 ⟨E, hEg, h⟩
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  have hCg : ¬ On C g := fun h => hpar.2 ⟨C, h, hCm⟩
  have hAB : A ≠ B := fun he => hBg (he ▸ hAg)
  have hEB : E ≠ B := fun he => hBg (he ▸ hEg)
  have hlg : l ≠ g := fun he => hBg (he ▸ hBl)
  have hkg : k ≠ g := fun he => hBg (he ▸ hBk)
  have hlm : l ≠ m := fun he => hAm (he ▸ hAl)
  have hkm : k ≠ m := fun he => hEm (he ▸ hEk)
  have hEl : ¬ On E l := fun h => hlg (ElemPlane.line_unique hAE hAl h hAg hEg)
  have hCl : ¬ On C l := fun h => hlm (ElemPlane.line_unique hBC hBl h hBm hCm)
  have hAk : ¬ On A k := fun h => hkg (ElemPlane.line_unique (Ne.symm' hAE) hEk h hEg hAg)
  have hCk : ¬ On C k := fun h => hkm (ElemPlane.line_unique hBC hBk h hBm hCm)
  by_contra hc
  have hs₁ : SameSide l C E :=
    (sameSide_or_sep hCl hEl).resolve_right (fun h => hc (Or.inl (sep_symm h)))
  have hs₂ : SameSide k C A :=
    (sameSide_or_sep hCk hAk).resolve_right (fun h => hc (Or.inr (sep_symm h)))
  have hint : InteriorAngle A B E C := by
    refine ⟨fun l' hBl' hAl' => ?_, fun k' hBk' hEk' => ?_⟩
    · exact ElemPlane.line_unique hAB hAl' hBl' hAl hBl ▸ hs₁
    · exact ElemPlane.line_unique hEB hEk' hBk' hEk hBk ▸ hs₂
  obtain ⟨X, hAXE, hray⟩ := ElemAngles.crossbar hint
  exact hpar.2 ⟨X, onMid_of_btw hAXE hAg hEg, on_of_onRay hray hBC hBm hCm⟩

/-! ## §3  The two parallelograms on one base -/

section PairOrder

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
variable [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/--
**If the second foot falls beyond the first, so does the second far vertex** — PROVED.

The configuration is `prop_I_35`'s: `ABCD` and `EBCF` are parallelograms on the base `BC` of
`m`, with `A`, `D`, `E`, `F` on the parallel `g`; `k₁ = DC` is parallel to `l₁ = AB`, and
`k₂ = EB` to `l₂ = CF`.  Given `Btw A E F` — the second parallelogram's foot `E` lies
between `A` and its own far vertex `F` — the first parallelogram's far vertex `D` also lies
between `A` and `F`.

*Proof.*  `AD` and `EF` are each equal to `BC` [Prop. 1.34], hence to one another, so
`D ≠ F`, and line trichotomy leaves three placements of `D` against `A` and `F`.

* `Btw D A F` is refuted by `base_not_interior` read at the *other* base point: it gives
  either `Btw A D F` outright, or `Btw D F E`, and the latter contradicts `Btw F E D`, which
  follows from `Btw D A F` and `Btw A E F`.
* `Btw A F D` would make `EF` a proper part of `AD` — `E` and `F` both falling inside
  `A`, `D` — and equal straight-lines have no such part [C.N. 5, `segLt_asymm`].

Nothing is assumed about the order: this is exactly the content the pictured case used to
receive as `Btw A D E`.
-/
theorem parallelogram_pair_far
    {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂)
    (hAEF : Btw A E F) : Btw A D F := by
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨C, hCk₁, he ▸ hBl₁⟩
  have hAD : A ≠ D := fun he => hpar₁.2 ⟨D, hDk₁, he ▸ hAl₁⟩
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  have hCg : ¬ On C g := fun h => hpar.2 ⟨C, h, hCm⟩
  have hAC : A ≠ C := fun he => hCg (he ▸ hAg)
  have hFB : F ≠ B := fun he => hBg (he ▸ hFg)
  obtain ⟨j₁, hAj₁, hCj₁⟩ := ElemPlane.post_1 hAC
  obtain ⟨j₂, hFj₂, hBj₂⟩ := ElemPlane.post_1 hFB
  -- the two upper sides are each equal to the base  [Prop. 1.34]
  obtain ⟨hDACB, -, -⟩ :=
    prop_I_34 hpar hpar₁ hDg hAg hCm hBm hDk₁ hCk₁ hAl₁ hBl₁ hAj₁ hCj₁
  obtain ⟨hEFBC, -, -⟩ :=
    prop_I_34 hpar hpar₂ hEg hFg hBm hCm hEk₂ hBk₂ hFl₂ hCl₂ hFj₂ hBj₂
  have hADEF : SegCong A D E F :=
    segCong_trans' (segCong_flip_right (segCong_flip_left hDACB)) (segCong_symm hEFBC)
  have hDF : D ≠ F := by
    intro he
    refine not_segCong_of_btw (ElemPlane.btw_symm hAEF) ?_
    exact segCong_symm (segCong_flip_right (segCong_flip_left (he ▸ hADEF)))
  have hAF : A ≠ F := ne₁₃_of_btw hAEF
  have hl₁g : l₁ ≠ g := fun he => hBg (he ▸ hBl₁)
  have hk₁g : k₁ ≠ g := fun he => hCg (he ▸ hCk₁)
  have hl₂g : l₂ ≠ g := fun he => hCg (he ▸ hCl₂)
  have hsAB : SameSide k₁ A B := sameSide_of_parallel hpar₁ hAl₁ hBl₁
  have hsEB : SameSide l₂ E B := sameSide_of_parallel (parallel_symm hpar₂) hEk₂ hBk₂
  rcases ElemPlane.btw_total hAg hDg hFg hAD hDF hAF with hb | hb | hb
  · exact hb
  · -- `Btw D A F`: read `base_not_interior` at `C`, with the two far lines
    rcases base_not_interior hpar hDg hFg hCm hBm hDF (Ne.symm' hBC)
      hDk₁ hCk₁ hFl₂ hCl₂ with hs | hs
    · exact ElemPlane.btw_symm
        (btw_of_sep_of_meet hk₁g hDk₁ hDg hFg hAg
          (sep_of_sep_of_sameSide hs (sameSide_symm hsAB)))
    · have hDFE : Btw D F E :=
        btw_of_sep_of_meet hl₂g hFl₂ hFg hDg hEg
          (sep_of_sep_of_sameSide hs (sameSide_symm hsEB))
      exact absurd (ElemPlane.btw_symm hDFE)
        (ElemPlane.btw_asymm (btw_outer (ElemPlane.btw_symm hAEF) (ElemPlane.btw_symm hb)))
  · -- `Btw A F D`: `EF` would be a proper part of the equal `AD`  [C.N. 5]
    have hEFD : Btw E F D := btw_inner hAEF hb
    have hAED : Btw A E D := btw_outer hAEF hb
    exact absurd
      (segLt_asymm (⟨E, ElemPlane.btw_symm hAED, ElemPlane.segCong_rev E D⟩ :
          SegLt E D D A)
        (segLt_flip_left (segLt_congr_left (segCong_symm hADEF)
          (⟨F, hEFD, segCong_refl E F⟩ : SegLt E F E D)))) (fun h => h)

/--
**The four upper points of two parallelograms on one base stand in one of two mirror
orders** — PROVED.

`ABCD` and `EBCF` are parallelograms on the base `BC` of `m`, with `A`, `D`, `E`, `F` on the
parallel `g`, and the two feet `A`, `E` are distinct.  Then either

* `Btw A E F` and `Btw A D F` — `A` first, `F` last — or
* `Btw E A D` and `Btw E F D` — `E` first, `D` last.

The two alternatives are the same statement read from the two parallelograms in turn, and
between them they cover **every** source-permitted position: disjoint (`A D E F`), abutting
(`D = E`), overlapping (`A E D F`) and the mirror images of all three.  The remaining
configuration, `A = E`, is `parallelogram_completion_unique`: the two parallelograms then
coincide.

*Proof.*  `base_not_interior` at `B` says that `C` lies outside the angle `∠ABE`; the two
disjuncts, carried across the parallel sides `DC` and `CF`, are exactly the two leading
`Btw`s, and `parallelogram_pair_far` supplies the trailing one in each case.
-/
theorem parallelogram_pair_order
    {g m k₁ l₁ k₂ l₂ : Line P} {A B C D E F : P}
    (hpar : Parallel g m) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel k₂ l₂)
    (hAg : On A g) (hDg : On D g) (hEg : On E g) (hFg : On F g)
    (hBm : On B m) (hCm : On C m)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hAl₁ : On A l₁) (hBl₁ : On B l₁)
    (hBk₂ : On B k₂) (hEk₂ : On E k₂) (hCl₂ : On C l₂) (hFl₂ : On F l₂)
    (hAE : A ≠ E) :
    (Btw A E F ∧ Btw A D F) ∨ (Btw E A D ∧ Btw E F D) := by
  have hBC : B ≠ C := fun he => hpar₁.2 ⟨C, hCk₁, he ▸ hBl₁⟩
  have hBg : ¬ On B g := fun h => hpar.2 ⟨B, h, hBm⟩
  have hl₁g : l₁ ≠ g := fun he => hBg (he ▸ hBl₁)
  have hk₂g : k₂ ≠ g := fun he => hBg (he ▸ hBk₂)
  have hsDC : SameSide l₁ D C := sameSide_of_parallel (parallel_symm hpar₁) hDk₁ hCk₁
  have hsCF : SameSide k₂ C F := sameSide_of_parallel hpar₂ hCl₂ hFl₂
  rcases base_not_interior hpar hAg hEg hBm hCm hAE hBC hAl₁ hBl₁ hEk₂ hBk₂ with hs | hs
  · have hEAD : Btw E A D :=
      btw_of_sep_of_meet hl₁g hAl₁ hAg hEg hDg
        (sep_of_sep_of_sameSide hs (sameSide_symm hsDC))
    exact Or.inr ⟨hEAD,
      parallelogram_pair_far hpar (parallel_symm hpar₂) (parallel_symm hpar₁)
        hEg hFg hAg hDg hBm hCm hFl₂ hCl₂ hEk₂ hBk₂ hBl₁ hAl₁ hCk₁ hDk₁ hEAD⟩
  · have hAEF : Btw A E F :=
      btw_of_sep_of_meet hk₂g hEk₂ hEg hAg hFg (sep_of_sep_of_sameSide hs hsCF)
    exact Or.inl ⟨hAEF,
      parallelogram_pair_far hpar hpar₁ hpar₂ hAg hDg hEg hFg hBm hCm
        hDk₁ hCk₁ hAl₁ hBl₁ hBk₂ hEk₂ hCl₂ hFl₂ hAEF⟩

/--
**The completion of a foot is unique.**

If `k₁` and `l₂` are both parallel to `l₁` and both pass through `C`, they are one
straight-line [Prop. 1.30, `C` being on both], and that straight-line meets `g` once; so the
two completions `D` and `F` coincide.  This is the `A = E` case of `prop_I_35`.
-/
theorem parallelogram_completion_unique
    {g k₁ l₁ l₂ : Line P} {C D F : P}
    (hCg : ¬ On C g) (hpar₁ : Parallel k₁ l₁) (hpar₂ : Parallel l₂ l₁)
    (hDg : On D g) (hFg : On F g)
    (hDk₁ : On D k₁) (hCk₁ : On C k₁) (hCl₂ : On C l₂) (hFl₂ : On F l₂) : D = F := by
  have hl₂k₁ : l₂ = k₁ := (prop_I_30 hpar₂ hpar₁).resolve_right
    (fun hp => hp.2 ⟨C, hCl₂, hCk₁⟩)
  have hFk₁ : On F k₁ := hl₂k₁ ▸ hFl₂
  by_contra hDF
  exact hCg (ElemPlane.line_unique hDF hDk₁ hFk₁ hDg hFg ▸ hCk₁)

end PairOrder

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and nothing
else.  The **Post.-5 boundary**: `base_not_interior` and `btw_of_sep_of_meet` are neutral;
`parallelogram_pair_far`, `parallelogram_pair_order` and `parallelogram_completion_unique`
carry `[ElemParallel P]` through Props. 1.30 and 1.34 only, exactly as `prop_I_34` does. -/

/-- info: 'Elements.btw_of_sep_of_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_of_sep_of_meet

/-- info: 'Elements.base_not_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms base_not_interior

/--
info: 'Elements.parallelogram_pair_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parallelogram_pair_order

/--
info: 'Elements.parallelogram_completion_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms parallelogram_completion_unique

end Elements
