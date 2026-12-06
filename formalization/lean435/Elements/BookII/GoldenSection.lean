module

public import Elements.BookII.RectExists
public import Elements.BookI_09_12
public import Elements.BookI_18_21
public import Elements.BookI_AngTri0

@[expose] public section


/-!
# II.11 — the section is *constructed*

> To cut a given straight-line such that the rectangle contained by the whole
> (straight-line), and one of the pieces (of the straight-line), is equal to the square on the
> remaining piece.  (`vendor/fitzpatrick/Book02/Book2.tex:881-882`)

`prop_II_11` (`Elements/BookII/PII_11.lean`) *asserts* `∃ H, Btw A H B ∧ …`.  Asserting an
existential is not constructing the point, and the gap is not cosmetic: on the integer line —
which models `ElemPlane` and `ElemArea` in full, there being no density field anywhere in the
base — `A = 0`, `B = 1` has `A ≠ B` and no point strictly between
(`books/book-ii/repair-v2/COUNTERMODELS.md`, II.11 countermodel (a)).  This file **builds**
`H`, from `A ≠ B` and nothing else, by Euclid's own chain.

## Euclid's construction, step for step

`Book2.tex:890-896`, in his order and with his letters:

| Euclid | here | by |
|---|---|---|
| "let the square `ABDC` be described on `AB`" | `Square A B D C` | Prop. 1.46 |
| "let `AC` be cut in half at point `E`" | `Bisects E C A` | Prop. 1.10 |
| "let `BE` be joined" | `¬ Collinear E A B` | Post. 1 |
| "let `CA` be drawn through to `F`" | `ComposedOf C F A`, i.e. `Btw C A F` | Post. 2 |
| "let `EF` be made equal to `BE`" | `SegCong E F E B` | Prop. 1.3 |
| "`AB` has been cut at `H`" | `Btw A H B`, `AH ≅ AF` | Props. 1.20, 1.19 |

The last row is the one Euclid reads off the diagram and this file proves.  `H` is the point
of `AB` at distance `AF` from `A`; that such a point exists **strictly inside** `AB` is
exactly `SegLt A F A B`, and that is where the work is:

* `EB > EA`, because `∠EAB` is right and `∠EBA` is less than a right angle — the exterior
  angle of the triangle `EBA` at `A` is right too [Props. 1.16, 1.13-style supplement,
  Post. 4], so Prop. 1.19 makes the side subtending the right angle the greater;
* hence `F`, laid off from `E` at distance `EB` along the ray `E→A`, falls **beyond** `A`,
  which is what "`CA` drawn through to `F`" says;
* `EB < EA + AB` [Prop. 1.20, the triangle inequality on `EAB`], and `EF ≅ EB`, so `F` falls
  short of the point `D₀` with `E-A-D₀` and `AD₀ ≅ AB`;
* therefore `AF < AD₀ ≅ AB`, and the witness of that `SegLt` **is** `H`.

## What this file does not do

The area equality — Euclid's second paragraph, `Book2.tex:898-913` — runs
`Sq(EF) = Rect(CF,FA) + Sq(AE)` [**Prop. 2.6**, at the instance `Bisects E C A`,
`ComposedOf C F A` delivered below] against `Sq(EB) = Sq(BA) + Sq(AE)` [**Prop. 1.47**, at the
right angle `IsRight B A E` delivered below], subtracts `Sq(AE)` to get
`Rect(CF,FA) = Sq(AB)`, and then splits both sides at `H` to reach
`Rect(AB,BH) = Sq(AH)`.  The splitting step is Prop. 2.1/2.3 material and `prop_II_6` is
itself still a placeholder, so the equality is not discharged here: `prop_II_11` remains a
placeholder and `B2-RR08` closes it.  What is closed here is `B2-RR06`'s construction —
the point, its betweenness, the two source antecedents the chain consumes, and the existence
of the very figures the conclusion quantifies over.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two order facts, restated locally

Both are Book I material.  `btw_outer₂'` is `I45Research.btw_outer₂`
(`Elements/I45/NormalizedTriangulation.lean:513`) and `btw_of_segLt_onRay'` is the ray-order
step also restated at `Elements/BookII/SemicircleMeet.lean`; they are copied here so that this
file imports neither the I.45 spine nor another proposition's support module. -/

private theorem coll_swap₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  exact ⟨l, h₂, h₁, h₃⟩

/-- **Outer transitivity, second form.**  `Btw C A B` and `Btw A B D` give `Btw C B D`. -/
private theorem btw_outer₂' [ElemDim P] {C A B D : P} (h₁ : Btw C A B) (h₂ : Btw A B D) :
    Btw C B D := by
  have hBAC : Btw B A C := ElemPlane.btw_symm h₁
  have hCB : C ≠ B := ne₁₃_of_btw h₁
  have hBD : B ≠ D := ne₂₃_of_btw h₂
  have hCD : C ≠ D := by
    intro hcd
    exact ElemPlane.btw_asymm hBAC (hcd ▸ h₂)
  obtain ⟨l, hCl, hAl, hBl⟩ := ElemPlane.btw_collinear h₁
  have hDl : On D l := on₃_of_btw h₂ hAl hBl
  rcases ElemPlane.btw_total hCl hBl hDl hCB hBD hCD with h | h | h
  · exact h
  · exact absurd h₂ (ElemPlane.btw_asymm (btw_outer hBAC h))
  · exfalso
    rcases btw_or_btw_of_onRay (Ne.symm' hCB) (onRay_of_btw_mid (ElemPlane.btw_symm h))
        (onRay_of_btw_mid hBAC) (Ne.symm' hBD) (Ne.symm' (ne₁₂_of_btw hBAC))
        (Ne.symm' (ne₁₃_of_btw h₂)) with hc | hc
    · exact ElemPlane.btw_asymm hc (ElemPlane.btw_symm h₂)
    · exact ElemPlane.btw_asymm hc h₂

/-- **On one ray from `E`, the nearer point lies between `E` and the farther one.**  Ray
trichotomy plus C.N. 5. -/
private theorem btw_of_segLt_onRay' [ElemDim P] {E A Y Z : P} (hEA : E ≠ A)
    (hY : OnRay E A Y) (hYE : Y ≠ E) (hZ : OnRay E A Z) (hZE : Z ≠ E)
    (hlt : SegLt E Y E Z) : Btw E Y Z := by
  have hYZ : Y ≠ Z := by
    intro h
    subst h
    exact cn5_not_segLt_self E Y hlt
  rcases btw_or_btw_of_onRay hEA hY hZ hYE hZE hYZ with h | h
  · exact h
  · exact absurd hlt (fun hlt' => segLt_asymm hlt' ⟨Z, h, segCong_refl E Z⟩)

/-! ## §2  The hypotenuse of a right-angled triangle is the greatest side -/

/--
**The side subtending a right angle is greater than either of the sides containing it.**
`∠BAE` right gives `EA < EB`.

Euclid nowhere states this as a proposition, and nowhere needs to: it is Props. 1.16 and
1.19 in two lines, and it is what makes "let `CA` be drawn through to `F`" a legitimate
reading of the II.11 figure rather than a diagram accident.  The exterior angle of the
triangle `EBA` at `A` — the supplement of the right angle `∠BAE` along `BA` produced — is
itself right [Def. 1.10], and exceeds the interior angle at `B` [Prop. 1.16]; the two right
angles are equal [Post. 4]; so `∠EBA < ∠BAE`, and Prop. 1.19 gives the side.
-/
theorem segLt_of_isRight [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {A B E : P} (hr : IsRight B A E) :
    SegLt E A E B := by
  have hncBAE : ¬ Collinear B A E := hr.1
  have hncEAB : ¬ Collinear E A B := fun h => hncBAE (coll_swap₁₂ (h.perm₂₃)).perm₂₃
  have hncEBA : ¬ Collinear E B A := fun h => hncEAB h.perm₂₃
  have hBA : B ≠ A := ne₁₂_of_not_collinear hncBAE
  -- produce `BA` beyond `A`  [Post. 2]
  obtain ⟨G, hBAG⟩ := ElemPlane.btw_extend hBA
  -- the exterior angle at `A` exceeds the interior angle at `B`  [Prop. 1.16]
  have hext : AngLt E B A G A E := prop_I_16_adjacent hncEBA hBAG
  -- and is itself right, being the supplement of `∠BAE`  [Def. 1.10]
  have hrGAE : IsRight G A E := isRight_supp hr hBAG
  -- the two right angles are equal  [Post. 4]
  have hcong : AngCong G A E B A E := ElemAngles.post_4 hrGAE hr
  have hlt : AngLt E B A B A E := angLt_congr_right hncBAE hext hcong
  exact prop_I_19_unconditional hncEAB hlt

/-! ## §3  The construction -/

/--
**II.11's construction, complete.**  From a given straight-line `AB` — `A ≠ B` and nothing
else — Euclid's figure is built and the section point `H` is produced.

Every conjunct below is a step of `Book2.tex:890-896`, in his order:

* `Square A B D C` — "let the square `ABDC` be described on `AB`" [Prop. 1.46], with
  `SegCong A C A B` the side equality the rest of the argument uses;
* `Bisects E C A` — "let `AC` be cut in half at point `E`" [Prop. 1.10].  This is **verbatim
  `prop_II_6`'s first hypothesis** at the instance II.11 cites it (`PII_06.lean:77`,
  `hC : Bisects C A B`, here `C := E`, `A := C`, `B := A`);
* `ComposedOf C F A` — "let `CA` be drawn through to `F`" [Post. 2].  This is **verbatim
  `prop_II_6`'s second hypothesis** at the same instance (`hD : ComposedOf A D B`);
* `SegCong E F E B` — "let `EF` be made equal to `BE`" [Prop. 1.3];
* `IsRight B A E` — the right angle at `A` that Euclid invokes Prop. 1.47 for
  ("For the angle at `A` (is) a right-angle", `Book2.tex:905`);
* `Btw A H B` with `SegCong A H A F` — the section, and `AH` is the piece Euclid squares.

So the two source citations of the second paragraph, Prop. 2.6 and Prop. 1.47, are each
handed their own antecedent by this theorem; nothing about the figure is supplied to it.
-/
theorem exists_ii11_figure [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B : P} (hAB : A ≠ B) :
    ∃ C D E F H : P,
      Square A B D C ∧ SegCong A C A B ∧
      Bisects E C A ∧
      ComposedOf C F A ∧ SegCong E F E B ∧
      IsRight B A E ∧
      Btw A H B ∧ SegCong A H A F := by
  -- "let the square `ABDC` be described on `AB`"  [Prop. 1.46]
  obtain ⟨D, C, hsq⟩ := prop_I_46 hAB
  obtain ⟨s₁, s₂, s₃, r₀, -, -, -⟩ := id hsq
  have hACAB : SegCong A C A B :=
    segCong_flip_left (segCong_symm (segCong_trans' (segCong_trans' s₁ s₂) s₃))
  have hncCAB : ¬ Collinear C A B := r₀.1
  have hAC : A ≠ C := Ne.symm' (ne₁₂_of_not_collinear hncCAB)
  -- "let `AC` be cut in half at point `E`"  [Prop. 1.10]
  obtain ⟨E, hAEC, hAEEC⟩ := prop_I_10 hAC
  have hCEA : Btw C E A := ElemPlane.btw_symm hAEC
  have hCEEA : SegCong C E E A :=
    segCong_flip_left (segCong_symm (segCong_flip_left hAEEC))
  have hAE : A ≠ E := ne₁₂_of_btw hAEC
  have hEA : E ≠ A := Ne.symm' hAE
  -- "let `BE` be joined": `E`, `A`, `B` are a genuine triangle
  have hncEAB : ¬ Collinear E A B := by
    rintro ⟨l, hEl, hAl, hBl⟩
    obtain ⟨q, hAq, hEq, hCq⟩ := ElemPlane.btw_collinear hAEC
    exact hncCAB ⟨l, ElemPlane.line_unique hAE hAq hEq hAl hEl ▸ hCq, hAl, hBl⟩
  -- the angle at `A` is right, `E` lying on the side `AC` of the square  [arm-invariance]
  have hrEAB : IsRight E A B :=
    isRight_congr r₀ hncEAB (angCong_symm (ElemAngleArm.arm (Y := B) (onRay_of_btw_mid hAEC) hEA))
  have hrBAE : IsRight B A E := isRight_flip hrEAB
  have hEB : E ≠ B := ne₁₃_of_not_collinear hncEAB
  -- "let `CA` be drawn through to `F`, and let `EF` be made equal to `BE`"  [Post. 2, Prop. 1.3]
  obtain ⟨F, hFray, hFE, hEFEB⟩ := segment_transfer hEA hEB
  have hEAEB : SegLt E A E B := segLt_of_isRight hrBAE
  have hEAEF : SegLt E A E F :=
    segLt_congr_right (Ne.symm' hFE) hEAEB (segCong_symm hEFEB)
  have hEAF : Btw E A F :=
    btw_of_segLt_onRay' hEA (Or.inr (Or.inl rfl)) hAE hFray hFE hEAEF
  have hCAF : Btw C A F := btw_outer₂' hCEA hEAF
  -- "`EB` is less than `EA` and `AB` together"  [Prop. 1.20], so `F` falls short of `D₀`
  have hncAEB : ¬ Collinear A E B := fun h => hncEAB (coll_swap₁₂ h)
  obtain ⟨D₀, hEAD₀, hAD₀AB, hEBED₀⟩ := prop_I_20_unconditional hncAEB
  have hEFED₀ : SegLt E F E D₀ := by
    obtain ⟨X, hX, hEBEX⟩ := hEBED₀
    exact ⟨X, hX, segCong_trans' hEFEB hEBEX⟩
  have hEFD₀ : Btw E F D₀ :=
    btw_of_segLt_onRay' hEA hFray hFE (onRay_of_btw hEAD₀)
      (Ne.symm' (ne₁₃_of_btw hEAD₀)) hEFED₀
  have hAFD₀ : Btw A F D₀ := btw_inner hEAF hEFD₀
  -- `AF < AD₀ ≅ AB`: the witness of this comparison is the section point
  have hAFAB : SegLt A F A B :=
    segLt_congr_right hAB ⟨F, hAFD₀, segCong_refl A F⟩ hAD₀AB
  obtain ⟨H, hAHB, hAFAH⟩ := hAFAB
  exact ⟨C, D, E, F, H, hsq, hACAB, ⟨hCEA, hCEEA⟩, hCAF, hEFEB, hrBAE, hAHB,
    segCong_symm hAFAH⟩

/-! ## §4  The two countermodels, closed -/

/--
**The section point exists, and so do the two figures II.11's conclusion quantifies over.**

This is the statement that closes both of II.11's countermodels at once
(`books/book-ii/repair-v2/COUNTERMODELS.md`, II.11):

* **(a) the integer line.**  `Btw A H B` is now *proved* from `A ≠ B`.  A model of the binder
  list below in which `0` and `1` have no point between them would refute a theorem, so no
  such model exists — the existential is no longer an unbacked assertion that a density-free
  base happens not to supply.
* **(b) the real line, vacuity.**  `∃ R, RectOn R A B B H` and `∃ S, SqOn S A H` are proved,
  so the inner `∀ R S, … → FigEq R S` of II.11's conclusion is **not** vacuous at any model of
  this base: it ranges over figures that are there.  On the real line no `Rect` and no
  `Square` exists at all, which is precisely why the real line cannot model this theorem.

Neither closure is a strengthening of what Euclid claims: he *describes* both figures
(`Book2.tex:891`, "let the square `ABDC` be described on `AB`"; `:894`, "let the square `FH`
be described on `AF`"), so their existence is part of his construction, not an addition to it.
-/
theorem exists_ii11_section [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {A B : P} (hAB : A ≠ B) :
    ∃ H : P, Btw A H B ∧ (∃ R : Fig P, RectOn R A B B H) ∧ (∃ S : Fig P, SqOn S A H) := by
  obtain ⟨-, -, -, -, H, -, -, -, -, -, -, hAHB, -⟩ := exists_ii11_figure (P := P) hAB
  exact ⟨H, hAHB, exists_rectOn hAB (Ne.symm' (ne₂₃_of_btw hAHB)),
    exists_sqOn (ne₁₂_of_btw hAHB)⟩

/-! ## §5  Audit -/

/-- info: 'Elements.BookII.segLt_of_isRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segLt_of_isRight

/-- info: 'Elements.BookII.exists_ii11_figure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_ii11_figure

/-- info: 'Elements.BookII.exists_ii11_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_ii11_section

end BookII
end Elements
