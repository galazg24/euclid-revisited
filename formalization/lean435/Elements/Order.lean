module

public import Elements.Basic

@[expose] public section


/-!
# The plane-separation and ray-order toolkit

Everything here is **proved**; this file adds no assumptions.  It is the metric-free
re-proof of the order infrastructure that doc 08 §5.2 calls "the single largest re-proof
job in the carry-over", and it is where the compound betweenness facts that Euclid reads
off the diagram — and that the old track bought with `dist`-arithmetic — are derived from
Pasch, plane separation and the Hilbert II fields alone.

The two consumers that matter:

* `btw_of_onRay_extend` — "any point of the ray `O→F`, where `Btw A O F`, lies beyond `O`
  as seen from `A`".  Used by Props. 1.1 and 1.2 to place the circle-ray intersection
  points (`Btw A B G`, `Btw D B G`).
* `onRay_cong_unique` — **uniqueness of segment transfer, as a theorem**: two points of a
  ray at congruent distances from its origin coincide.  Its proof is ray trichotomy plus
  C.N. 5, exactly as doc 08 §6.4 predicted ("uniqueness moves from Block C to Euclid's own
  C.N. 5").  Used by Props. 1.1–1.3 and by `segment_transfer_unique`.

Dependency note (honest signature discipline): every lemma from `exists_off_line` down
consumes `[ElemDim P]`, because the auxiliary-line constructions need a point off a given
line.  The lemmas up to and including `sameSide_trans` do **not** — the collinear case of
transitivity is handled by `line_two_points`, not by dimension.
-/

namespace Elements

universe u

section Incidence

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  A line through the two outer points of a betweenness triple carries the
whole triple (third point). -/
theorem on₃_of_btw {A B C : P} {l : Line P} (h : Btw A B C)
    (hA : On A l) (hB : On B l) : On C l := by
  obtain ⟨m, hAm, hBm, hCm⟩ := ElemPlane.btw_collinear h
  rw [ElemPlane.line_unique (ne₁₂_of_btw h) hA hB hAm hBm]
  exact hCm

/-- AUXILIARY.  A line through the two outer points carries the middle point. -/
theorem onMid_of_btw {A X C : P} {l : Line P} (h : Btw A X C)
    (hA : On A l) (hC : On C l) : On X l := by
  obtain ⟨m, hAm, hXm, hCm⟩ := ElemPlane.btw_collinear h
  rw [ElemPlane.line_unique (ne₁₃_of_btw h) hA hC hAm hCm]
  exact hXm

/-- AUXILIARY.  A ray lies on the line of its origin and defining point. -/
theorem on_of_onRay {O A X : P} {g : Line P} (h : OnRay O A X) (hOA : O ≠ A)
    (hO : On O g) (hA : On A g) : On X g := by
  rcases h with rfl | rfl | hb | hb
  · exact hO
  · exact hA
  · exact onMid_of_btw hb hO hA
  · exact on₃_of_btw hb hO hA

/-- AUXILIARY.  There is a point off any given line.  The **principal** consumer of
`ElemDim`, and the one from which almost all its other consumptions descend.  (It was "the
one consumer"; there are now three direct call sites of `three_noncollinear` — this one,
`exists_line_through` below, and `Area.figEq_all_true_refutes_cn5`.) -/
theorem exists_off_line [ElemDim P] (l : Line P) : ∃ Q : P, ¬ On Q l := by
  obtain ⟨A, B, C, _, _, _, hnc⟩ := ElemDim.three_noncollinear (P := P)
  by_contra hall
  refine hnc ⟨l, ?_, ?_, ?_⟩ <;> (refine byContra fun h => hall ⟨_, h⟩)

/-- AUXILIARY.  If `m` passes through `S ∈ l` and through a point `Q ∉ l`, then `m` meets
`l` only at `S`. -/
theorem not_on_of_other_line {S Q X : P} {l m : Line P}
    (hSl : On S l) (hSm : On S m) (hQm : On Q m) (hQ : ¬ On Q l)
    (hXl : On X l) (hXS : X ≠ S) : ¬ On X m := fun hXm =>
  hQ (ElemPlane.line_unique hXS hXl hSl hXm hSm ▸ hQm)

/-- AUXILIARY.  Two distinct points of a line and a point off it form a non-collinear
triple.  (The workhorse for the "genuine triangle" side conditions of the SAS applications
from Prop. 1.5 on: Euclid's diagram carries them silently.) -/
theorem not_collinear_of_off_line {X Y Z : P} {l : Line P} (hXY : X ≠ Y)
    (hX : On X l) (hY : On Y l) (hZ : ¬ On Z l) : ¬ Collinear X Y Z :=
  fun ⟨_, hXk, hYk, hZk⟩ => hZ (ElemPlane.line_unique hXY hXk hYk hX hY ▸ hZk)

/-- AUXILIARY.  Every point lies on some line.  Not a postulate: with `[ElemDim P]` the
plane has two distinct points, and Post. 1 draws a line through the given point and one of
them.  (Needed only to discharge the fully degenerate branches of the non-collinearity
lemmas below, which Euclid never contemplates.) -/
theorem exists_line_through [ElemDim P] (A : P) : ∃ l : Line P, On A l := by
  obtain ⟨X, Y, _, hXY, _, _, _⟩ := ElemDim.three_noncollinear (P := P)
  by_cases hAX : A = X
  · obtain ⟨l, hXl, _⟩ := ElemPlane.post_1 hXY
    exact ⟨l, by rw [hAX]; exact hXl⟩
  · obtain ⟨l, hAl, _⟩ := ElemPlane.post_1 hAX
    exact ⟨l, hAl⟩

/-- AUXILIARY.  A non-collinear triple has distinct first two points.  Euclid's "triangle"
(Def. 1.19) carries this silently. -/
theorem ne₁₂_of_not_collinear [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) : A ≠ B := by
  intro he
  by_cases hAC : A = C
  · obtain ⟨l, hAl⟩ := exists_line_through (P := P) A
    exact h ⟨l, hAl, by rw [← he]; exact hAl, by rw [← hAC]; exact hAl⟩
  · obtain ⟨l, hAl, hCl⟩ := ElemPlane.post_1 hAC
    exact h ⟨l, hAl, by rw [← he]; exact hAl, hCl⟩

/-- AUXILIARY.  A non-collinear triple has distinct outer points. -/
theorem ne₁₃_of_not_collinear [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) : A ≠ C := by
  intro he
  by_cases hAB : A = B
  · obtain ⟨l, hAl⟩ := exists_line_through (P := P) A
    exact h ⟨l, hAl, by rw [← hAB]; exact hAl, by rw [← he]; exact hAl⟩
  · obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
    exact h ⟨l, hAl, hBl, by rw [← he]; exact hAl⟩

end Incidence

section Separation

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  `SameSide` is symmetric. -/
theorem sameSide_symm {l : Line P} {A B : P} (h : SameSide l A B) : SameSide l B A :=
  ⟨h.2.1, h.1, fun ⟨X, hX, hb⟩ => h.2.2 ⟨X, hX, ElemPlane.btw_symm hb⟩⟩

/-- AUXILIARY.  `SameSide` is reflexive on points off the line. -/
theorem sameSide_refl {l : Line P} {A : P} (hA : ¬ On A l) : SameSide l A A :=
  ⟨hA, hA, fun ⟨_, _, hb⟩ => (ElemPlane.btw_ne hb).2.2 rfl⟩

/-- AUXILIARY.  A crossing exhibits separation. -/
theorem sep_of_btw {l : Line P} {A X B : P} (hX : On X l)
    (hA : ¬ On A l) (hB : ¬ On B l) (h : Btw A X B) : Sep l A B :=
  ⟨hA, hB, X, hX, h⟩

/-- AUXILIARY.  For two points off a line, classically: same side or separated. -/
theorem sameSide_or_sep {l : Line P} {A B : P} (hA : ¬ On A l) (hB : ¬ On B l) :
    SameSide l A B ∨ Sep l A B := by
  by_cases h : ∃ X, On X l ∧ Btw A X B
  · exact Or.inr ⟨hA, hB, h⟩
  · exact Or.inl ⟨hA, hB, h⟩

/-- AUXILIARY.  Transitivity of `SameSide`, non-collinear case — **Pasch's one job at this
stage**.  If `l` misses the triangle `ABC`'s vertices and does not cross `AB` or `BC`, it
does not cross `AC`: a crossing of `AC` would, by Pasch, force one of the other two. -/
theorem sameSide_trans_noncol {l : Line P} {A B C : P} (hnc : ¬ Collinear A B C)
    (h₁ : SameSide l A B) (h₂ : SameSide l B C) : SameSide l A C := by
  refine ⟨h₁.1, h₂.2.1, fun ⟨X, hXl, hAXC⟩ => ?_⟩
  have hnc' : ¬ ∃ m : Line P, On A m ∧ On C m ∧ On B m :=
    fun ⟨m, hA, hC, hB⟩ => hnc ⟨m, hA, hB, hC⟩
  rcases ElemPlane.pasch hnc' h₁.1 h₂.2.1 h₁.2.1 ⟨X, hXl, hAXC⟩ with
    ⟨Y, hYl, hAYB⟩ | ⟨Z, hZl, hCZB⟩
  · exact h₁.2.2 ⟨Y, hYl, hAYB⟩
  · exact h₂.2.2 ⟨Z, hZl, ElemPlane.btw_symm hCZB⟩

/--
AUXILIARY.  **Transitivity of `SameSide`, in general.**

The collinear case is the delicate one, and it is the consumer that forced the Block C
field `line_two_points` (Hilbert I.3a): with `A`, `B`, `C` on one line `g`, pick a point
`D` of `l` off `g`, produce `DA` beyond `A` to `E` (so `E` is off both lines and on the
same side as `A`), and run the non-collinear case three times through `E`.  This is
Hilbert's classical argument; nothing here is new mathematics, only new to this base.
-/
theorem sameSide_trans {l : Line P} {A B C : P}
    (h₁ : SameSide l A B) (h₂ : SameSide l B C) : SameSide l A C := by
  by_cases hAB : A = B
  · exact hAB ▸ h₂
  by_cases hBC : B = C
  · exact hBC ▸ h₁
  by_cases hAC : A = C
  · exact hAC ▸ sameSide_refl h₁.1
  by_cases hcol : Collinear A B C
  case neg => exact sameSide_trans_noncol hcol h₁ h₂
  obtain ⟨g, hAg, hBg, hCg⟩ := hcol
  -- `l ≠ g`, and a point `D` of `l` off `g`:
  have hlg : l ≠ g := fun he => h₁.1 (he ▸ hAg)
  obtain ⟨D₁, D₂, hD12, hD₁l, hD₂l⟩ := ElemPlane.line_two_points (P := P) l
  have hD : ∃ D : P, On D l ∧ ¬ On D g := by
    by_cases h1 : On D₁ g
    · refine ⟨D₂, hD₂l, fun h2 => hlg ?_⟩
      exact ElemPlane.line_unique hD12 hD₁l hD₂l h1 h2 ▸ rfl
      -- (two common points force `l = g`)
    · exact ⟨D₁, hD₁l, h1⟩
  obtain ⟨D, hDl, hDg⟩ := hD
  have hDA : D ≠ A := fun he => hDg (he ▸ hAg)
  -- produce `DA` beyond `A`:
  obtain ⟨E, hE⟩ := ElemPlane.btw_extend hDA
  have hAE : A ≠ E := ne₂₃_of_btw hE
  have hEl : ¬ On E l := fun hEl =>
    h₁.1 (onMid_of_btw hE hDl hEl)
  have hEg : ¬ On E g := by
    intro hEg
    obtain ⟨m, hDm, hAm, hEm⟩ := ElemPlane.btw_collinear hE
    exact hDg (ElemPlane.line_unique hAE hAm hEm hAg hEg ▸ hDm)
  -- `A` and `E` are on the same side of `l`:
  have hAEs : SameSide l A E := by
    refine ⟨h₁.1, hEl, fun ⟨Y, hYl, hAYE⟩ => ?_⟩
    obtain ⟨m, hDm, hAm, hEm⟩ := ElemPlane.btw_collinear hE
    have hYm : On Y m := onMid_of_btw hAYE hAm hEm
    by_cases hYD : Y = D
    · exact ElemPlane.btw_asymm hE (hYD ▸ hAYE)
    · exact h₁.1 (ElemPlane.line_unique hYD hYl hDl hYm hDm ▸ hAm)
  -- three non-collinear transitivities through `E`:
  have hncEAB : ¬ Collinear E A B := fun ⟨m, hEm, hAm, hBm⟩ =>
    hEg (ElemPlane.line_unique hAB hAm hBm hAg hBg ▸ hEm)
  have hncEBC : ¬ Collinear E B C := fun ⟨m, hEm, hBm, hCm⟩ =>
    hEg (ElemPlane.line_unique hBC hBm hCm hBg hCg ▸ hEm)
  have hncAEC : ¬ Collinear A E C := fun ⟨m, hAm, hEm, hCm⟩ =>
    hEg (ElemPlane.line_unique hAC hAm hCm hAg hCg ▸ hEm)
  have s1 : SameSide l E B := sameSide_trans_noncol hncEAB (sameSide_symm hAEs) h₁
  have s2 : SameSide l E C := sameSide_trans_noncol hncEBC s1 h₂
  exact sameSide_trans_noncol hncAEC hAEs s2

/-- AUXILIARY.  Separation propagates along a side: if `l` separates `A` from `B` and `C`
is on `B`'s side, then `l` separates `A` from `C`. -/
theorem sep_of_sep_of_sameSide {l : Line P} {A B C : P}
    (h₁ : Sep l A B) (h₂ : SameSide l B C) : Sep l A C := by
  rcases sameSide_or_sep h₁.1 h₂.2.1 with hs | hsep
  · exact absurd (sameSide_trans hs (sameSide_symm h₂)).2.2 (fun hn => hn h₁.2.2)
  · exact hsep

/-- AUXILIARY.  **A point of a segment is on the same side of any line through the far
endpoint as the near endpoint.**  If `Btw A D B`, the line `l` carries `B` and misses `A`,
then `D` and `A` are on the same side of `l`: the segment `DA` lies on the line `ADB`, which
meets `l` only at `B`, and `Btw D B A` is excluded by Hilbert II.3.  Euclid: diagrammatic —
the step behind every "the cut-off point lies inside the angle". -/
theorem sameSide_of_btw_end {A B D : P} {l : Line P} (h : Btw A D B)
    (hBl : On B l) (hAl : ¬ On A l) : SameSide l D A := by
  obtain ⟨g, hAg, hDg, hBg⟩ := ElemPlane.btw_collinear h
  have hDl : ¬ On D l := fun hD =>
    hAl (ElemPlane.line_unique (ne₂₃_of_btw h) hDg hBg hD hBl ▸ hAg)
  refine ⟨hDl, hAl, fun ⟨X, hXl, hDXA⟩ => ?_⟩
  have hXg : On X g := onMid_of_btw hDXA hDg hAg
  by_cases hXB : X = B
  · exact ElemPlane.btw_asymm (ElemPlane.btw_symm h) (hXB ▸ hDXA)
  · exact hAl (ElemPlane.line_unique hXB hXg hBg hXl hBl ▸ hAg)

/-- AUXILIARY.  **A point of the base of a triangle is interior to the opposite angle.**
For a genuine triangle `ABC` and `Btw A D B`, the point `D` is interior to the angle at `C`.
Euclid reads this off the diagram wherever he cuts a side and joins the cut point to the
opposite vertex (Props. 1.6, 1.7, 1.9, 1.10, …). -/
theorem interiorAngle_of_btw {A B C D : P} (hnc : ¬ Collinear A B C) (h : Btw A D B) :
    InteriorAngle B C A D :=
  ⟨fun l hCl hBl => sameSide_of_btw_end h hBl (fun hA => hnc ⟨l, hA, hBl, hCl⟩),
   fun m hCm hAm => sameSide_of_btw_end (ElemPlane.btw_symm h) hAm
     (fun hB => hnc ⟨m, hAm, hB, hCm⟩)⟩

/-- **C.N. 5 for angles, working form — DERIVED (stage E2).**  A point of a triangle's base
subtends, at the opposite vertex, an angle less than the whole angle there: for a genuine
triangle `ABC` and `Btw A D B`, `∠BCD < ∠BCA`.  Assumption-free: `interiorAngle_of_btw`
(plane separation) composed with `cn5_angLt_of_interior` (definitional).  This is the shape
Euclid uses whenever he cuts a side and joins the cut point to the opposite vertex — the
"`ACD` is greater than `BCD`" of Prop. 1.7 and, via arm-invariance, the "`ECD` is greater
than `ECF`" of Prop. 1.16. -/
theorem angLt_of_btw {A B C D : P} (hnc : ¬ Collinear A B C) (h : Btw A D B) :
    AngLt B C D B C A :=
  cn5_angLt_of_interior (interiorAngle_of_btw hnc h)

end Separation

section Rays

variable {P : Type u} [ElemPlane P]

/--
AUXILIARY.  A non-origin point of a ray is on the same side, of any other line `m` through
the origin, as the ray's defining point.  The workhorse behind both ray lemmas below.
-/
theorem sameSide_of_onRay {O A X : P} {m : Line P} (hOm : On O m)
    (h : OnRay O A X) (hXO : X ≠ O) (hAm : ¬ On A m) (hXm : ¬ On X m) :
    SameSide m X A := by
  have hOA : O ≠ A := fun he => hAm (he ▸ hOm)
  obtain ⟨g, hOg, hAg⟩ := ElemPlane.post_1 hOA
  refine ⟨hXm, hAm, fun ⟨Y, hYm, hXYA⟩ => ?_⟩
  have hXA : X ≠ A := ne₁₃_of_btw hXYA
  have hXg : On X g := on_of_onRay h hOA hOg hAg
  have hYg : On Y g := onMid_of_btw hXYA hXg hAg
  have hYO : Y = O := by
    -- (`Y ≠ O` on both `m` and `g` forces `m = g`, putting `A` on `m`)
    by_contra hYO
    have hmg : m = g := ElemPlane.line_unique hYO hYm hOm hYg hOg
    exact (hmg ▸ hAm) hAg
  rcases h with rfl | rfl | hb | hb
  · exact hXO rfl
  · exact hXA rfl
  · exact ElemPlane.btw_asymm hb (hYO ▸ hXYA)
  · exact ElemPlane.btw_asymm hb (ElemPlane.btw_symm (hYO ▸ hXYA))

/--
AUXILIARY.  **The produced-ray lemma.**  If `Btw A O F` (the ray `O→F` points away from
`A`) then every non-origin point `G` of the ray `O→F` has `Btw A O G`.

This is the diagram-reading Euclid does at Prop. 1.2 ("`G` is on the production of `DB`
beyond `B`, so `B` is between `D` and `G`") and at the outside-point step of Prop. 1.1.
Consumes `[ElemDim P]`: the proof runs plane separation against an auxiliary line through
`O`, which requires a point off the line `AOF`.
-/
theorem btw_of_onRay_extend [ElemDim P] {A O F G : P}
    (h₁ : Btw A O F) (h₂ : OnRay O F G) (hGO : G ≠ O) : Btw A O G := by
  have hOF : O ≠ F := ne₂₃_of_btw h₁
  obtain ⟨g, hAg, hOg, hFg⟩ := ElemPlane.btw_collinear h₁
  have hGg : On G g := on_of_onRay h₂ hOF hOg hFg
  obtain ⟨Q, hQ⟩ := exists_off_line (P := P) g
  have hOQ : O ≠ Q := fun he => hQ (he ▸ hOg)
  obtain ⟨m, hOm, hQm⟩ := ElemPlane.post_1 hOQ
  have hAm : ¬ On A m := not_on_of_other_line hOg hOm hQm hQ hAg (ne₁₂_of_btw h₁)
  have hFm : ¬ On F m := not_on_of_other_line hOg hOm hQm hQ hFg (Ne.symm' hOF)
  have hGm : ¬ On G m := not_on_of_other_line hOg hOm hQm hQ hGg hGO
  have sAG : Sep m A G :=
    sep_of_sep_of_sameSide (sep_of_btw hOm hAm hFm h₁)
      (sameSide_symm (sameSide_of_onRay hOm h₂ hGO hFm hGm))
  obtain ⟨-, -, Y, hYm, hAYG⟩ := sAG
  have hYg : On Y g := onMid_of_btw hAYG hAg hGg
  have hYO : Y = O := by
    by_contra hYO
    exact hQ (ElemPlane.line_unique hYO hYm hOm hYg hOg ▸ hQm)
  exact hYO ▸ hAYG

/--
AUXILIARY.  **Two points beyond `O` on the production of `AO` lie on one ray from `O`.**
From `Btw A O X` and `Btw A O Y`: `Y` is on the ray `O→X`.  This is the diagram-reading
Euclid does at Prop. 1.5 (his `F` "at random on `BD`" and the produced point `D` name the
*same* under-base angle at `B`), and it is the **first consumer of the `two_sides` field**
— exactly as REPORT-E0's liveness ledger predicted (first expected consumer: the
Props. 1.5–1.7 configurations).  Proof: an auxiliary line `m` through `O` separates `A`
from `X` and from `Y` (the crossings are at `O` itself), so by `two_sides` it does not
separate `X` from `Y`; `Btw X O Y` would make it do so; line trichotomy leaves the two
ray disjuncts.  Consumes `[ElemDim P]` (the off-line point for `m`). -/
theorem onRay_of_btw_of_btw [ElemDim P] {A O X Y : P}
    (hX : Btw A O X) (hY : Btw A O Y) : OnRay O X Y := by
  by_cases hXY : X = Y
  · exact hXY ▸ onRay_self O X
  obtain ⟨g, hAg, hOg, hXg⟩ := ElemPlane.btw_collinear hX
  have hYg : On Y g := on₃_of_btw hY hAg hOg
  obtain ⟨Q, hQ⟩ := exists_off_line (P := P) g
  have hOQ : O ≠ Q := fun he => hQ (he ▸ hOg)
  obtain ⟨m, hOm, hQm⟩ := ElemPlane.post_1 hOQ
  have hAm : ¬ On A m := not_on_of_other_line hOg hOm hQm hQ hAg (ne₁₂_of_btw hX)
  have hXm : ¬ On X m := not_on_of_other_line hOg hOm hQm hQ hXg (Ne.symm' (ne₂₃_of_btw hX))
  have hYm : ¬ On Y m := not_on_of_other_line hOg hOm hQm hQ hYg (Ne.symm' (ne₂₃_of_btw hY))
  -- `m` separates `A` from both `X` and `Y` (crossing at `O`), so not `X` from `Y`:
  have hnoZ : ¬ ∃ Z, On Z m ∧ Btw X Z Y :=
    ElemPlane.two_sides hAm hXm hYm ⟨O, hOm, hX⟩ ⟨O, hOm, hY⟩
  rcases ElemPlane.btw_total hXg hOg hYg (Ne.symm' (ne₂₃_of_btw hX)) (ne₂₃_of_btw hY) hXY
    with hb | hb | hb
  · exact absurd ⟨O, hOm, hb⟩ hnoZ
  · exact onRay_of_btw hb
  · exact onRay_of_btw_mid (ElemPlane.btw_symm hb)

/--
AUXILIARY.  **Ray trichotomy.**  Two distinct non-origin points of one ray are ordered:
one lies between the origin and the other.  Consumes `[ElemDim P]` (auxiliary line through
the origin). -/
theorem btw_or_btw_of_onRay [ElemDim P] {O A X Y : P} (hOA : O ≠ A)
    (hX : OnRay O A X) (hY : OnRay O A Y) (hXO : X ≠ O) (hYO : Y ≠ O)
    (hXY : X ≠ Y) : Btw O X Y ∨ Btw O Y X := by
  obtain ⟨g, hOg, hAg⟩ := ElemPlane.post_1 hOA
  have hXg : On X g := on_of_onRay hX hOA hOg hAg
  have hYg : On Y g := on_of_onRay hY hOA hOg hAg
  obtain ⟨Q, hQ⟩ := exists_off_line (P := P) g
  have hOQ : O ≠ Q := fun he => hQ (he ▸ hOg)
  obtain ⟨m, hOm, hQm⟩ := ElemPlane.post_1 hOQ
  have hAm : ¬ On A m := not_on_of_other_line hOg hOm hQm hQ hAg (Ne.symm' hOA)
  have hXm : ¬ On X m := not_on_of_other_line hOg hOm hQm hQ hXg hXO
  have hYm : ¬ On Y m := not_on_of_other_line hOg hOm hQm hQ hYg hYO
  have sXY : SameSide m X Y :=
    sameSide_trans (sameSide_of_onRay hOm hX hXO hAm hXm)
      (sameSide_symm (sameSide_of_onRay hOm hY hYO hAm hYm))
  rcases ElemPlane.btw_total hXg hOg hYg hXO (Ne.symm' hYO) hXY with hb | hb | hb
  · exact absurd ⟨O, hOm, hb⟩ sXY.2.2
  · exact Or.inl hb
  · exact Or.inr (ElemPlane.btw_symm hb)

/--
**Uniqueness of segment transfer — a THEOREM, from C.N. 5.**

Two points of the ray `O→A`, both distinct from the origin, at congruent distances from
`O`, coincide.  This is the uniqueness clause of the old track's `segment_construction`
axiom (Block C there), derived here from ray trichotomy plus C.N. 5 ("the whole is greater
than the part", via `not_segCong_of_btw`) — exactly the provenance improvement doc 08 §6.4
promised.  Consumed by Props. 1.1–1.3 and re-exported as `segment_transfer_unique` in
`Elements/BookI.lean`.
-/
theorem onRay_cong_unique [ElemDim P] {O A X Y : P} (hOA : O ≠ A)
    (hX : OnRay O A X) (hY : OnRay O A Y) (hXO : X ≠ O) (hYO : Y ≠ O)
    (hc : SegCong O X O Y) : X = Y := by
  by_contra hXY
  rcases btw_or_btw_of_onRay hOA hX hY hXO hYO hXY with hb | hb
  · exact not_segCong_of_btw hb hc
  · exact not_segCong_of_btw hb (segCong_symm hc)

end Rays

/-! ## Comparison and order glue

Three one-line conveniences.  **They were proved at stage E9, inside
`Elements/BookI_12_22_23.lean`, and moved here VERBATIM at stage V4** (work stream WS-E2)
so that `Elements/BookI_Equidist.lean` — which consumes all three — can sit *below*
`Elements/BookI_09_12.lean` in the import order and discharge `EquidistOffLineHyp` there.
Neither proof changed; each uses only `Elements/Basic.lean` and the produced-ray lemma
above.  See `docs/WS-E2-REPORT.md` §2. -/

section Glue

variable {P : Type u} [ElemPlane P]

/-- AUXILIARY.  A congruent straight-line may replace the **lesser** side of `<`.  Needs
nothing but C.N. 1: the witness is untouched. -/
theorem segLt_congr_left {A B A' B' C D : P} (hc : SegCong A B A' B') (h : SegLt A B C D) :
    SegLt A' B' C D := by
  obtain ⟨W, hW, hcw⟩ := h
  exact ⟨W, hW, ElemPlane.segCong_trans hc hcw⟩

/-- AUXILIARY.  `AB < CD` gives `BA < CD`. -/
theorem segLt_flip_left {A B C D : P} (h : SegLt A B C D) : SegLt B A C D :=
  segLt_congr_left (ElemPlane.segCong_rev A B) h

/--
AUXILIARY.  **Inner transitivity of betweenness** (Hilbert's Theorem 4).  From `Btw W X Y`
and `Btw W Y Z` follows `Btw X Y Z`.  Euclid: diagrammatic throughout.

Proof: `Btw Z Y W` says the ray `Y→W` points away from `Z`, and `X` is a non-origin point of
that ray (`Btw Y X W`), so `Btw Z Y X` by the produced-ray lemma.
-/
theorem btw_inner [ElemDim P] {W X Y Z : P} (h₁ : Btw W X Y) (h₂ : Btw W Y Z) :
    Btw X Y Z :=
  ElemPlane.btw_symm
    (btw_of_onRay_extend (ElemPlane.btw_symm h₂)
      (onRay_of_btw_mid (ElemPlane.btw_symm h₁)) (ne₂₃_of_btw h₁))

end Glue

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else; the semantic guard is `Elements/Model.lean`. -/

/-- info: 'Elements.sameSide_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameSide_trans

/-- info: 'Elements.btw_of_onRay_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_of_onRay_extend

/-- info: 'Elements.onRay_cong_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onRay_cong_unique

/-- info: 'Elements.onRay_of_btw_of_btw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onRay_of_btw_of_btw

end Elements
