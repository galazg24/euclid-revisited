module

public import Elements.I45.ProjectingSupport

@[expose] public section


/-!
# I.45 repair — the finite general-position engine  (WS-V7-A)

The packaged specifications repeatedly delegate to "the existing finite-avoidance engine
behind R2A `genericRayExists`" (`i45-research/controlling/I45_S8B_SourceSoundnessSpec.lean`,
L13; `…/supporting/s8a/…`, L5).  That engine is in the unpackaged R2A research module, so it
is re-derived here from the frozen primitives.

Contents:

* `exists_point_off_line`, `exists_line_off_point` — dimension facts from `ElemDim`;
* `exists_btw_not_mem` — an open segment carries a point outside any given finite list
  (the finite-avoidance core; from `EuclidOrderI8.midpoint_exists`);
* `on_of_onRayFwd` — a forward-ray defining point lies on the line of origin and target;
* `exists_genericRay_off_line` / `exists_genericRay` — from any point, a generic forward ray
  exists, and it may additionally be required to leave a named line through that point.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. Dimension facts -/

/-- Some point lies off any given line.  (Otherwise the three noncollinear points of
`ElemDim` would all lie on it.) -/
theorem exists_point_off_line [ElemDim P] (l : Line P) : ∃ X : P, ¬ On X l := by
  obtain ⟨A, B, C, _, _, _, hnc⟩ := ElemDim.three_noncollinear (P := P)
  by_cases hA : On A l
  · by_cases hB : On B l
    · exact ⟨C, fun hC => hnc ⟨l, hA, hB, hC⟩⟩
    · exact ⟨B, hB⟩
  · exact ⟨A, hA⟩

/-- Some line misses any given point. -/
theorem exists_line_off_point [ElemDim P] (Z : P) : ∃ g : Line P, ¬ On Z g := by
  obtain ⟨A, B, C, hAB, hBC, hAC, hnc⟩ := ElemDim.three_noncollinear (P := P)
  obtain ⟨gAB, hAgAB, hBgAB⟩ := ElemPlane.post_1 hAB
  obtain ⟨gBC, hBgBC, hCgBC⟩ := ElemPlane.post_1 hBC
  obtain ⟨gCA, hCgCA, hAgCA⟩ := ElemPlane.post_1 (Ne.symm hAC)
  by_cases h₁ : On Z gAB
  · by_cases h₂ : On Z gBC
    · -- `Z` on both `AB` and `BC`
      by_cases hZB : Z = B
      · -- then `B` would have to lie on `CA` as well, forcing collinearity
        refine ⟨gCA, ?_⟩
        intro hZgCA
        subst hZB
        exact hnc ⟨gCA, hAgCA, hZgCA, hCgCA⟩
      · exact absurd (ElemPlane.line_unique hZB h₁ hBgAB h₂ hBgBC ▸ hAgAB)
          (fun hA => hnc ⟨gBC, hA, hBgBC, hCgBC⟩)
    · exact ⟨gBC, h₂⟩
  · exact ⟨gAB, h₁⟩

/-! ## 2. Finite avoidance on an open segment -/

/-- **The finite-avoidance core.**  Any open segment carries a point outside any given
finite list of points. -/
theorem exists_btw_not_mem [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    ∀ (L : List P) {A B : P}, A ≠ B → ∃ X : P, Btw A X B ∧ X ∉ L := by
  intro L
  induction L with
  | nil =>
      intro A B hAB
      obtain ⟨X, hX⟩ := btw_dense_s1 (P := P) hAB
      exact ⟨X, hX, by simp⟩
  | cons a t ih =>
      intro A B hAB
      obtain ⟨X, hX, hXt⟩ := ih hAB
      by_cases hXa : X = a
      · subst hXa
        have hAX : A ≠ X := ne₁₂_of_btw hX
        obtain ⟨Y, hY, hYt⟩ := ih hAX
        refine ⟨Y, btw_outer hY hX, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨ne₂₃_of_btw hY, hYt⟩
      · refine ⟨X, hX, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨hXa, hXt⟩

/-! ## 3. Forward rays and lines -/

/-- The defining point of a forward ray lies on the line joining origin and target. -/
theorem on_of_onRayFwd {Z X V : P} {m : Line P}
    (h : OnRayFwd Z X V) (hZ : On Z m) (hV : On V m) : On X m := by
  obtain ⟨hVZ, hray⟩ := h
  rcases hray with hVZ' | hVX | hb | hb
  · exact absurd hVZ' hVZ
  · exact hVX ▸ hV
  · exact on₃_of_btw hb hZ hV
  · exact onMid_of_btw hb hZ hV

/-! ## 4. Generic forward rays -/

open Classical in
/-- The point of `g` whose forward ray from `Z` carries `V`, when there is one; otherwise the
supplied default.  There is at most one such point whenever `Z ∉ g`. -/
noncomputable def rayFootOn (g : Line P) (Z V dflt : P) : P :=
  if h : ∃ X : P, On X g ∧ OnRayFwd Z X V then h.choose else dflt

theorem rayFootOn_spec {g : Line P} {Z V dflt : P}
    (h : ∃ X : P, On X g ∧ OnRayFwd Z X V) :
    On (rayFootOn g Z V dflt) g ∧ OnRayFwd Z (rayFootOn g Z V dflt) V := by
  classical
  rw [rayFootOn, dite_eq_left h]
  exact h.choose_spec

open Classical in
/-- The common point of two lines, when there is one; otherwise the supplied default. -/
noncomputable def meetPoint (g l : Line P) (dflt : P) : P :=
  if h : ∃ X : P, On X g ∧ On X l then h.choose else dflt

theorem meetPoint_spec {g l : Line P} {dflt : P} (h : ∃ X : P, On X g ∧ On X l) :
    On (meetPoint g l dflt) g ∧ On (meetPoint g l dflt) l := by
  classical
  rw [meetPoint, dite_eq_left h]
  exact h.choose_spec

/-- **R2A finite-avoidance, re-derived.**  From any point `Z` of a line `l` there is a
forward ray which is generic for the finite vertex list `F` and whose defining point is off
`l`.  No simplicity, boundary or interior hypothesis is used: only finiteness of `F`. -/
theorem exists_genericRay_off_line [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (F : Fig P) {Z : P} {l : Line P} (hZl : On Z l) :
    ∃ W : P, Z ≠ W ∧ RayGeneric F Z W ∧ ¬ On W l := by
  classical
  obtain ⟨g, hZg⟩ := exists_line_off_point (P := P) Z
  obtain ⟨A, B, hAB, hAg, hBg⟩ := ElemPlane.line_two_points (P := P) g
  obtain ⟨W, hAWB, hWL⟩ :=
    exists_btw_not_mem (P := P) (F.map (fun V => rayFootOn g Z V A) ++ [meetPoint g l A]) hAB
  have hWg : On W g := onMid_of_btw hAWB hAg hBg
  have hZW : Z ≠ W := fun h => hZg (h ▸ hWg)
  have hWmapφ : W ∉ F.map (fun V => rayFootOn g Z V A) :=
    fun h => hWL (List.mem_append.mpr (Or.inl h))
  have hWψ : W ≠ meetPoint g l A := by
    intro h
    exact hWL (List.mem_append.mpr (Or.inr (by simp [h])))
  refine ⟨W, hZW, ?_, ?_⟩
  · intro V hVF hfwd
    have hex : ∃ X : P, On X g ∧ OnRayFwd Z X V := ⟨W, hWg, hfwd⟩
    obtain ⟨hXg, hXfwd⟩ := rayFootOn_spec (dflt := A) hex
    have hVZ : V ≠ Z := hfwd.1
    obtain ⟨m, hZm, hVm⟩ := ElemPlane.post_1 (Ne.symm hVZ)
    have hWm : On W m := on_of_onRayFwd hfwd hZm hVm
    have hXm : On (rayFootOn g Z V A) m := on_of_onRayFwd hXfwd hZm hVm
    have hWX : W = rayFootOn g Z V A := by
      by_contra hne
      exact hZg (ElemPlane.line_unique hne hWg hXg hWm hXm ▸ hZm)
    exact hWmapφ (List.mem_map.mpr ⟨V, hVF, hWX.symm⟩)
  · intro hWl
    have hex : ∃ X : P, On X g ∧ On X l := ⟨W, hWg, hWl⟩
    obtain ⟨hXg, hXl⟩ := meetPoint_spec (dflt := A) hex
    have hWX : W = meetPoint g l A := by
      by_contra hne
      exact hZg (ElemPlane.line_unique hne hWg hXg hWl hXl ▸ hZl)
    exact hWψ hWX

/-- **Generic forward rays exist** at every point, for every finite vertex list. -/
theorem exists_genericRay [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (F : Fig P) (Z : P) : ∃ W : P, Z ≠ W ∧ RayGeneric F Z W := by
  obtain ⟨g, hZg⟩ := exists_line_off_point (P := P) Z
  obtain ⟨A, B, hAB, hAg, hBg⟩ := ElemPlane.line_two_points (P := P) g
  have hZA : Z ≠ A := fun h => hZg (h ▸ hAg)
  obtain ⟨l, hZl, _⟩ := ElemPlane.post_1 hZA
  obtain ⟨W, hZW, hgen, _⟩ := exists_genericRay_off_line (P := P) F hZl
  exact ⟨W, hZW, hgen⟩


/-! ## 5. Order and half-plane tools used by the S8A parity layer -/

/-- Two points of one forward ray from `Z` determine the same ray. -/
theorem onRay_trans [ElemDim P] {Z T W X : P} (hZT : Z ≠ T)
    (hW : OnRay Z T W) (hX : OnRay Z T X) (hWZ : W ≠ Z) : OnRay Z W X := by
  by_cases hXZ : X = Z
  · exact Or.inl hXZ
  by_cases hXW : X = W
  · exact Or.inr (Or.inl hXW)
  rcases btw_or_btw_of_onRay hZT hW hX hWZ hXZ (fun h => hXW h.symm) with hb | hb
  · exact onRay_of_btw hb
  · exact onRay_of_btw_mid hb

/-- A point strictly between the origin and a point of a forward ray lies on that ray. -/
theorem onRay_of_btw_of_onRay [ElemDim P] {Z W T V : P}
    (hT : OnRay Z W T) (hTZ : T ≠ Z) (hWZ : W ≠ Z) (hV : Btw Z V T) : OnRay Z W V :=
  onRay_trans (Ne.symm hTZ) (onRay_swap hT hTZ) (onRay_of_btw_mid hV) hWZ

/-- Half-planes are convex: a point between two points on `Z`'s side of `l` is on `Z`'s side. -/
theorem sameSide_of_btw_of_sameSide [ElemDim P] {l : Line P} {Z U V X : P}
    (h₁ : SameSide l Z U) (h₂ : SameSide l Z V) (hb : Btw U X V) : SameSide l Z X := by
  have hUV : SameSide l U V := sameSide_trans (sameSide_symm h₁) h₂
  have hXl : ¬ On X l := fun h => hUV.2.2 ⟨X, h, hb⟩
  have hUX : SameSide l U X := by
    rcases sameSide_or_sep hUV.1 hXl with hs | hsep
    · exact hs
    · exfalso
      obtain ⟨Y, hYl, hUYX⟩ := hsep.2.2
      exact hUV.2.2 ⟨Y, hYl, btw_outer hUYX hb⟩
  exact sameSide_trans h₁ hUX

/-- If every vertex of `F` is strictly on `Z`'s side of `l`, so is every boundary point. -/
theorem sameSide_of_onBoundary [ElemDim P] {F : Fig P} {l : Line P} {Z X : P}
    (hall : ∀ V ∈ F, SameSide l Z V) (hX : OnBoundary F X) : SameSide l Z X := by
  obtain ⟨e, he, hseg⟩ := hX
  obtain ⟨h₁, h₂⟩ := figEdges_mem he
  rcases hseg with rfl | rfl | hb
  · exact hall _ h₁
  · exact hall _ h₂
  · exact sameSide_of_btw_of_sameSide (hall _ h₁) (hall _ h₂) hb

/-- An accepted simple figure has a vertex. -/
theorem exists_mem_of_simple {F : Fig P} (hF : SimpleRectilinearFig F) : ∃ V, V ∈ F := by
  cases F with
  | nil => exact absurd hF.1 (by simp)
  | cons a t => exact ⟨a, List.mem_cons_self ..⟩

end I45Research
end Elements
