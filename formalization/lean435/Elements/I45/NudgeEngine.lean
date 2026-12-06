module

public import Elements.I45.ForderEngine

@[expose] public section


/-!
# I.45 repair — the finite exterior nudge  (WS-V7-B2, spine row 41)

`Elements/I45/NormalizedSplit.lean` §8 states spine row 41 as the named `Prop`

```
def BoundaryExteriorNudgeS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F G : Fig P} {Z : P},
    SimpleRectilinearFig F → SimpleRectilinearFig G →
    OnBoundary F Z → ¬ OnBoundary G Z →
    ∃ Q : P, Outside F Q ∧ ∀ R : P, OnSegment Z Q R → ¬ OnBoundary G R
```

— *"from a boundary point of the parent which is off the child boundary one can step to an
exterior point of the parent along a segment that never touches the child boundary"*.

This module **proves** it (`boundaryExteriorNudgeS8B`, §3) from the WS-V7-B Forder engine
(`Elements/I45/ForderEngine.lean`).  The argument avoids the "exterior angle" route of the
research checkpoint entirely; it is the gate configuration of Forder X.10 run twice, once for
each figure:

* **Case A — `Z` is interior to a parent side.**  Take a transversal `b` through `Z` carrying
  no vertex of `F`, and on each of its two rays from `Z` take the *nearer* of two floors: the
  §4 floor for `F` (the closed step meets `∂F` at most at `Z`) and the §6 floor for `G` (the
  closed step misses `∂G` outright — this needs only `¬ OnBoundary G Z`).  The parity flip
  `crossings_parity_flip` makes one of the two gates `Outside F`, and both gates are joined to
  `Z` inside the closed gate segment, hence off `∂G`.

* **Case B — `Z` is a parent vertex.**  Slide first: along an edge `(Z,V)` of `F` take an
  interior point `C` with `[Z,C] ∩ ∂G = ∅` (again §6's unconditional floor), so that `C` is an
  interior point of a side of `F` and Case A's transversal argument applies **at `C`**.  The
  gates `D₀`, `D₁` are then shortened once more by `exists_emptyTriangle_point` so that the
  closed triangle `Z C Dᵢ` contains no vertex of `G`; §1's `emptyTriangle_third_side_boundaryFree`
  applied to `G` and that triangle turns the two known-free sides `[Z,C]` and `[C,Dᵢ]` into the
  third side `[Dᵢ,Z]`, which is exactly the required nudge segment.

`tools/v7/WSV7C_OBSTRUCTION.md` records the outcome.  No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. Order bookkeeping for a gate pair

The purely one-dimensional part shared by the two cases: two floors on opposite rays from a
common point assemble into a gate pair, and the closed gate segment is covered by the two
closed steps.
-/

section Order

variable [ElemDim P]

omit [ElemDim P] in
/-- Two points of a line on opposite sides of a given point of it. -/
theorem exists_opposite_on_line {b : Line P} {C : P} (hCb : On C b) :
    ∃ W₀ W₁ : P, On W₀ b ∧ On W₁ b ∧ Btw W₁ C W₀ := by
  classical
  obtain ⟨A, B, hAB, hAb, hBb⟩ := ElemPlane.line_two_points (P := P) b
  obtain ⟨W₁, hW₁b, hCW₁⟩ : ∃ W₁ : P, On W₁ b ∧ C ≠ W₁ := by
    by_cases h : C = A
    · exact ⟨B, hBb, by rw [h]; exact hAB⟩
    · exact ⟨A, hAb, h⟩
  obtain ⟨W₀, hW₁CW₀⟩ := ElemPlane.btw_extend (Ne.symm hCW₁)
  exact ⟨W₀, W₁, on₃_of_btw hW₁CW₀ hW₁b hCb, hW₁b, hW₁CW₀⟩

/-- **The gate-pair order facts.**  Two floors `D₀`, `D₁` reached from `C` towards opposite
points `W₀`, `W₁` straddle `C`, admit the comparison point `W₁` beyond `D₁`, and the closed
segment `D₀D₁` is the union of the two closed steps `CD₀` and `CD₁`. -/
theorem gatePair_of_sides {C D₀ D₁ W₀ W₁ : P}
    (hCD₀W₀ : Btw C D₀ W₀) (hCD₁W₁ : Btw C D₁ W₁) (hW₁CW₀ : Btw W₁ C W₀) :
    Btw D₀ C D₁ ∧ Btw D₀ D₁ W₁ ∧
      ∀ Y : P, OnSegment D₀ D₁ Y → (OnSegment C D₀ Y ∨ OnSegment C D₁ Y) := by
  classical
  have hD₁CW₀ : Btw D₁ C W₀ := btw_inner (ElemPlane.btw_symm hCD₁W₁) hW₁CW₀
  have hD₀CD₁ : Btw D₀ C D₁ :=
    btw_inner (ElemPlane.btw_symm hCD₀W₀) (ElemPlane.btw_symm hD₁CW₀)
  refine ⟨hD₀CD₁, (btw_chain hD₀CD₁ hCD₁W₁).2, ?_⟩
  intro Y hY
  rcases hY with rfl | rfl | hb
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · by_cases hYC : Y = C
    · exact Or.inl (Or.inl hYC)
    · rcases btw_order hb hD₀CD₁ hYC with h | h
      · exact Or.inl (Or.inr (Or.inr (ElemPlane.btw_symm h)))
      · exact Or.inr (Or.inr (Or.inr (btw_inner h hb)))

/-- The closed step towards the left gate sits inside the closed gate segment. -/
theorem onSegment_gate_left {D₀ C D₁ Y : P} (h : Btw D₀ C D₁) (hY : OnSegment C D₀ Y) :
    OnSegment D₀ D₁ Y :=
  onSegment_of_btw_sub h (onSegment_symm hY)

/-- The closed step towards the right gate sits inside the closed gate segment. -/
theorem onSegment_gate_right {D₀ C D₁ Y : P} (h : Btw D₀ C D₁) (hY : OnSegment C D₁ Y) :
    OnSegment D₀ D₁ Y :=
  onSegment_symm (onSegment_of_btw_sub (ElemPlane.btw_symm h) (onSegment_symm hY))

/-- **One of the two gates is outside.**  The parity form of `crossings_parity_flip`
(`ForderEngine.lean` §3), packaged exactly as the last five lines of
`exists_oppositeParity_gates_at_side`. -/
theorem outside_of_gatePair {F : Fig P} {b : Line P} {D₀ D₁ C W : P} {e₀ : P × P}
    (hF : SimpleRectilinearFig F) (hvert : ∀ V ∈ F, ¬ On V b)
    (hD₀b : On D₀ b) (hD₁b : On D₁ b)
    (he₀ : e₀ ∈ figEdges F) (hCe₀ : Btw e₀.1 C e₀.2)
    (hDC : Btw D₀ C D₁) (hDW : Btw D₀ D₁ W)
    (hsole : ∀ Y : P, OnSegment D₀ D₁ Y → OnBoundary F Y → Y = C) :
    Outside F D₀ ∨ Outside F D₁ := by
  have hoff₀ : ¬ OnBoundary F D₀ := fun h => ne₁₂_of_btw hDC (hsole D₀ (Or.inl rfl) h)
  have hoff₁ : ¬ OnBoundary F D₁ := fun h =>
    ne₂₃_of_btw hDC (hsole D₁ (Or.inr (Or.inl rfl)) h).symm
  obtain ⟨h₀, h₁, hg₀, hg₁, hp⟩ :=
    crossings_parity_flip hF hvert hD₀b hD₁b he₀ hCe₀ hDC hDW hsole
  rcases Nat.mod_two_eq_zero_or_one (crossings F D₀ W) with h | h
  · exact Or.inl ⟨hoff₀, W, h₀, hg₀, h⟩
  · exact Or.inr ⟨hoff₁, W, h₁, hg₁, by omega⟩

end Order

/-! ## 2. Two-figure gates

The two selection steps of the mission plan.  §2a is Case A's gate pair — the §4
`exists_gatePair` of the Forder engine with a second floor for the child figure taken on each
ray.  §2b is Case B's single gate, which shortens once more so that the closed triangle
`Z C D` carries no vertex of the child figure.
-/

section Gates

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**The two-figure gate pair** (§2a).  On a transversal of `F` through no vertex of `F` and
through a point `C` off `∂K`, the two rays from `C` carry gates `D₀`, `D₁` so close that `C`
is the only possible `∂F`-point of the closed segment `D₀D₁` and that this closed segment
misses `∂K` altogether.

This is `exists_gatePair` (`ForderEngine.lean` §4) with the second, unconditional floor
`exists_boundaryFree_step_off` intersected in on each ray via `exists_nearer`.
-/
theorem exists_gatePair₂ {F K : Fig P} {b : Line P} {C : P}
    (hvert : ∀ V ∈ F, ¬ On V b) (hCb : On C b) (hCK : ¬ OnBoundary K C) :
    ∃ D₀ D₁ W : P, On D₀ b ∧ On D₁ b ∧ Btw D₀ C D₁ ∧ Btw D₀ D₁ W ∧
      (∀ Y : P, OnSegment D₀ D₁ Y → OnBoundary F Y → Y = C) ∧
      (∀ Y : P, OnSegment D₀ D₁ Y → ¬ OnBoundary K Y) := by
  classical
  obtain ⟨W₀, W₁, hW₀b, hW₁b, hW₁CW₀⟩ := exists_opposite_on_line hCb
  have hCW₀ : C ≠ W₀ := ne₂₃_of_btw hW₁CW₀
  have hCW₁ : C ≠ W₁ := Ne.symm (ne₁₂_of_btw hW₁CW₀)
  -- the two floors on the `W₀` ray
  obtain ⟨E₀, hE₀, hfF₀⟩ := exists_boundaryFree_step hvert hCb hW₀b hCW₀
  obtain ⟨E₀', hE₀', hfK₀⟩ := exists_boundaryFree_step_off (K := K) hCK hCb hW₀b hCW₀
  obtain ⟨D₀, hCD₀W₀, hs₀, hs₀'⟩ := exists_nearer hE₀ hE₀'
  -- the two floors on the `W₁` ray
  obtain ⟨E₁, hE₁, hfF₁⟩ := exists_boundaryFree_step hvert hCb hW₁b hCW₁
  obtain ⟨E₁', hE₁', hfK₁⟩ := exists_boundaryFree_step_off (K := K) hCK hCb hW₁b hCW₁
  obtain ⟨D₁, hCD₁W₁, hs₁, hs₁'⟩ := exists_nearer hE₁ hE₁'
  have hD₀b : On D₀ b := onMid_of_btw hCD₀W₀ hCb hW₀b
  have hD₁b : On D₁ b := onMid_of_btw hCD₁W₁ hCb hW₁b
  obtain ⟨hD₀CD₁, hD₀D₁W₁, hcover⟩ := gatePair_of_sides hCD₀W₀ hCD₁W₁ hW₁CW₀
  refine ⟨D₀, D₁, W₁, hD₀b, hD₁b, hD₀CD₁, hD₀D₁W₁, ?_, ?_⟩
  · intro Y hY hYb
    rcases hcover Y hY with h | h
    · exact hfF₀ Y (hs₀ Y h) hYb
    · exact hfF₁ Y (hs₁ Y h) hYb
  · intro Y hY
    rcases hcover Y hY with h | h
    · exact hfK₀ Y (hs₀' Y h)
    · exact hfK₁ Y (hs₁' Y h)

/--
**The empty-triangle gate** (§2b).  From an interior point `C` of a side of `F`, along a
transversal `b` of `F` through no vertex of `F`, and relative to an apex `Z` off `b`, there is
a gate `D` on the ray `C→W` with all four properties the nudge needs:

* the closed step `CD` meets `∂F` at most at `C`;
* the closed step `CD` misses `∂G` entirely;
* the triangle `Z C D` is nondegenerate;
* the closed triangle `Z C D` contains no vertex of `G`.

The three selections are taken in the order floor-for-`F`, floor-for-`G`, empty-triangle, the
last one last so that its conclusions need no monotonicity: the first two survive shrinking by
`onSegment_of_btw_sub`.
-/
theorem exists_nudgeGate {F G : Fig P} {b : Line P} {Z C W : P}
    (hvert : ∀ V ∈ F, ¬ On V b) (hCb : On C b) (hWb : On W b) (hCW : C ≠ W)
    (hCG : ¬ OnBoundary G C) (hZb : ¬ On Z b) (hZG : Z ∉ G)
    (hZC : ∀ Y : P, OnSegment Z C Y → ¬ OnBoundary G Y) :
    ∃ D : P, Btw C D W ∧
      (∀ Y : P, OnSegment C D Y → OnBoundary F Y → Y = C) ∧
      (∀ Y : P, OnSegment C D Y → ¬ OnBoundary G Y) ∧
      ¬ Collinear Z C D ∧
      (∀ Y ∈ G, ¬ InTri Z C D Y) := by
  classical
  obtain ⟨E, hE, hfF⟩ := exists_boundaryFree_step hvert hCb hWb hCW
  obtain ⟨E', hE', hfG⟩ := exists_boundaryFree_step_off (K := G) hCG hCb hWb hCW
  obtain ⟨D', hCD'W, hsF, hsG⟩ := exists_nearer hE hE'
  have hD'b : On D' b := onMid_of_btw hCD'W hCb hWb
  have hCD' : C ≠ D' := ne₁₂_of_btw hCD'W
  obtain ⟨D, hCDD', -, hempty'⟩ :=
    exists_emptyTriangle_point G (n := b) (A := Z) hCb hD'b hCD' hZb
  have hDb : On D b := onMid_of_btw hCDD' hCb hD'b
  have hCD : C ≠ D := ne₁₂_of_btw hCDD'
  have hnc : ¬ Collinear Z C D := by
    rintro ⟨l, hZl, hCl, hDl⟩
    exact hZb ((ElemPlane.line_unique hCD hCl hDl hCb hDb) ▸ hZl)
  refine ⟨D, btw_outer hCDD' hCD'W, ?_, ?_, hnc, ?_⟩
  · exact fun Y hY => hfF Y (hsF Y (onSegment_of_btw_sub hCDD' hY))
  · exact fun Y hY => hfG Y (hsG Y (onSegment_of_btw_sub hCDD' hY))
  · intro Y hY hin
    have hYZ : Y ≠ Z := fun h => hZG (h ▸ hY)
    by_cases hcol : Collinear Z C Y
    · exact hZC Y (onSegment_of_inTri_collinear hnc hin hcol) (onBoundary_of_mem hY)
    · exact hempty' Y hY hYZ hcol hin

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] in
/-- **The nudge segment of an empty-triangle gate.**  §1's `emptyTriangle_third_side_boundaryFree`
applied to `G` and the triangle `Z C D`: the third side `[Z,D]` inherits the boundary-freeness
of `[Z,C]` and `[C,D]`. -/
theorem nudge_segment_free {G : Fig P} {Z C D : P}
    (hnc : ¬ Collinear Z C D) (hempty : ∀ Y ∈ G, ¬ InTri Z C D Y)
    (hZC : ∀ Y : P, OnSegment Z C Y → ¬ OnBoundary G Y)
    (hCD : ∀ Y : P, OnSegment C D Y → ¬ OnBoundary G Y) :
    ∀ R : P, OnSegment Z D R → ¬ OnBoundary G R := by
  intro R hR
  exact emptyTriangle_third_side_boundaryFree hnc hempty hZC hCD R (onSegment_symm hR)

end Gates

/-! ## 3. Spine row 41 — `BoundaryExteriorNudgeS8B`

The two cases of the mission plan, assembled.
-/

section Nudge

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- **Case A.**  `Z` interior to a side of `F`.  Pure gate bookkeeping: the two-figure gate
pair of §2a, one of whose gates is `Outside F` by the parity flip, while both are joined to
`Z` inside the closed gate segment and hence off `∂G`. -/
theorem boundaryExteriorNudge_interior {F G : Fig P} {Z : P} (hF : SimpleRectilinearFig F)
    {e₀ : P × P} (he₀ : e₀ ∈ figEdges F) (hZe₀ : Btw e₀.1 Z e₀.2)
    (hZG : ¬ OnBoundary G Z) :
    ∃ Q : P, Outside F Q ∧ ∀ R : P, OnSegment Z Q R → ¬ OnBoundary G R := by
  classical
  obtain ⟨b, W', hZb, hW'b, hZW', hvert⟩ :=
    exists_vertexFree_line F (not_mem_of_btw_edge hF he₀ hZe₀)
  obtain ⟨D₀, D₁, W, hD₀b, hD₁b, hD₀ZD₁, hD₀D₁W, hsole, hGfree⟩ :=
    exists_gatePair₂ (K := G) hvert hZb hZG
  rcases outside_of_gatePair hF hvert hD₀b hD₁b he₀ hZe₀ hD₀ZD₁ hD₀D₁W hsole with h | h
  · exact ⟨D₀, h, fun R hR => hGfree R (onSegment_gate_left hD₀ZD₁ hR)⟩
  · exact ⟨D₁, h, fun R hR => hGfree R (onSegment_gate_right hD₀ZD₁ hR)⟩

/-- **Case B.**  `Z` a vertex of `F`.  Slide along an outgoing edge to an interior point `C`
of that side with `[Z,C]` off `∂G`, run the §2b gate construction at `C` on both rays of a
vertex-free transversal, and read the nudge segments off the empty-triangle lemma. -/
theorem boundaryExteriorNudge_vertex {F G : Fig P} {Z : P} (hF : SimpleRectilinearFig F)
    (hZF : Z ∈ F) (hZG : ¬ OnBoundary G Z) :
    ∃ Q : P, Outside F Q ∧ ∀ R : P, OnSegment Z Q R → ¬ OnBoundary G R := by
  classical
  have hZGmem : Z ∉ G := fun h => hZG (onBoundary_of_mem h)
  -- an outgoing edge of `F` at `Z`, and its far endpoint
  obtain ⟨e₀, he₀, he₀1⟩ := exists_edge_fst hZF
  have hlen : 2 ≤ F.length := Nat.le_trans (by omega) hF.1
  have hne : e₀.1 ≠ e₀.2 := figEdges_ne_i45 hlen hF.2.1 he₀
  have hZV : Z ≠ e₀.2 := he₀1 ▸ hne
  obtain ⟨m, hZm, hVm⟩ := ElemPlane.post_1 hZV
  -- slide to an interior point `C` of that side with `[Z,C]` off `∂G`
  obtain ⟨C, hZCV, hZCfree⟩ := exists_boundaryFree_step_off (K := G) hZG hZm hVm hZV
  have hCe₀ : Btw e₀.1 C e₀.2 := he₀1 ▸ hZCV
  have hCG : ¬ OnBoundary G C := hZCfree C (Or.inr (Or.inl rfl))
  -- a transversal of `F` at `C` through no vertex of `F`; in particular `Z` is off it
  obtain ⟨b, W', hCb, hW'b, hCW', hvert⟩ :=
    exists_vertexFree_line F (not_mem_of_btw_edge hF he₀ hCe₀)
  have hZb : ¬ On Z b := hvert Z hZF
  -- the two empty-triangle gates
  obtain ⟨W₀, W₁, hW₀b, hW₁b, hW₁CW₀⟩ := exists_opposite_on_line hCb
  have hCW₀ : C ≠ W₀ := ne₂₃_of_btw hW₁CW₀
  have hCW₁ : C ≠ W₁ := Ne.symm (ne₁₂_of_btw hW₁CW₀)
  obtain ⟨D₀, hCD₀W₀, hfF₀, hfG₀, hnc₀, hem₀⟩ :=
    exists_nudgeGate hvert hCb hW₀b hCW₀ hCG hZb hZGmem hZCfree
  obtain ⟨D₁, hCD₁W₁, hfF₁, hfG₁, hnc₁, hem₁⟩ :=
    exists_nudgeGate hvert hCb hW₁b hCW₁ hCG hZb hZGmem hZCfree
  have hD₀b : On D₀ b := onMid_of_btw hCD₀W₀ hCb hW₀b
  have hD₁b : On D₁ b := onMid_of_btw hCD₁W₁ hCb hW₁b
  obtain ⟨hD₀CD₁, hD₀D₁W₁, hcover⟩ := gatePair_of_sides hCD₀W₀ hCD₁W₁ hW₁CW₀
  have hsole : ∀ Y : P, OnSegment D₀ D₁ Y → OnBoundary F Y → Y = C := by
    intro Y hY hYb
    rcases hcover Y hY with h | h
    · exact hfF₀ Y h hYb
    · exact hfF₁ Y h hYb
  -- both gates are joined to `Z` by a `∂G`-free segment
  have hfree₀ : ∀ R : P, OnSegment Z D₀ R → ¬ OnBoundary G R :=
    nudge_segment_free hnc₀ hem₀ hZCfree hfG₀
  have hfree₁ : ∀ R : P, OnSegment Z D₁ R → ¬ OnBoundary G R :=
    nudge_segment_free hnc₁ hem₁ hZCfree hfG₁
  rcases outside_of_gatePair hF hvert hD₀b hD₁b he₀ hCe₀ hD₀CD₁ hD₀D₁W₁ hsole with h | h
  · exact ⟨D₀, h, hfree₀⟩
  · exact ⟨D₁, h, hfree₁⟩

/--
**Spine row 41, `BoundaryExteriorNudgeS8B`, proved.**

From a boundary point `Z` of the accepted simple figure `F` which is off the boundary of the
accepted simple figure `G` there is a point `Q` outside `F` such that the whole closed segment
`ZQ` misses `∂G`.
-/
theorem boundaryExteriorNudgeS8B : BoundaryExteriorNudgeS8B P := by
  intro F G Z hF _hG hZF hZG
  obtain ⟨e₀, he₀, hZe₀⟩ := hZF
  rcases hZe₀ with rfl | rfl | hbtw
  · exact boundaryExteriorNudge_vertex hF (figEdges_mem he₀).1 hZG
  · exact boundaryExteriorNudge_vertex hF (figEdges_mem he₀).2 hZG
  · exact boundaryExteriorNudge_interior hF he₀ hbtw hZG

end Nudge

/-! ## 4. The unconditional row-42 corollary

With row 41 discharged, `normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge`
(`NormalizedSplit.lean` §10) reduces to the single remaining open statement of the S8B
normalized-split layer, spine row 30's `TwoGateAccessibilityExistsS8B`.
-/

section Unconditional

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-- **Spine row 42 from the row-30 statement alone.** -/
theorem normalizedInternalSplitSourceSoundS8B_of_gate
    (hgate : TwoGateAccessibilityExistsS8B P) : NormalizedInternalSplitSourceSoundS8B P :=
  normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge hgate boundaryExteriorNudgeS8B

end Unconditional

/-! ## Audit -/

/-- info: 'Elements.I45Research.exists_opposite_on_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_opposite_on_line

/-- info: 'Elements.I45Research.gatePair_of_sides' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gatePair_of_sides

/-- info: 'Elements.I45Research.onSegment_gate_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSegment_gate_left

/-- info: 'Elements.I45Research.onSegment_gate_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSegment_gate_right

/-- info: 'Elements.I45Research.outside_of_gatePair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outside_of_gatePair

/-- info: 'Elements.I45Research.exists_gatePair₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_gatePair₂

/-- info: 'Elements.I45Research.exists_nudgeGate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_nudgeGate

/-- info: 'Elements.I45Research.nudge_segment_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nudge_segment_free

/-- info: 'Elements.I45Research.boundaryExteriorNudge_interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundaryExteriorNudge_interior

/-- info: 'Elements.I45Research.boundaryExteriorNudge_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundaryExteriorNudge_vertex

/-- info: 'Elements.I45Research.boundaryExteriorNudgeS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundaryExteriorNudgeS8B

/-- info: 'Elements.I45Research.normalizedInternalSplitSourceSoundS8B_of_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms normalizedInternalSplitSourceSoundS8B_of_gate

end I45Research
end Elements
