module

public import Elements.I45.ForderAccess

@[expose] public section


/-!
# I.45 repair — spine row 29 (finite Forder X.7) from row 28  (WS-V7-B2-X7)

`Elements/I45/ForderAccess.lean` proves spine row 27 (`AccessibleSideToEndpointsS8B`,
Forder X.8) and supplies the cyclic-edge-walk propagation `reach_all_of_mem`.  This module
adds the one construction still missing for spine row 29 (`BoundaryPointReachableS8B`,
finite Forder X.7) — the **first boundary point along a segment** — and performs the
assembly, taking spine row 28 (`AccessibleEndpointToSideS8B`, Forder X.9) as a hypothesis.

| § | content |
|---|---|
| 1 | `exists_rayMin` — the *nearest* candidate on a ray (dual to `exists_rayFloor_s2`) |
| 2 | `exists_firstBoundaryHit` — the first boundary point of a segment `[B,V]` |
| 3 | **row 29 from row 28**: `boundaryPointReachableS8B_of_endpointToSide` |

The shape of §1 is exactly dual to `exists_rayFloor_s2`
(`Elements/I45/ProjectingSupport.lean`), which produces a point *before* every candidate of
a finite list; here we select the candidate itself that no other candidate precedes.  Unlike
the floor, the minimum needs no density and hence none of the S1 circle instances — only
ray trichotomy (`btw_or_btw_of_onRay`, `Elements/Order.lean`).

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. The nearest candidate on a ray

Dual to `exists_rayFloor_s2`: instead of producing a *new* point before all candidates, this
selects one of the candidates that no other candidate precedes.  A nonempty list is required
(an empty list has no minimum), so the statement is phrased on `a :: L`.
-/

/-- **The nearest point of a nonempty list of ray points.**  Among finitely many points of
the ray `B→V`, all distinct from the origin `B`, one is nearest: no other lies strictly
between `B` and it. -/
theorem exists_rayMin [ElemDim P] {B V : P} (hBV : B ≠ V) : ∀ (a : P) (L : List P),
    (∀ E ∈ a :: L, E ≠ B ∧ OnRay B V E) →
    ∃ D : P, D ∈ a :: L ∧ ∀ E ∈ a :: L, ¬ Btw B E D
  | a, [], _ =>
      ⟨a, List.mem_cons_self .., by
        intro E hE
        have hEa : E = a := by simpa using hE
        subst hEa
        exact fun h => ne₂₃_of_btw h rfl⟩
  | a, b :: t, hgood => by
      obtain ⟨m, hmem, hmin⟩ :=
        exists_rayMin hBV b t (fun E hE => hgood E (List.mem_cons_of_mem _ hE))
      have hagood : a ≠ B ∧ OnRay B V a := hgood a (List.mem_cons_self ..)
      have hmgood : m ≠ B ∧ OnRay B V m := hgood m (List.mem_cons_of_mem _ hmem)
      by_cases ham : a = m
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        intro E hE
        rcases List.mem_cons.mp hE with hEa | hE'
        · subst hEa; exact fun h => ne₂₃_of_btw h rfl
        · rw [ham]; exact hmin E hE'
      · rcases btw_or_btw_of_onRay hBV hagood.2 hmgood.2 hagood.1 hmgood.1 ham with h | h
        · -- `a` is nearer than the minimum of the tail
          refine ⟨a, List.mem_cons_self .., ?_⟩
          intro E hE
          rcases List.mem_cons.mp hE with hEa | hE'
          · subst hEa; exact fun hh => ne₂₃_of_btw hh rfl
          · exact fun hBEa => hmin E hE' (btw_outer hBEa h)
        · -- the minimum of the tail is nearer than `a`
          refine ⟨m, List.mem_cons_of_mem _ hmem, ?_⟩
          intro E hE
          rcases List.mem_cons.mp hE with hEa | hE'
          · subst hEa; exact not_btw_acb h
          · exact hmin E hE'

/-! ## 2. The first boundary point along a segment -/

section FirstHit

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- Clamping to a ray preserves "is a boundary point", provided the clamping target is one. -/
theorem onBoundary_clampRay {F : Fig P} {B V X : P}
    (hV : OnBoundary F V) (hX : OnBoundary F X) : OnBoundary F (clampRay B V X) := by
  classical
  by_cases h : X ≠ B ∧ OnRay B V X
  · rw [clampRay_eq h]; exact hX
  · rw [clampRay, ite_eq_right h]; exact hV

/-- The cut of a boundary edge by a transversal is a boundary point — including the
degenerate case, where `edgeCut` returns its default. -/
theorem onBoundary_edgeCut {F : Fig P} {m : Line P} {f : P × P} {V : P}
    (hf : f ∈ figEdges F) (hV : OnBoundary F V) : OnBoundary F (edgeCut m f V) := by
  classical
  by_cases h : ∃ X : P, On X m ∧ OnSegment f.1 f.2 X
  · exact ⟨f, hf, (edgeCut_spec h).2⟩
  · rw [edgeCut, dite_eq_right h]; exact hV

/--
**The nearest boundary candidate on the ray `B→V`.**

The candidate list carries, for every boundary edge `f`, its cut by the line `m` and its two
endpoints, each clamped to the ray `B→V`; `V` itself heads the list, which is therefore
nonempty, and is also the default of every clamp and of `edgeCut`, so *every* candidate is a
boundary point.  The output is the nearest one, together with the three per-edge minimality
statements the first-hit argument consumes.
-/
theorem exists_rayMinBoundary {F : Fig P} (m : Line P) {B V : P}
    (hV : OnBoundary F V) (hBV : B ≠ V) :
    ∃ Y : P, OnBoundary F Y ∧ Y ≠ B ∧ OnRay B V Y ∧
      (∀ f ∈ figEdges F, ¬ Btw B (clampRay B V (edgeCut m f V)) Y) ∧
      (∀ f ∈ figEdges F, ¬ Btw B (clampRay B V f.1) Y) ∧
      (∀ f ∈ figEdges F, ¬ Btw B (clampRay B V f.2) Y) := by
  classical
  have hgood : ∀ E ∈ V :: ((figEdges F).map (fun f => clampRay B V (edgeCut m f V))
      ++ ((figEdges F).map (fun f => clampRay B V f.1)
        ++ (figEdges F).map (fun f => clampRay B V f.2))),
      E ≠ B ∧ OnRay B V E := by
    intro E hE
    rcases List.mem_cons.mp hE with hEV | hE'
    · rw [hEV]; exact ⟨Ne.symm hBV, onRay_self B V⟩
    · rcases List.mem_append.mp hE' with h | h
      · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
        exact clampRay_good hBV _
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
          exact clampRay_good hBV _
        · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
          exact clampRay_good hBV _
  have hbdry : ∀ E ∈ V :: ((figEdges F).map (fun f => clampRay B V (edgeCut m f V))
      ++ ((figEdges F).map (fun f => clampRay B V f.1)
        ++ (figEdges F).map (fun f => clampRay B V f.2))),
      OnBoundary F E := by
    intro E hE
    rcases List.mem_cons.mp hE with hEV | hE'
    · rw [hEV]; exact hV
    · rcases List.mem_append.mp hE' with h | h
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        exact onBoundary_clampRay hV (onBoundary_edgeCut hf hV)
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
          exact onBoundary_clampRay hV ⟨f, hf, Or.inl rfl⟩
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
          exact onBoundary_clampRay hV ⟨f, hf, Or.inr (Or.inl rfl)⟩
  obtain ⟨Y, hYmem, hYmin⟩ := exists_rayMin hBV V _ hgood
  obtain ⟨hYB, hYray⟩ := hgood Y hYmem
  refine ⟨Y, hbdry Y hYmem, hYB, hYray, ?_, ?_, ?_⟩
  · exact fun f hf => hYmin _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))))
  · exact fun f hf => hYmin _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))))))
  · exact fun f hf => hYmin _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))))))

end FirstHit

/-- **A closed segment whose endpoints are each `Y` or beyond `Y` stays at or beyond `Y`.**
The mixed-endpoint companion of `btw_of_btw_of_onSegment`. -/
theorem btw_or_eq_of_onSegment [ElemDim P] {B Y U W Z : P}
    (hU : Btw B Y U ∨ U = Y) (hW : Btw B Y W ∨ W = Y) (hZ : OnSegment U W Z) :
    Btw B Y Z ∨ Z = Y := by
  rcases hU with hU | rfl
  · rcases hW with hW | rfl
    · exact Or.inl (btw_of_btw_of_onSegment hU hW hZ)
    · rcases hZ with rfl | rfl | hb
      · exact Or.inl hU
      · exact Or.inr rfl
      · exact Or.inl (ElemPlane.btw_symm (btw_inner hb (ElemPlane.btw_symm hU)))
  · rcases hW with hW | rfl
    · rcases hZ with rfl | rfl | hb
      · exact Or.inr rfl
      · exact Or.inl hW
      · exact Or.inl (ElemPlane.btw_symm
          (btw_inner (ElemPlane.btw_symm hb) (ElemPlane.btw_symm hW)))
    · rcases hZ with rfl | rfl | hb
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact absurd rfl (ne₁₃_of_btw hb)

section FirstHit2

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**The first boundary point of a segment leaving an off-boundary point.**

From `B` off the boundary of `F` towards any boundary point `V`, there is a boundary point
`Y` such that the closed segment `[B,Y]` meets the boundary only at `Y`.  (`Y` need not lie
on `[B,V]`; only the ray `B→V` is used.)

Proof: `Y` is the nearest candidate of `exists_rayMinBoundary`.  A boundary point `Z` of
`[B,Y]` other than `Y` would lie strictly between `B` and `Y` and on the line `BV`; the edge
`f` carrying it either crosses that line — and then `Z` *is* the cut `edgeCut m f V`, a
candidate nearer than `Y` — or lies along it, and then both its endpoints are candidates, so
both are at or beyond `Y`, whence so is `Z`.
-/
theorem exists_firstBoundaryHit {F : Fig P} {B V : P}
    (hB : ¬ OnBoundary F B) (hV : OnBoundary F V) (hBV : B ≠ V) :
    ∃ Y : P, OnBoundary F Y ∧ ∀ Z : P, OnSegment B Y Z → Z = Y ∨ ¬ OnBoundary F Z := by
  classical
  obtain ⟨m, hBm, hVm⟩ := ElemPlane.post_1 hBV
  obtain ⟨Y, hYb, hYB, hYray, hmin0, hmin1, hmin2⟩ :=
    exists_rayMinBoundary (F := F) m hV hBV
  refine ⟨Y, hYb, ?_⟩
  intro Z hZ
  by_cases hZY : Z = Y
  · exact Or.inl hZY
  refine Or.inr ?_
  intro hZbd
  have hZB : Z ≠ B := fun h => hB (h ▸ hZbd)
  have hBZY : Btw B Z Y := by
    rcases hZ with h | h | h
    · exact absurd h hZB
    · exact absurd h hZY
    · exact h
  have hYm : On Y m := on_of_onRay hYray hBV hBm hVm
  have hZm : On Z m := onMid_of_btw hBZY hBm hYm
  have hZray : OnRay B V Z := by
    rcases onRay_or_btw hBm hVm hZm hBV hZB with h | h
    · exact h
    · exact absurd hBZY (ElemPlane.btw_asymm (btw_of_opposite h hYray hYB))
  obtain ⟨f, hf, hZf⟩ := hZbd
  by_cases hnb : On f.1 m ∧ On f.2 m
  · have h1B : f.1 ≠ B := fun h => hB ⟨f, hf, Or.inl h.symm⟩
    have h2B : f.2 ≠ B := fun h => hB ⟨f, hf, Or.inr (Or.inl h.symm)⟩
    have beyond : ∀ x : P, x ≠ B → OnRay B V x → ¬ Btw B x Y → Btw B Y x ∨ x = Y := by
      intro x hxB hxray hnot
      by_cases hxY : x = Y
      · exact Or.inr hxY
      · rcases btw_or_btw_of_onRay hBV hxray hYray hxB hYB hxY with h | h
        · exact absurd h hnot
        · exact Or.inl h
    rcases onRay_or_btw hBm hVm hnb.1 hBV h1B with h1 | h1
    · rcases onRay_or_btw hBm hVm hnb.2 hBV h2B with h2 | h2
      · -- both endpoints of `f` are candidates, so neither precedes `Y`
        have hn1 : ¬ Btw B f.1 Y := by
          have h := hmin1 f hf
          rwa [clampRay_eq ⟨h1B, h1⟩] at h
        have hn2 : ¬ Btw B f.2 Y := by
          have h := hmin2 f hf
          rwa [clampRay_eq ⟨h2B, h2⟩] at h
        rcases btw_or_eq_of_onSegment (beyond f.1 h1B h1 hn1) (beyond f.2 h2B h2 hn2) hZf
          with h | h
        · exact not_btw_acb hBZY h
        · exact hZY h
      · exact hB ⟨f, hf, Or.inr (Or.inr (ElemPlane.btw_symm (btw_of_opposite h2 h1 h1B)))⟩
    · rcases onRay_or_btw hBm hVm hnb.2 hBV h2B with h2 | h2
      · exact hB ⟨f, hf, Or.inr (Or.inr (btw_of_opposite h1 h2 h2B))⟩
      · -- both endpoints across `B`, hence so is `Z`
        have hb1 : Btw f.1 B Z := btw_of_opposite h1 hZray hZB
        have hb2 : Btw f.2 B Z := btw_of_opposite h2 hZray hZB
        rcases hZf with rfl | rfl | hb
        · exact ne₁₃_of_btw hb1 rfl
        · exact ne₁₃_of_btw hb2 rfl
        · exact hB ⟨f, hf, Or.inr (Or.inr (btw_outer hb1 hb))⟩
  · -- `f` is not along `m`: `Z` is its unique cut, hence a candidate nearer than `Y`
    have hex : ∃ X : P, On X m ∧ OnSegment f.1 f.2 X := ⟨Z, hZm, hZf⟩
    obtain ⟨hcb, hcf⟩ := edgeCut_spec (dflt := V) hex
    have hcut : edgeCut m f V = Z := edgeCut_unique' hnb hcb hcf hZm hZf
    have h := hmin0 f hf
    rw [hcut, clampRay_eq ⟨hZB, hZray⟩] at h
    exact h hBZY

end FirstHit2

/-! ## 3. Spine row 29 from spine row 28 -/

section Row29

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/--
**Spine row 29 (finite Forder X.7) from spine row 28 (Forder X.9).**

Given `AccessibleEndpointToSideS8B` — the only remaining hypothesis, spine row 28 — every
point off the boundary of a simple rectilinear figure reaches every prescribed boundary
point by a way meeting the boundary only there.

The argument is the cyclic walk of `ForderAccess.lean` §4 started at a genuine first hit:

1. rows 27+28 together move reachability along a boundary edge, from `e.1` to `e.2`
   (through any interior point of the edge, supplied by `btw_dense_s1`);
2. `exists_firstBoundaryHit` produces a boundary point `Y` reachable from `B`;
3. row 27 promotes `Y` to a vertex of `F`;
4. `reach_all_of_mem` propagates around the whole edge cycle;
5. row 28 descends from a vertex to the prescribed target `C`.
-/
theorem boundaryPointReachableS8B_of_endpointToSide
    (h4 : AccessibleEndpointToSideS8B P) : BoundaryPointReachableS8B P := by
  classical
  intro F B C hF hB hC
  -- (1) reachability moves along every boundary edge
  have step : ∀ e ∈ figEdges F, EndTouchesBoundaryWayS8B F B e.1 →
      EndTouchesBoundaryWayS8B F B e.2 := by
    intro e he hR
    have he' : (e.1, e.2) ∈ figEdges F := he
    have hne : e.1 ≠ e.2 := figEdges_ne_i45 (Nat.le_trans (by omega) hF.1) hF.2.1 he
    obtain ⟨C', hC'⟩ := btw_dense_s1 (P := P) hne
    have hRC' : EndTouchesBoundaryWayS8B F B C' := h4 hF he' hC' hR
    exact (accessibleSideToEndpointsS8B hF he' hC' hRC').2
  -- (2) a first boundary hit along the segment towards some vertex
  obtain ⟨V₀, hV₀⟩ := exists_mem_of_simple hF
  have hV₀b : OnBoundary F V₀ := onBoundary_of_mem hV₀
  have hBV₀ : B ≠ V₀ := fun h => hB (h ▸ hV₀b)
  obtain ⟨Y, hYb, hYres⟩ := exists_firstBoundaryHit hB hV₀b hBV₀
  have hRY : EndTouchesBoundaryWayS8B F B Y :=
    endTouchesBoundaryWayS8B_of_segment hYb hB hYres
  -- (3) promote the hit to a vertex
  have hvertex : ∃ v : P, v ∈ F ∧ EndTouchesBoundaryWayS8B F B v := by
    obtain ⟨f, hf, hYf⟩ := hYb
    have hf' : (f.1, f.2) ∈ figEdges F := hf
    rcases hYf with h | h | h
    · exact ⟨f.1, (figEdges_mem hf).1, h ▸ hRY⟩
    · exact ⟨f.2, (figEdges_mem hf).2, h ▸ hRY⟩
    · exact ⟨f.1, (figEdges_mem hf).1, (accessibleSideToEndpointsS8B hF hf' h hRY).1⟩
  obtain ⟨v, hv, hRv⟩ := hvertex
  -- (4) propagate around the edge cycle
  have hall : ∀ u ∈ F, EndTouchesBoundaryWayS8B F B u :=
    reach_all_of_mem (R := fun X => EndTouchesBoundaryWayS8B F B X) step hv hRv
  -- (5) descend to the prescribed target
  obtain ⟨g, hg, hCg⟩ := hC
  have hg' : (g.1, g.2) ∈ figEdges F := hg
  rcases hCg with h | h | h
  · rw [h]; exact hall g.1 (figEdges_mem hg).1
  · rw [h]; exact hall g.2 (figEdges_mem hg).2
  · exact h4 hF hg' h (hall g.1 (figEdges_mem hg).1)

end Row29

/-! ## Audit -/

/-- info: 'Elements.I45Research.exists_rayMin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rayMin

/-- info: 'Elements.I45Research.onBoundary_clampRay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onBoundary_clampRay

/-- info: 'Elements.I45Research.onBoundary_edgeCut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onBoundary_edgeCut

/-- info: 'Elements.I45Research.exists_rayMinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rayMinBoundary

/-- info: 'Elements.I45Research.btw_or_eq_of_onSegment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_or_eq_of_onSegment

/-- info: 'Elements.I45Research.exists_firstBoundaryHit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_firstBoundaryHit

/-- info: 'Elements.I45Research.boundaryPointReachableS8B_of_endpointToSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boundaryPointReachableS8B_of_endpointToSide

end I45Research
end Elements
