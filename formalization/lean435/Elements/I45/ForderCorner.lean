module

public import Elements.I45.ForderAccess

@[expose] public section


/-!
# I.45 repair — Forder X.9, the corner step  (WS-V7-B2, spine row 28)

`Elements/I45/ForderAccess.lean` closes spine rows 27 and 29 and records the one item of the
`tools/v7/WSV7B2_OBSTRUCTION.md` residue table it does **not** close:

> spine row 28 (Forder X.9); … a corner sector obstruction which the empty-triangle
> machinery alone does not resolve.

This module resolves it and proves `AccessibleEndpointToSideS8B` (spine row 28) by type-level
identity.

## The obstruction, and its resolution

Row 27 goes from an interior point `C` of the side `(A,D)` *outwards* to the endpoint `A`: the
approach segment already points along the side, so the empty triangle `E C F₀` of
`endTouchesBoundary_endpoint_core` never has to leave the sector of the polygon the way came
in by.  Row 28 goes the other way — from the corner `A` *inwards* to `C` — and the last
segment of the given way may arrive at `A` inside the sector bounded by the two edge lines

* `p`, the line of the **incoming** edge `(U,A)`, and
* `q`, the line of the **outgoing** edge `(A,D)` (which carries `C`),

from which the straight segment to `C` must cross one of the two edges at `A`.

§3 isolates the sector condition that makes the straight shot work (`KEY FACT` of the
work order):

* **(i)** the point is on `D`'s side of `p` — then the whole segment to `C` is, so it misses
  `p ⊇ [U,A]`, and it misses `[A,D]` because it meets `q` only at `C`;
* **(ii)** the point is separated from `U` by `q` — then `[U,A] \ {A}` and the segment to `C`
  minus `C` lie strictly on opposite sides of `q`.

Only the fourth quadrant `Sep p · D ∧ SameSide q · U` fails, and §4 walks out of it with one
detour hop into the opposite quadrant `Sep p · D ∧ Sep q · U`, whose two-hop path is
boundary-free by the very same empty-triangle step (§2 of `ForderAccess`).

§5 shows that the arrival point can always be taken in a quadrant, or already carries the
data the detour needs: the last segment of the way either misses both edge lines — in which
case the quadrant split is available — or runs *along* one of them, and then betweenness
along that line is forced, giving (ii) outright (along `p`) or the detour hypothesis
(along `q`).

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 0. Half-plane and edge-incidence bookkeeping -/

/-- Separation by a line is symmetric. -/
theorem sep_symm {l : Line P} {A B : P} (h : Sep l A B) : Sep l B A := by
  obtain ⟨hA, hB, X, hX, hb⟩ := h
  exact ⟨hB, hA, X, hX, ElemPlane.btw_symm hb⟩

/-- The two half-plane relations are exclusive. -/
theorem not_sep_of_sameSide {l : Line P} {A B : P}
    (h₁ : SameSide l A B) (h₂ : Sep l A B) : False := h₁.2.2 h₂.2.2

omit [ElemPlane P] in
/-- AUXILIARY.  Every vertex of a cyclic edge chain closing at `first` is the **second**
endpoint of one of its edges.  The mirror of `figEdgesAux_exists_fst`. -/
theorem figEdgesAux_exists_snd (first : P) :
    ∀ (t : List P) (a : P) {V : P}, (V ∈ t ∨ V = first) →
      ∃ e ∈ figEdgesAux first (a :: t), e.2 = V := by
  intro t
  induction t with
  | nil =>
      intro a V hV
      rcases hV with h | h
      · simp at h
      · exact ⟨(a, first), by simp [figEdgesAux], h.symm⟩
  | cons b t' ih =>
      intro a V hV
      rcases hV with h | h
      · rcases List.mem_cons.mp h with hVb | hVt'
        · exact ⟨(a, b), by simp [figEdgesAux], hVb.symm⟩
        · obtain ⟨e, he, hV'⟩ := ih b (Or.inl hVt')
          exact ⟨e, by simp [figEdgesAux, he], hV'⟩
      · obtain ⟨e, he, hV'⟩ := ih b (Or.inr h)
        exact ⟨e, by simp [figEdgesAux, he], hV'⟩

omit [ElemPlane P] in
/-- **Every vertex of a figure is the second endpoint of a boundary edge** — i.e. every
vertex has a predecessor.  (`ForderEngine.exists_edge_fst` is the successor form.) -/
theorem exists_edge_snd {F : Fig P} {V : P} (h : V ∈ F) : ∃ e ∈ figEdges F, e.2 = V := by
  cases F with
  | nil => simp at h
  | cons a t =>
      rcases List.mem_cons.mp h with hVa | h'
      · exact figEdgesAux_exists_snd a t a (Or.inr hVa)
      · exact figEdgesAux_exists_snd a t a (Or.inl h')

/-- A vertex lies on no boundary edge that is not incident to it. -/
theorem not_onSegment_of_not_incident {F : Fig P} (hF : SimpleRectilinearFig F)
    {A : P} (hA : A ∈ F) {e : P × P} (he : e ∈ figEdges F)
    (hb : ¬ (e.1 = A ∨ e.2 = A)) : ¬ OnSegment e.1 e.2 A := by
  rintro (h | h | h)
  · exact hb (Or.inl h.symm)
  · exact hb (Or.inr h.symm)
  · exact not_mem_of_btw_edge hF he h hA

/-- **The boundary edges incident to `A` are exactly its predecessor and its successor.** -/
theorem incident_edge_eq {F : Fig P} (hF : SimpleRectilinearFig F) {U A D : P}
    (hUA : (U, A) ∈ figEdges F) (hAD : (A, D) ∈ figEdges F)
    {e : P × P} (he : e ∈ figEdges F) (hb : e.1 = A ∨ e.2 = A) :
    (e.1 = A ∧ e.2 = D) ∨ (e.1 = U ∧ e.2 = A) := by
  rcases hb with h | h
  · exact Or.inl ⟨h, figEdges_succ_unique hF.2.1 (by rw [← h]; exact he) hAD⟩
  · exact Or.inr ⟨figEdges_pred_unique hF.2.1 (by rw [← h]; exact he) hUA, h⟩

section Corner

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-! ## 1. A boundary-free first step *from* a boundary vertex

`exists_boundaryFree_step_off` (`ForderEngine` §6) needs its origin off the boundary; here the
origin is the corner `A` itself, and the two edges through `A` are excluded by the hypothesis
that the chosen direction line `r` carries neither `D` nor `U` — i.e. `r` is neither of the
two edge lines.
-/

/--
**The first boundary point along a ray leaving a corner.**  From the vertex `A` of an accepted
figure, along any line `r` through `A` which carries neither the successor `D` nor the
predecessor `U` of `A`, there is a point `G` of the open segment `A G₀` with `[A,G]` meeting
the boundary only at `A`.
-/
theorem exists_freeStep_at_vertex {F : Fig P} (hF : SimpleRectilinearFig F)
    {U A D : P} (hUA : (U, A) ∈ figEdges F) (hAD : (A, D) ∈ figEdges F)
    {r : Line P} {G₀ : P} (hAr : On A r) (hG₀r : On G₀ r) (hAG₀ : A ≠ G₀)
    (hDr : ¬ On D r) (hUr : ¬ On U r) :
    ∃ G : P, Btw A G G₀ ∧ ∀ Z : P, OnSegment A G Z → Z = A ∨ ¬ OnBoundary F Z := by
  classical
  obtain ⟨G, hAGG₀, hfloor⟩ :=
    exists_rayFloor_s2 (P := P) hAG₀
      ((figEdges F).map (fun f => clampRay A G₀ (edgeCut r f G₀))
        ++ ((figEdges F).map (fun f => clampRay A G₀ f.1)
          ++ (figEdges F).map (fun f => clampRay A G₀ f.2)))
      (by
        intro E hE
        rcases List.mem_append.mp hE with h | h
        · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
          exact clampRay_good hAG₀ _
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
            exact clampRay_good hAG₀ _
          · obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
            exact clampRay_good hAG₀ _)
  have hGr : On G r := onMid_of_btw hAGG₀ hAr hG₀r
  have hAmem : A ∈ F := (figEdges_mem hAD).1
  refine ⟨G, hAGG₀, ?_⟩
  intro Z hZ
  by_cases hZA : Z = A
  · exact Or.inl hZA
  refine Or.inr ?_
  intro hZbd
  have hZray : OnRay A G₀ Z := onRay_of_onSegment_step hAGG₀ hZ hZA
  have hZr : On Z r := on_of_onSegment hAr hGr hZ
  obtain ⟨f, hf, hZf⟩ := hZbd
  refine not_btw_of_onSegment hZ ?_
  by_cases hnb : On f.1 r ∧ On f.2 r
  · -- the edge `f` lies along `r`; it is then incident to neither `A`'s successor nor its
    -- predecessor, hence not to `A`, and both endpoints are floored
    have h1A : f.1 ≠ A := by
      intro h
      have hmem : (A, f.2) ∈ figEdges F := by rw [← h]; exact hf
      exact hDr (figEdges_succ_unique hF.2.1 hmem hAD ▸ hnb.2)
    have h2A : f.2 ≠ A := by
      intro h
      have hmem : (f.1, A) ∈ figEdges F := by rw [← h]; exact hf
      exact hUr (figEdges_pred_unique hF.2.1 hmem hUA ▸ hnb.1)
    rcases onRay_or_btw hAr hG₀r hnb.1 hAG₀ h1A with h1 | h1
    · rcases onRay_or_btw hAr hG₀r hnb.2 hAG₀ h2A with h2 | h2
      · have hb1 : Btw A G f.1 := by
          have hmem : clampRay A G₀ f.1 ∈
              (figEdges F).map (fun f => clampRay A G₀ (edgeCut r f G₀))
                ++ ((figEdges F).map (fun f => clampRay A G₀ f.1)
                  ++ (figEdges F).map (fun f => clampRay A G₀ f.2)) :=
            List.mem_append.mpr (Or.inr (List.mem_append.mpr
              (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))))
          have := hfloor _ hmem
          rwa [clampRay_eq ⟨h1A, h1⟩] at this
        have hb2 : Btw A G f.2 := by
          have hmem : clampRay A G₀ f.2 ∈
              (figEdges F).map (fun f => clampRay A G₀ (edgeCut r f G₀))
                ++ ((figEdges F).map (fun f => clampRay A G₀ f.1)
                  ++ (figEdges F).map (fun f => clampRay A G₀ f.2)) :=
            List.mem_append.mpr (Or.inr (List.mem_append.mpr
              (Or.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))))
          have := hfloor _ hmem
          rwa [clampRay_eq ⟨h2A, h2⟩] at this
        exact btw_of_btw_of_onSegment hb1 hb2 hZf
      · exact absurd hAmem
          (not_mem_of_btw_edge hF hf (ElemPlane.btw_symm (btw_of_opposite h2 h1 h1A)))
    · rcases onRay_or_btw hAr hG₀r hnb.2 hAG₀ h2A with h2 | h2
      · exact absurd hAmem (not_mem_of_btw_edge hF hf (btw_of_opposite h1 h2 h2A))
      · exfalso
        have hb1 : Btw f.1 A Z := btw_of_opposite h1 hZray hZA
        have hb2 : Btw f.2 A Z := btw_of_opposite h2 hZray hZA
        rcases hZf with rfl | rfl | hb
        · exact ne₁₃_of_btw hb1 rfl
        · exact ne₁₃_of_btw hb2 rfl
        · exact absurd hAmem (not_mem_of_btw_edge hF hf (btw_outer hb1 hb))
  · have hex : ∃ X : P, On X r ∧ OnSegment f.1 f.2 X := ⟨Z, hZr, hZf⟩
    obtain ⟨hcb, hcf⟩ := edgeCut_spec (dflt := G₀) hex
    have hcut : edgeCut r f G₀ = Z := edgeCut_unique' hnb hcb hcf hZr hZf
    have hmem : clampRay A G₀ (edgeCut r f G₀) ∈
        (figEdges F).map (fun f => clampRay A G₀ (edgeCut r f G₀))
          ++ ((figEdges F).map (fun f => clampRay A G₀ f.1)
            ++ (figEdges F).map (fun f => clampRay A G₀ f.2)) :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩))
    rw [hcut, clampRay_eq ⟨hZA, hZray⟩] at hmem
    exact hfloor Z hmem

/-! ## 2. The corner data

The standing configuration of rows 27–29 at the corner `A`: the two boundary edges through
`A`, their lines `p` and `q`, and the interior point `C` of the outgoing edge.
-/

/-- The sector configuration at the corner `A`. -/
structure CornerData (F : Fig P) (U A D : P) (p q : Line P) : Prop where
  edgeIn : (U, A) ∈ figEdges F
  edgeOut : (A, D) ∈ figEdges F
  onUp : On U p
  onAp : On A p
  onAq : On A q
  onDq : On D q
  offDp : ¬ On D p
  offUq : ¬ On U q

namespace CornerData

variable {F : Fig P} {U A D : P} {p q : Line P}

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
theorem memA (h : CornerData F U A D p q) : A ∈ F := (figEdges_mem h.edgeOut).1

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
theorem boundaryA (h : CornerData F U A D p q) : OnBoundary F A := onBoundary_of_mem h.memA

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
theorem neAD (h : CornerData F U A D p q) : A ≠ D := fun k => h.offDp (k ▸ h.onAp)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
theorem neUA (h : CornerData F U A D p q) : U ≠ A := fun k => h.offUq (k ▸ h.onAq)

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] in
/-- The two edge lines meet only at `A`. -/
theorem off_q_of_on_p (h : CornerData F U A D p q) {X : P} (hXp : On X p) (hXq : On X q)
    (hXA : X ≠ A) : False :=
  h.offDp (ElemPlane.line_unique hXA hXq h.onAq hXp h.onAp ▸ h.onDq)

end CornerData

/-! ## 3. The good sector — a straight shot from the arrival point to `C`

This is the `KEY FACT` of the work order, discharged once and consumed twice (§4 uses it for
the second hop of the detour, §5 for the direct case).
-/

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] in
/--
**The straight shot.**  Let `X` be a point off the boundary whose open segment to the corner
`A` misses the boundary, which is off the line `q` of the side carrying `C`, whose triangle
with `C` and `A` contains no vertex of `F` off the line `CA`, and which lies in one of the two
*good* sectors at `A`.  Then the closed segment from `X` to `C` meets the boundary only at
`C`.
-/
theorem segment_to_side_free_of_goodPoint {F : Fig P} (hF : SimpleRectilinearFig F)
    {U A C D : P} {p q : Line P} (hc : CornerData F U A D p q) (hACD : Btw A C D)
    {X : P}
    (hXoff : ¬ OnBoundary F X)
    (hXA : ∀ e ∈ figEdges F, ¬ SegMeetsEdge A X e)
    (hXq : ¬ On X q)
    (hempty : ∀ V ∈ F, V ≠ C → ¬ Collinear C A V → ¬ InTri C A X V)
    (hgood : SameSide p X D ∨ Sep q X U) :
    ∀ Z : P, OnSegment X C Z → Z = C ∨ ¬ OnBoundary F Z := by
  classical
  have hCq : On C q := onMid_of_btw hACD hc.onAq hc.onDq
  have hCF : C ∉ F := not_mem_of_btw_edge hF hc.edgeOut hACD
  have hAC : A ≠ C := ne₁₂_of_btw hACD
  have hnc : ¬ Collinear C A X := by
    rintro ⟨l, hCl, hAl, hXl⟩
    exact hXq (ElemPlane.line_unique (Ne.symm hAC) hCl hAl hCq hc.onAq ▸ hXl)
  -- the segment `[X,C]` meets `q` only at `C`
  have hoffq : ∀ Z : P, OnSegment X C Z → Z ≠ C → ¬ On Z q := by
    intro Z hZ hZC hZq
    rcases hZ with rfl | h | hb
    · exact hXq hZq
    · exact hZC h
    · obtain ⟨l, hXl, hZl, hCl⟩ := ElemPlane.btw_collinear hb
      exact hXq (ElemPlane.line_unique hZC hZl hCl hZq hCq ▸ hXl)
  refine segment_free_of_emptyTriangle (F := F) (fun e => e.1 = A ∨ e.2 = A) hnc ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · -- `C` is on no edge but the one carrying it, which is incident to `A`
    intro e he hb hCe
    rcases hCe with h | h | h
    · exact hCF (h ▸ (figEdges_mem he).1)
    · exact hCF (h ▸ (figEdges_mem he).2)
    · exact hb (Or.inl (congrArg Prod.fst
        (figEdges_unique_of_btw hF he hc.edgeOut h hACD)))
  · exact fun e he hb => not_onSegment_of_not_incident hF hc.memA he hb
  · exact fun e he _ h => hXoff ⟨e, he, h⟩
  · exact fun e he _ => hXA e he
  · -- the side `C A` is crossed only by the edge `(A,D)`
    rintro e he hb ⟨W, hW, hWe⟩
    exact hb (Or.inl (congrArg Prod.fst (figEdges_unique_of_btw hF he hc.edgeOut hWe
      (btw_outer (ElemPlane.btw_symm hW) hACD))))
  · -- no vertex of `F` other than `A` lies in the closed triangle `C A X`
    have key : ∀ V : P, V ∈ F → V ≠ A → ¬ InTri C A X V := by
      intro V hV hVA hin
      have hVC : V ≠ C := fun h => hCF (h ▸ hV)
      by_cases hcol : Collinear C A V
      · rcases onSegment_of_inTri_collinear hnc hin hcol with h | h | h
        · exact hVC h
        · exact hVA h
        · exact not_mem_of_btw_edge hF hc.edgeOut
            (btw_outer (ElemPlane.btw_symm h) hACD) hV
      · exact hempty V hV hVC hcol hin
    intro e he hb
    exact ⟨key e.1 (figEdges_mem he).1 (fun h => hb (Or.inl h)),
      key e.2 (figEdges_mem he).2 (fun h => hb (Or.inr h))⟩
  · -- the two edges through `A` are missed: this is the sector condition
    intro e he hb Z hZ hZC hZe
    have hZq : ¬ On Z q := hoffq Z hZ hZC
    rcases incident_edge_eq hF hc.edgeIn hc.edgeOut he hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- `e = (A,D)`, whose closed segment lies on `q`
      refine hZq (on_of_onSegment ?_ ?_ hZe)
      · rw [h1]; exact hc.onAq
      · rw [h2]; exact hc.onDq
    · -- `e = (U,A)`, whose closed segment lies on `p`
      have hZp : On Z p := by
        refine on_of_onSegment ?_ ?_ hZe
        · rw [h1]; exact hc.onUp
        · rw [h2]; exact hc.onAp
      rcases hgood with hs | hsep
      · -- (i) the whole segment `[X,C]` is strictly on `D`'s side of `p`
        have hDX : SameSide p D X := sameSide_symm hs
        have hDC : SameSide p D C :=
          sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hACD) hc.onAp hc.offDp)
        have hDZ : SameSide p D Z := by
          rcases hZ with rfl | rfl | hb'
          · exact hDX
          · exact hDC
          · exact sameSide_of_btw_of_sameSide hDX hDC hb'
        exact hDZ.2.1 hZp
      · -- (ii) `[U,A] \ {A}` and `[X,C] \ {C}` are strictly on opposite sides of `q`
        have hZU : SameSide q Z U := by
          rcases hZe with h | h | h
          · rw [h, h1]; exact sameSide_refl hc.offUq
          · exact absurd (by rw [h, h2]; exact hc.onAq : On Z q) hZq
          · refine sameSide_of_btw_end (A := U) (D := Z) (B := A) ?_ hc.onAq hc.offUq
            rw [← h1, ← h2]; exact h
        have hZX : SameSide q Z X := by
          rcases hZ with rfl | h | hb'
          · exact sameSide_refl hXq
          · exact absurd h hZC
          · exact sameSide_of_btw_end hb' hCq hXq
        exact not_sep_of_sameSide
          (sameSide_trans (sameSide_symm hZX) hZU) hsep

/-! ## 4. The detour hop around the corner

The bad sector is `Sep p · D ∧ SameSide q · U`; only `Sep p · D` is used.  One hop lands in
`Sep p · D ∧ Sep q · U`, which is good by §3 (ii), and the hop itself is boundary-free because
both its endpoints are strictly on the non-`D` side of `p`, so its closed segment misses
`p ⊇ [U,A]` and meets `q` off the closed edge `[A,D]`.
-/

/--
**The corner detour.**  From a point `Y` off the boundary, whose open segment to the corner
`A` misses the boundary, and which is separated from `D` by the incoming edge line `p`, one
reaches a point `G` of the opposite sector by a single boundary-free segment.
-/
theorem exists_corner_detour {F : Fig P} (hF : SimpleRectilinearFig F)
    {U A D : P} {p q : Line P} (hc : CornerData F U A D p q)
    {Y : P} (hYoff : ¬ OnBoundary F Y)
    (hAY : ∀ Z : P, OnSegment A Y Z → Z = A ∨ ¬ OnBoundary F Z)
    (hYD : Sep p Y D) :
    ∃ G : P, ¬ OnBoundary F G ∧
      (∀ Z : P, OnSegment A G Z → Z = A ∨ ¬ OnBoundary F Z) ∧
      Sep q G U ∧ (∀ Z : P, OnSegment Y G Z → ¬ OnBoundary F Z) := by
  classical
  have hAY' : A ≠ Y := fun h => hYoff (h ▸ hc.boundaryA)
  obtain ⟨n₀, hAn₀, hYn₀⟩ := ElemPlane.post_1 hAY'
  -- the opposite ray along `q`
  obtain ⟨X₁, hDAX₁⟩ := ElemPlane.btw_extend (Ne.symm hc.neAD)
  have hX₁q : On X₁ q := on₃_of_btw hDAX₁ hc.onDq hc.onAq
  have hAX₁ : A ≠ X₁ := ne₂₃_of_btw hDAX₁
  have hX₁p : ¬ On X₁ p := fun h => hc.off_q_of_on_p h hX₁q (Ne.symm hAX₁)
  have hSepX₁ : Sep p D X₁ := sep_of_btw hc.onAp hc.offDp hX₁p hDAX₁
  -- the opposite ray along `p`
  obtain ⟨Y₁, hUAY₁⟩ := ElemPlane.btw_extend hc.neUA
  have hY₁p : On Y₁ p := on₃_of_btw hUAY₁ hc.onUp hc.onAp
  have hAY₁ : A ≠ Y₁ := ne₂₃_of_btw hUAY₁
  have hY₁q : ¬ On Y₁ q := fun h => hc.off_q_of_on_p hY₁p h (Ne.symm hAY₁)
  have hSepY₁ : Sep q U Y₁ := sep_of_btw hc.onAq hc.offUq hY₁q hUAY₁
  -- a point of the opposite sector, off the line `A Y`
  have hncX : ¬ Collinear X₁ A Y₁ := by
    rintro ⟨l, hX₁l, hAl, hY₁l⟩
    exact hY₁q (ElemPlane.line_unique (Ne.symm hAX₁) hX₁l hAl hX₁q hc.onAq ▸ hY₁l)
  have hX₁Y₁ : X₁ ≠ Y₁ := ne₁₃_of_not_collinear hncX
  obtain ⟨t, hX₁t, hY₁t⟩ := ElemPlane.post_1 hX₁Y₁
  have hAt : ¬ On A t := fun h => hncX ⟨t, hX₁t, h, hY₁t⟩
  obtain ⟨G₀, hX₁G₀Y₁, hG₀L⟩ :=
    exists_btw_not_mem (P := P) [meetPoint t n₀ A] hX₁Y₁
  have hG₀t : On G₀ t := onMid_of_btw hX₁G₀Y₁ hX₁t hY₁t
  have hG₀n₀ : ¬ On G₀ n₀ := by
    intro h
    obtain ⟨hMt, hMn₀⟩ := meetPoint_spec (g := t) (l := n₀) (dflt := A) ⟨G₀, hG₀t, h⟩
    have hne : G₀ ≠ meetPoint t n₀ A := fun k => hG₀L (by simp [k])
    exact hAt (ElemPlane.line_unique hne hG₀t hMt h hMn₀ ▸ hAn₀)
  have hSepG₀p : Sep p G₀ D :=
    sep_symm (sep_of_sep_of_sameSide hSepX₁
      (sameSide_symm (sameSide_of_btw_end hX₁G₀Y₁ hY₁p hX₁p)))
  have hSepG₀q : Sep q G₀ U :=
    sep_symm (sep_of_sep_of_sameSide hSepY₁
      (sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hX₁G₀Y₁) hX₁q hY₁q)))
  -- the direction line at `A`
  have hAG₀ : A ≠ G₀ := fun h => hSepG₀q.1 (h ▸ hc.onAq)
  obtain ⟨r, hAr, hG₀r⟩ := ElemPlane.post_1 hAG₀
  have hDr : ¬ On D r := by
    intro h
    exact hSepG₀q.1 (ElemPlane.line_unique hc.neAD hAr h hc.onAq hc.onDq ▸ hG₀r)
  have hUr : ¬ On U r := by
    intro h
    exact hSepG₀p.1 (ElemPlane.line_unique hc.neUA h hAr hc.onUp hc.onAp ▸ hG₀r)
  have hYr : ¬ On Y r := by
    intro h
    exact hG₀n₀ (ElemPlane.line_unique hAY' hAr h hAn₀ hYn₀ ▸ hG₀r)
  -- the boundary-free first step, then the empty-triangle shortening
  obtain ⟨G₁, hAG₁G₀, hAG₁free⟩ :=
    exists_freeStep_at_vertex hF hc.edgeIn hc.edgeOut hAr hG₀r hAG₀ hDr hUr
  have hG₁r : On G₁ r := onMid_of_btw hAG₁G₀ hAr hG₀r
  obtain ⟨G, hAGG₁, -, hempty⟩ :=
    exists_emptyTriangle_point F (A := Y) (C := A) (B' := G₁) hAr hG₁r
      (ne₁₂_of_btw hAG₁G₀) hYr
  have hGr : On G r := onMid_of_btw hAGG₁ hAr hG₁r
  have hAG : A ≠ G := ne₁₂_of_btw hAGG₁
  have hAGfree : ∀ Z : P, OnSegment A G Z → Z = A ∨ ¬ OnBoundary F Z :=
    fun Z hZ => hAG₁free Z (onSegment_of_btw_sub hAGG₁ hZ)
  have hGoff : ¬ OnBoundary F G :=
    (hAGfree G (Or.inr (Or.inl rfl))).elim (fun h => absurd h.symm hAG) id
  have hAGG₀ : Btw A G G₀ := btw_outer hAGG₁ hAG₁G₀
  have hsG : SameSide p G G₀ :=
    sameSide_of_btw_end (ElemPlane.btw_symm hAGG₀) hc.onAp hSepG₀p.1
  have hsGq : SameSide q G G₀ :=
    sameSide_of_btw_end (ElemPlane.btw_symm hAGG₀) hc.onAq hSepG₀q.1
  have hSepGp : Sep p G D :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm hSepG₀p) (sameSide_symm hsG))
  have hSepGq : Sep q G U :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm hSepG₀q) (sameSide_symm hsGq))
  refine ⟨G, hGoff, hAGfree, hSepGq, ?_⟩
  -- the hop `[Y,G]` is boundary-free
  have hnc : ¬ Collinear Y A G := by
    rintro ⟨l, hYl, hAl, hGl⟩
    exact hYr (ElemPlane.line_unique hAG hAl hGl hAr hGr ▸ hYl)
  have hYG : SameSide p Y G :=
    ⟨hYD.1, hSepGp.1,
      ElemPlane.two_sides hYD.2.1 hYD.1 hSepGp.1
        (by obtain ⟨W, hW, hb⟩ := hYD.2.2; exact ⟨W, hW, ElemPlane.btw_symm hb⟩)
        (by obtain ⟨W, hW, hb⟩ := hSepGp.2.2; exact ⟨W, hW, ElemPlane.btw_symm hb⟩)⟩
  have hside : ∀ Z : P, OnSegment G Y Z → SameSide p Y Z := by
    intro Z hZ
    rcases hZ with rfl | rfl | hb
    · exact hYG
    · exact sameSide_refl hYD.1
    · exact sameSide_of_btw_of_sameSide hYG (sameSide_refl hYD.1) hb
  have hres : ∀ Z : P, OnSegment G Y Z → Z = Y ∨ ¬ OnBoundary F Z := by
    refine segment_free_of_emptyTriangle (F := F) (fun e => e.1 = A ∨ e.2 = A) hnc ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · exact fun e he _ h => hYoff ⟨e, he, h⟩
    · exact fun e he hb => not_onSegment_of_not_incident hF hc.memA he hb
    · exact fun e he _ h => hGoff ⟨e, he, h⟩
    · rintro e he - ⟨W, hW, hWe⟩
      refine (hAGfree W (Or.inr (Or.inr hW))).elim (fun h => ne₁₂_of_btw hW h.symm) ?_
      exact fun h => h ⟨e, he, Or.inr (Or.inr hWe)⟩
    · rintro e he - ⟨W, hW, hWe⟩
      refine (hAY W (Or.inr (Or.inr (ElemPlane.btw_symm hW)))).elim
        (fun h => ne₂₃_of_btw hW h) ?_
      exact fun h => h ⟨e, he, Or.inr (Or.inr hWe)⟩
    · have key : ∀ V : P, V ∈ F → V ≠ A → ¬ InTri Y A G V := by
        intro V hV hVA hin
        have hVY : V ≠ Y := fun h => hYoff (h ▸ onBoundary_of_mem hV)
        by_cases hcol : Collinear Y A V
        · rcases onSegment_of_inTri_collinear hnc hin hcol with h | h | h
          · exact hVY h
          · exact hVA h
          · refine (hAY V (Or.inr (Or.inr (ElemPlane.btw_symm h)))).elim hVA ?_
            exact fun k => k (onBoundary_of_mem hV)
        · exact hempty V hV hVY hcol hin
      intro e he hb
      exact ⟨key e.1 (figEdges_mem he).1 (fun h => hb (Or.inl h)),
        key e.2 (figEdges_mem he).2 (fun h => hb (Or.inr h))⟩
    · rintro e he hb Z hZ -
      rcases incident_edge_eq hF hc.edgeIn hc.edgeOut he hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `e = (A,D)`: `Z` is off `p`, so `Z ≠ A`, and `[A,D] \ {A}` is on `D`'s side of `p`
        intro hZe
        have hZA : Z ≠ A := fun k => (hside Z hZ).2.1 (by rw [k]; exact hc.onAp)
        have hZD : SameSide p Z D := by
          rcases hZe with h | h | h
          · exact absurd (h.trans h1) hZA
          · rw [h, h2]; exact sameSide_refl hc.offDp
          · refine sameSide_of_btw_end (A := D) (D := Z) (B := A) ?_ hc.onAp hc.offDp
            rw [← h1, ← h2]; exact ElemPlane.btw_symm h
        exact not_sep_of_sameSide hZD
          (sep_symm (sep_of_sep_of_sameSide (sep_symm hYD) (hside Z hZ)))
      · -- `e = (U,A)`: the whole closed edge lies on `p`, which the hop misses
        intro hZe
        refine (hside Z hZ).2.1 (on_of_onSegment ?_ ?_ hZe)
        · rw [h1]; exact hc.onUp
        · rw [h2]; exact hc.onAp
  intro Z hZ
  exact (hres Z (onSegment_symm hZ)).elim (fun h => h ▸ hYoff) id

/-! ## 5. Spine row 28 -/

/--
**Forder X.9, from a good arrival point.**  Given a boundary-free way from `B` to a point `G`
whose open segment to the corner `A` misses the boundary and which lies in one of the two good
sectors at `A`, a way from `B` reaches `C` touching the boundary only there.
-/
theorem endTouchesBoundaryWayS8B_of_goodPoint {F : Fig P} (hF : SimpleRectilinearFig F)
    {U A C D : P} {p q : Line P} (hc : CornerData F U A D p q) (hACD : Btw A C D)
    {B G : P} (hBoff : ¬ OnBoundary F B)
    (hacc : AccessibleS8B F B G) (hGoff : ¬ OnBoundary F G)
    (hAG : ∀ Z : P, OnSegment A G Z → Z = A ∨ ¬ OnBoundary F Z)
    (hGq : ¬ On G q) (hgood : SameSide p G D ∨ Sep q G U) :
    EndTouchesBoundaryWayS8B F B C := by
  classical
  have hCq : On C q := onMid_of_btw hACD hc.onAq hc.onDq
  have hAC : A ≠ C := ne₁₂_of_btw hACD
  have hAGne : A ≠ G := fun h => hGoff (h ▸ hc.boundaryA)
  obtain ⟨n, hAn, hGn⟩ := ElemPlane.post_1 hAGne
  have hCn : ¬ On C n := by
    intro h
    exact hGq (ElemPlane.line_unique hAC hAn h hc.onAq hCq ▸ hGn)
  obtain ⟨X, hAXG, -, hempty⟩ :=
    exists_emptyTriangle_point F (A := C) (C := A) (B' := G) hAn hGn hAGne hCn
  have hXn : On X n := onMid_of_btw hAXG hAn hGn
  have hXA : X ≠ A := Ne.symm (ne₁₂_of_btw hAXG)
  have hXoff : ¬ OnBoundary F X :=
    (hAG X (Or.inr (Or.inr hAXG))).elim (fun h => absurd h hXA) id
  have hXq : ¬ On X q := by
    intro h
    exact hGq (ElemPlane.line_unique hXA hXn hAn h hc.onAq ▸ hGn)
  have hXfree : ∀ e ∈ figEdges F, ¬ SegMeetsEdge A X e := by
    rintro e he ⟨W, hW, hWe⟩
    refine (hAG W (Or.inr (Or.inr (btw_outer hW hAXG)))).elim
      (fun h => ne₁₂_of_btw hW h.symm) ?_
    exact fun h => h ⟨e, he, Or.inr (Or.inr hWe)⟩
  have hgoodX : SameSide p X D ∨ Sep q X U := by
    rcases hgood with hs | hsep
    · exact Or.inl (sameSide_trans
        (sameSide_of_btw_end (ElemPlane.btw_symm hAXG) hc.onAp hs.1) hs)
    · exact Or.inr (sep_symm (sep_of_sep_of_sameSide (sep_symm hsep)
        (sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hAXG) hc.onAq hsep.1))))
  have hres := segment_to_side_free_of_goodPoint hF hc hACD hXoff hXfree hXq hempty hgoodX
  have hGXfree : ∀ Z : P, OnSegment G X Z → ¬ OnBoundary F Z := by
    intro Z hZ
    have hZseg : OnSegment A G Z ∧ Z ≠ A := by
      rcases hZ with rfl | rfl | hb
      · exact ⟨Or.inr (Or.inl rfl), Ne.symm hAGne⟩
      · exact ⟨Or.inr (Or.inr hAXG), hXA⟩
      · have hb' : Btw G Z A :=
          btw_outer hb (ElemPlane.btw_symm hAXG)
        exact ⟨Or.inr (Or.inr (ElemPlane.btw_symm hb')), ne₂₃_of_btw hb'⟩
    exact (hAG Z hZseg.1).elim (fun h => absurd h hZseg.2) id
  have hXacc : AccessibleS8B F B X :=
    accessibleS8B_trans hacc ⟨[G, X], ⟨rfl, rfl⟩, by
      intro e he Z hZ
      have hee : e = (G, X) := by simpa using he
      subst hee
      exact hGXfree Z hZ⟩
  exact endTouchesBoundaryWayS8B_of_accessible hXacc hBoff
    (endTouchesBoundaryWayS8B_of_segment ⟨(A, D), hc.edgeOut, Or.inr (Or.inr hACD)⟩
      hXoff hres)

/-- **Spine row 28 is proved** (`AccessibleEndpointToSideS8B`, Forder X.9). -/
theorem accessibleEndpointToSideS8B : AccessibleEndpointToSideS8B P := by
  classical
  intro F B A C D hF hAD hACD hend
  -- the corner data at `A`
  have hAmem : A ∈ F := (figEdges_mem hAD).1
  obtain ⟨e₁, he₁, he₁snd⟩ := exists_edge_snd hAmem
  have hUA : (e₁.1, A) ∈ figEdges F := by rw [← he₁snd]; exact he₁
  have hDU : D ≠ e₁.1 := by
    intro h
    exact figEdges_no_reverse hF.1 hF.2.1 hAD (by rw [h]; exact hUA)
  have hncUAD : ¬ Collinear e₁.1 A D :=
    hF.2.2.1 (e₁.1, A) hUA (A, D) hAD rfl hDU
  have hAD' : A ≠ D := ne₁₃_of_btw hACD
  have hUAne : e₁.1 ≠ A := ne₁₂_of_not_collinear hncUAD
  obtain ⟨p, hUp, hAp⟩ := ElemPlane.post_1 hUAne
  obtain ⟨q, hAq, hDq⟩ := ElemPlane.post_1 hAD'
  have hc : CornerData F e₁.1 A D p q :=
    { edgeIn := hUA, edgeOut := hAD, onUp := hUp, onAp := hAp, onAq := hAq, onDq := hDq
      offDp := fun h => hncUAD ⟨p, hUp, hAp, h⟩
      offUq := fun h => hncUAD ⟨q, h, hAq, hDq⟩ }
  have hBoff : ¬ OnBoundary F B := hend.2.1
  -- the last segment of the given way
  obtain ⟨B', hacc, hB'off, hB'A, hB'seg⟩ := exists_lastSegment hend
  have hAB' : ∀ Z : P, OnSegment A B' Z → Z = A ∨ ¬ OnBoundary F Z :=
    fun Z hZ => hB'seg Z (onSegment_symm hZ)
  have hB'Ane : A ≠ B' := Ne.symm hB'A
  have hUmem : e₁.1 ∈ F := (figEdges_mem hUA).1
  have hDmem : D ∈ F := (figEdges_mem hAD).2
  have hdetour : Sep p B' D → EndTouchesBoundaryWayS8B F B C := by
    intro hsep
    obtain ⟨G, hGoff, hAG, hSep, hfree⟩ := exists_corner_detour hF hc hB'off hAB' hsep
    refine endTouchesBoundaryWayS8B_of_goodPoint hF hc hACD hBoff ?_ hGoff hAG hSep.1
      (Or.inr hSep)
    exact accessibleS8B_trans hacc ⟨[B', G], ⟨rfl, rfl⟩, by
      intro f hf Z hZ
      have hee : f = (B', G) := by simpa using hf
      subst hee
      exact hfree Z hZ⟩
  by_cases hB'q : On B' q
  · -- the last segment runs along `q`: betweenness along `q` is forced
    have hB'p : ¬ On B' p := fun h => hc.off_q_of_on_p h hB'q hB'A
    have hB'D : B' ≠ D := fun h => hB'off (h ▸ onBoundary_of_mem hDmem)
    rcases ElemPlane.btw_total hB'q hAq hDq hB'A hAD' hB'D with h | h | h
    · exact hdetour (sep_of_btw hAp hB'p hc.offDp h)
    · exact absurd (⟨(A, D), hAD, Or.inr (Or.inr h)⟩ : OnBoundary F B') hB'off
    · refine absurd (hB'seg D (Or.inr (Or.inr h))) ?_
      intro k
      exact k.elim (fun k' => hAD' k'.symm) (fun k' => k' (onBoundary_of_mem hDmem))
  · by_cases hB'p : On B' p
    · -- the last segment runs along `p`: `B'` is separated from `U` by `q`
      have hB'U : B' ≠ e₁.1 := fun h => hB'off (h ▸ onBoundary_of_mem hUmem)
      rcases ElemPlane.btw_total hB'p hAp hUp hB'A (Ne.symm hUAne) hB'U with h | h | h
      · exact endTouchesBoundaryWayS8B_of_goodPoint hF hc hACD hBoff hacc hB'off hAB' hB'q
          (Or.inr (sep_of_btw hAq hB'q hc.offUq h))
      · exact absurd (⟨(e₁.1, A), hUA, Or.inr (Or.inr (ElemPlane.btw_symm h))⟩ :
          OnBoundary F B') hB'off
      · refine absurd (hB'seg e₁.1 (Or.inr (Or.inr h))) ?_
        intro k
        exact k.elim (fun k' => hUAne k') (fun k' => k' (onBoundary_of_mem hUmem))
    · -- the generic case: the quadrant split at `A` is available
      rcases sameSide_or_sep hB'p hc.offDp with hs | hsep
      · exact endTouchesBoundaryWayS8B_of_goodPoint hF hc hACD hBoff hacc hB'off hAB' hB'q
          (Or.inl hs)
      · exact hdetour hsep

end Corner

/-! ## Audit

Guard scope, per lesson L4: every top-level declaration of this module is listed, and each
closure is inside `{propext, Classical.choice, Quot.sound}`. -/

/-- info: 'Elements.I45Research.sep_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms sep_symm

/-- info: 'Elements.I45Research.not_sep_of_sameSide' does not depend on any axioms -/
#guard_msgs in
#print axioms not_sep_of_sameSide

/-- info: 'Elements.I45Research.figEdgesAux_exists_snd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms figEdgesAux_exists_snd

/-- info: 'Elements.I45Research.not_onSegment_of_not_incident' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_onSegment_of_not_incident

/-- info: 'Elements.I45Research.CornerData.memA' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CornerData.memA

/-- info: 'Elements.I45Research.CornerData.boundaryA' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CornerData.boundaryA

/-- info: 'Elements.I45Research.CornerData.neAD' does not depend on any axioms -/
#guard_msgs in
#print axioms CornerData.neAD

/-- info: 'Elements.I45Research.CornerData.neUA' does not depend on any axioms -/
#guard_msgs in
#print axioms CornerData.neUA

/-- info: 'Elements.I45Research.CornerData.off_q_of_on_p' does not depend on any axioms -/
#guard_msgs in
#print axioms CornerData.off_q_of_on_p

/-- info: 'Elements.I45Research.exists_edge_snd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exists_edge_snd

/-- info: 'Elements.I45Research.incident_edge_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms incident_edge_eq

/-- info: 'Elements.I45Research.exists_freeStep_at_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_freeStep_at_vertex

/-- info: 'Elements.I45Research.segment_to_side_free_of_goodPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_to_side_free_of_goodPoint

/-- info: 'Elements.I45Research.exists_corner_detour' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_corner_detour

/-- info: 'Elements.I45Research.endTouchesBoundaryWayS8B_of_goodPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endTouchesBoundaryWayS8B_of_goodPoint

/-- info: 'Elements.I45Research.accessibleEndpointToSideS8B' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accessibleEndpointToSideS8B

end I45Research
end Elements
