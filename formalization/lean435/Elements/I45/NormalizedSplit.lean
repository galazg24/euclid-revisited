module

public import Elements.I45.SplitEdges
public import Elements.I45.TriangleParityProof

@[expose] public section


/-!
# I.45 repair — S8B normalized one-cut source soundness, L11–L18  (WS-V7-C, spine rows 34–42)

Port of `handoff/book-i-v7-completion/i45-research/controlling/I45_S8B_SourceSoundnessSpec.lean`
§§4–5 per `docs/PLAN-V7.md` §3; the mathematics is `S8B_SOURCE_SOUNDNESS_CHECKPOINT.md`
§§6–11.

| row | declaration | status |
|---|---|---|
| 34 | `NormalizedGeometricSplitS8B`, `ClosedRegionS8B` | definitions |
| 35 | `NormalizedBoundaryUnionS8B` (L11) | **proved** |
| 36 | `NormalizedBoundaryIntersectionS8B` (L12) | **proved** |
| 37 | `CommonGenericRayForSplitS8B` (L13) | **proved** |
| 38 | `NormalizedSplitParityXorS8B` (L14) | **proved** |
| 39 | `CommonExteriorPointForSplitS8B` (L15) | **proved** |
| 40 | `ParentOutsideChildrenOutsideS8B` (L16) | **proved** from L11/L15 + row 33 |
| 41 | `BoundaryExteriorNudgeS8B` (L17) | named `Prop`, threaded |
| 42 | `NormalizedInternalSplitSoundS8B` / `…SourceSoundS8B` (L18) | **proved** |

## Supersession barrier

Per `SUPERSESSION.md` and `PLAN-V7.md` §3.4 the **raw** arc children carry no semantic
statement here at all: they occur only inside the L14 crossing bookkeeping
(`rawSplitParityXor`), and every `Inside`/`Outside`/boundary claim below is made about the
**accepted S6 normalized** children `G`, `H`.

## Open-input discipline

The delivered chain takes exactly **two** named hypotheses, both `Prop`s of the spine itself,
never axioms and never ambient assumptions:

* `TwoGateAccessibilityExistsS8B` — spine row 30 (Forder X.10), open in WS-V7-B;
* `BoundaryExteriorNudgeS8B` — spine row 41 (L17) itself; see
  `tools/v7/WSV7C_OBSTRUCTION.md`.

The third, `SegmentTriangleCrossingParity` (the WS-V7-A/S4 obligation behind spine row 22),
has since been **proved** in `Elements/I45/TriangleParityProof.lean`.  The `_of_principles`
theorems that thread it are retained verbatim — the open-input discipline keeps the
dependency visible — and each is paired with an unconditional corollary
(`…_of_gate`, `…_of_gate_of_nudge`) that discharges it via `segmentTriangleCrossingParity`.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §0  Points of a finite edge list -/

/-- `Z` lies on one of the closed edges of the finite edge list `c`. -/
def OnEdges (c : List (P × P)) (Z : P) : Prop := ∃ e ∈ c, OnSegment e.1 e.2 Z

theorem onBoundary_iff_onEdges (F : Fig P) (Z : P) :
    OnBoundary F Z ↔ OnEdges (figEdges F) Z := Iff.rfl

theorem onEdges_append {c d : List (P × P)} {Z : P} :
    OnEdges (c ++ d) Z ↔ OnEdges c Z ∨ OnEdges d Z := by
  constructor
  · rintro ⟨e, he, hZ⟩
    rcases List.mem_append.1 he with h | h
    · exact Or.inl ⟨e, h, hZ⟩
    · exact Or.inr ⟨e, h, hZ⟩
  · rintro (⟨e, he, hZ⟩ | ⟨e, he, hZ⟩)
    · exact ⟨e, List.mem_append_left _ he, hZ⟩
    · exact ⟨e, List.mem_append_right _ he, hZ⟩

theorem onEdges_singleton {U V Z : P} : OnEdges [(U, V)] Z ↔ OnSegment U V Z := by
  constructor
  · rintro ⟨e, he, hZ⟩
    rw [List.mem_singleton] at he
    subst he; exact hZ
  · intro h; exact ⟨(U, V), by simp, h⟩

theorem onBoundary_arcFig (X : P) (γ : List P) (Y Z : P) :
    OnBoundary (arcFig X γ Y) Z ↔ OnEdges (arcChain X γ Y) Z ∨ OnSegment Y X Z := by
  rw [onBoundary_iff_onEdges, figEdges_arcFig, onEdges_append, onEdges_singleton]

theorem onBoundary_arcSplitList (A : P) (α : List P) (B : P) (β : List P) (Z : P) :
    OnBoundary (A :: α ++ B :: β) Z ↔
      OnEdges (arcChain A α B) Z ∨ OnEdges (arcChain B β A) Z := by
  rw [onBoundary_iff_onEdges,
    show (A :: α ++ B :: β : Fig P) = A :: α ++ B :: β from rfl,
    figEdges_arcSplitList, onEdges_append]

/-! ## §1  Spine row 34 — the split with two accepted normalized children -/

/--
**Spine row 34.**  A geometric internal split of `F` at the chord `AB` together with the two
**accepted S6 normalized** children `G`, `H` of its two raw arcs.
-/
structure NormalizedGeometricSplitS8B (F : Fig P) (A : P) (α : List P) (B : P) (β : List P)
    (G H : Fig P) : Prop where
  split : GeometricInternalSplitS8 F A α B β
  left : NormalizedArcChild F A α B G
  right : NormalizedArcChild F B β A H

/-- **Spine row 34.**  The closed region of a figure: interior together with boundary. -/
def ClosedRegionS8B (F : Fig P) (Z : P) : Prop := Inside F Z ∨ OnBoundary F Z

namespace NormalizedGeometricSplitS8B

variable {F : Fig P} {A B : P} {α β : List P} {G H : Fig P}

theorem rot (h : NormalizedGeometricSplitS8B F A α B β G H) :
    Rot F (A :: α ++ B :: β) := h.split.arc

theorem rot_inv (h : NormalizedGeometricSplitS8B F A α B β G H) :
    Rot (A :: α ++ B :: β) F := by
  obtain ⟨p, s, h₁, h₂⟩ := h.rot
  exact ⟨s, p, h₂, h₁⟩

theorem allDistinct (h : NormalizedGeometricSplitS8B F A α B β G H) :
    AllDistinct (A :: α ++ B :: β) :=
  allDistinct_rot h.rot h.split.simple.2.1

theorem mem_left (h : NormalizedGeometricSplitS8B F A α B β G H)
    {x : P} (hx : x ∈ arcFig A α B) : x ∈ F := by
  refine mem_of_rot h.rot ?_
  rcases List.mem_append.1 hx with k | k
  · exact List.mem_append_left _ k
  · rw [List.mem_singleton] at k
    exact List.mem_append_right _ (by rw [k]; exact List.mem_cons_self ..)

theorem mem_right (h : NormalizedGeometricSplitS8B F A α B β G H)
    {x : P} (hx : x ∈ arcFig B β A) : x ∈ F := by
  refine mem_of_rot h.rot ?_
  rcases List.mem_append.1 hx with k | k
  · exact List.mem_append_right _ k
  · rw [List.mem_singleton] at k
    exact List.mem_append_left _ (by rw [k]; exact List.mem_cons_self ..)

theorem memA (h : NormalizedGeometricSplitS8B F A α B β G H) : A ∈ F :=
  h.split.nonadj.memA

theorem memB (h : NormalizedGeometricSplitS8B F A α B β G H) : B ∈ F :=
  h.split.nonadj.memB

theorem mem_figEdges_left (h : NormalizedGeometricSplitS8B F A α B β G H)
    {e : P × P} (he : e ∈ arcChain A α B) : e ∈ figEdges F := by
  refine mem_figEdges_rot h.rot_inv ?_
  rw [figEdges_arcSplitList]
  exact List.mem_append_left _ he

theorem mem_figEdges_right (h : NormalizedGeometricSplitS8B F A α B β G H)
    {e : P × P} (he : e ∈ arcChain B β A) : e ∈ figEdges F := by
  refine mem_figEdges_rot h.rot_inv ?_
  rw [figEdges_arcSplitList]
  exact List.mem_append_right _ he

end NormalizedGeometricSplitS8B

/-! ## §2  Spine row 35 — L11, the boundary union -/

/-- **S8B-L11** (spine row 35). -/
def NormalizedBoundaryUnionS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    ∀ Z : P,
      (OnBoundary G Z ∨ OnBoundary H Z) ↔
      (OnBoundary F Z ∨ OnSegment A B Z)

/-- The raw form of L11: the two raw arc children contribute the whole parent boundary and
the chord. -/
theorem rawBoundaryUnion {F : Fig P} {A B : P} {α β : List P}
    (harc : ArcSplit F A α B β) (Z : P) :
    (OnBoundary (arcFig A α B) Z ∨ OnBoundary (arcFig B β A) Z) ↔
    (OnBoundary F Z ∨ OnSegment A B Z) := by
  rw [onBoundary_arcFig, onBoundary_arcFig, onBoundary_rot harc Z,
    onBoundary_arcSplitList A α B β Z]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (onSegment_symm h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **Spine row 35 is proved.** -/
theorem normalizedBoundaryUnionS8B : NormalizedBoundaryUnionS8B P := by
  intro F A B α β G H hsp Z
  rw [← (hsp.left.boundary Z), ← (hsp.right.boundary Z)]
  exact rawBoundaryUnion hsp.split.arc Z

/-! ## §3  Spine row 36 — L12, the boundary intersection -/

/-- **S8B-L12** (spine row 36). -/
def NormalizedBoundaryIntersectionS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    ∀ Z : P,
      (OnBoundary G Z ∧ OnBoundary H Z) ↔ OnSegment A B Z

/-- Two closed segments meeting at a noncollinear corner meet only at that corner. -/
theorem eq_of_onSegment_corner {U V T Z : P} (hUV : U ≠ V) (hVT : V ≠ T)
    (hnc : ¬ Collinear U V T) (h₁ : OnSegment U V Z) (h₂ : OnSegment V T Z) : Z = V := by
  obtain ⟨l, hUl, hVl⟩ := ElemPlane.post_1 hUV
  obtain ⟨m, hVm, hTm⟩ := ElemPlane.post_1 hVT
  have hZl : On Z l := by
    rcases h₁ with rfl | rfl | hb
    · exact hUl
    · exact hVl
    · exact onMid_of_btw hb hUl hVl
  have hZm : On Z m := by
    rcases h₂ with rfl | rfl | hb
    · exact hVm
    · exact hTm
    · exact onMid_of_btw hb hVm hTm
  by_contra hZV
  have : l = m := ElemPlane.line_unique hZV hZl hVl hZm hVm
  exact hnc ⟨l, hUl, hVl, this ▸ hTm⟩

/-- The raw form of L12.  The two parent arcs meet only at the two chord endpoints (parent
simplicity), and the open chord misses the parent boundary (`BoundaryVisible`), so the common
boundary of the two raw children is exactly the closed chord. -/
theorem rawBoundaryIntersection {F : Fig P} {A B : P} {α β : List P} {G H : Fig P}
    (hsp : NormalizedGeometricSplitS8B F A α B β G H) (Z : P) :
    (OnBoundary (arcFig A α B) Z ∧ OnBoundary (arcFig B β A) Z) ↔ OnSegment A B Z := by
  have hF := hsp.split.simple
  have hd : AllDistinct F := hF.2.1
  have hlen : 2 ≤ F.length := by have := hF.1; omega
  constructor
  · rw [onBoundary_arcFig, onBoundary_arcFig]
    rintro ⟨h₁, h₂⟩
    rcases h₁ with ⟨e, he, hZe⟩ | hch
    · rcases h₂ with ⟨f, hf, hZf⟩ | hch
      · have heF : e ∈ figEdges F := hsp.mem_figEdges_left he
        have hfF : f ∈ figEdges F := hsp.mem_figEdges_right hf
        have hene : e.1 ≠ e.2 := figEdges_ne_i45 hlen hd heF
        have hLα := mem_arcList_of_mem_arcChain he
        have hLβ := mem_arcList_of_mem_arcChain hf
        have hboth : ∀ x : P, x ∈ A :: α ++ [B] → x ∈ B :: β ++ [A] → x = A ∨ x = B :=
          fun x hx hy => eq_of_mem_both_arcs hsp.allDistinct hx hy
        -- if both endpoints of `e` lie on the other arc too, `e` *is* the chord
        have key : e.1 ∈ B :: β ++ [A] → e.2 ∈ B :: β ++ [A] → OnSegment A B Z := by
          intro k₁ k₂
          rcases hboth _ hLα.1 k₁ with h | h <;> rcases hboth _ hLα.2 k₂ with h' | h'
          · exact absurd (h.trans h'.symm) hene
          · rw [h, h'] at hZe; exact hZe
          · rw [h, h'] at hZe; exact onSegment_symm hZe
          · exact absurd (h.trans h'.symm) hene
        by_cases hadj : EdgeAdjacent e f
        · have hfne : f.1 ≠ f.2 := figEdges_ne_i45 hlen hd hfF
          rcases hadj with h | h | h | h
          · -- same first endpoint: the successor is unique, so `e` and `f` coincide
            have h2 : e.2 = f.2 :=
              figEdges_succ_unique hd (a := e.1) (b := e.2) (c := f.2) heF
                (by rw [h]; exact hfF)
            exact key (by rw [h]; exact hLβ.1) (by rw [h2]; exact hLβ.2)
          · -- `e.1 = f.2`
            by_cases h' : e.2 = f.1
            · exact key (by rw [h]; exact hLβ.2) (by rw [h']; exact hLβ.1)
            · have hnc : ¬ Collinear f.1 f.2 e.2 := hF.2.2.1 f hfF e heF h.symm h'
              have hZ : Z = f.2 :=
                eq_of_onSegment_corner hfne (fun k => hene (h.trans k)) hnc hZf
                  (by rw [← h]; exact hZe)
              have hmem : e.1 ∈ B :: β ++ [A] := by rw [h]; exact hLβ.2
              have hZ' : Z = e.1 := by rw [hZ, ← h]
              rcases hboth _ hLα.1 hmem with k | k
              · rw [hZ', k]; exact Or.inl rfl
              · rw [hZ', k]; exact Or.inr (Or.inl rfl)
          · -- `e.2 = f.1`
            by_cases h' : f.2 = e.1
            · exact key (by rw [← h']; exact hLβ.2) (by rw [h]; exact hLβ.1)
            · have hnc : ¬ Collinear e.1 e.2 f.2 := hF.2.2.1 e heF f hfF h h'
              have hZ : Z = e.2 :=
                eq_of_onSegment_corner hene (fun k => hfne (h.symm.trans k)) hnc hZe
                  (by rw [h]; exact hZf)
              have hmem : e.2 ∈ B :: β ++ [A] := by rw [h]; exact hLβ.1
              rcases hboth _ hLα.2 hmem with k | k
              · rw [hZ, k]; exact Or.inl rfl
              · rw [hZ, k]; exact Or.inr (Or.inl rfl)
          · -- same second endpoint: the predecessor is unique
            have h1 : e.1 = f.1 :=
              figEdges_pred_unique hd (a := e.1) (b := f.1) (c := e.2) heF
                (by rw [h]; exact hfF)
            exact key (by rw [h1]; exact hLβ.1) (by rw [h]; exact hLβ.2)
        · exact absurd hZf (hF.2.2.2 e heF f hfF hadj Z hZe)
      · exact hch
    · exact onSegment_symm hch
  · intro hZ
    rw [onBoundary_arcFig, onBoundary_arcFig]
    exact ⟨Or.inr (onSegment_symm hZ), Or.inr hZ⟩

/-- **Spine row 36 is proved.** -/
theorem normalizedBoundaryIntersectionS8B : NormalizedBoundaryIntersectionS8B P := by
  intro F A B α β G H hsp Z
  rw [← (hsp.left.boundary Z), ← (hsp.right.boundary Z)]
  exact rawBoundaryIntersection hsp Z


/-! ## §4  Spine row 37 — L13, one ray generic for all five figures -/

/-- **S8B-L13** (spine row 37). -/
def CommonGenericRayForSplitS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B Z : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    ¬ OnBoundary F Z →
    ¬ OnBoundary G Z →
    ¬ OnBoundary H Z →
    ∃ W : P, Z ≠ W ∧
      RayGeneric F Z W ∧
      RayGeneric (arcFig A α B) Z W ∧
      RayGeneric (arcFig B β A) Z W ∧
      RayGeneric G Z W ∧ RayGeneric H Z W

theorem rayGeneric_mono {F K : Fig P} {Z W : P} (hsub : ∀ x ∈ K, x ∈ F)
    (h : RayGeneric F Z W) : RayGeneric K Z W :=
  fun V hV => h V (hsub V hV)

/--
**Spine row 37 is proved.**  S6 introduces no vertex the parent does not already have and
the raw arcs are sublists of the parent's rotation, so one ray generic for the *parent* is
generic for all five figures at once; the finite-avoidance engine is WS-V7-A's
`exists_genericRay`.
-/
theorem commonGenericRayForSplitS8B [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    CommonGenericRayForSplitS8B P := by
  intro F A B Z α β G H hsp _ _ _
  obtain ⟨W, hZW, hgen⟩ := exists_genericRay (P := P) F Z
  exact ⟨W, hZW, hgen,
    rayGeneric_mono (fun _ hx => hsp.mem_left hx) hgen,
    rayGeneric_mono (fun _ hx => hsp.mem_right hx) hgen,
    rayGeneric_mono (fun x hx => hsp.left.vertices x hx) hgen,
    rayGeneric_mono (fun x hx => hsp.right.vertices x hx) hgen⟩

/-! ## §5  Spine row 38 — L14, the parity XOR

The raw arcs are used **only** here, and only for crossing bookkeeping: every parent edge
occurs once across the two raw children and the chord occurs twice, so the doubled chord
cancels mod 2.  The two raw parities are then transported to the accepted normalized
children by the exact four-case endpoint geometry of spine row 12 — no `BoundaryEq`-to-parity
principle is needed, because each normalization step merely fuses two consecutive collinear
edges whose common vertex the generic ray misses.
-/

/--
A point strictly between two points of the ray's own line, neither of which is on the forward
ray, cannot itself be on the forward ray.
-/
theorem not_onRayFwd_btw_of_offRay [ElemDim P] {Z W U V X : P} {m : Line P}
    (hZm : On Z m) (hWm : On W m) (hZW : Z ≠ W)
    (hUm : On U m) (hVm : On V m)
    (hU : ¬ OnRayFwd Z W U) (hV : ¬ OnRayFwd Z W V)
    (hb : Btw U X V) (hX : OnRayFwd Z W X) : False := by
  have hXm : On X m := on_of_onRay hX.2 hZW hZm hWm
  have fwd : ∀ Y : P, Y ≠ Z → OnRay Z X Y → OnRayFwd Z W Y := fun Y hYZ hY =>
    ⟨hYZ, onRay_trans (Ne.symm hX.1) (onRay_swap hX.2 hX.1) hY (Ne.symm hZW)⟩
  have hUZ : U ≠ Z := by
    rintro rfl
    exact hV (fwd V (Ne.symm (ne₁₃_of_btw hb)) (onRay_of_btw hb))
  have hVZ : V ≠ Z := by
    rintro rfl
    exact hU (fwd U (ne₁₃_of_btw hb) (onRay_of_btw (ElemPlane.btw_symm hb)))
  have step : ∀ Y : P, On Y m → Y ≠ Z → ¬ OnRayFwd Z W Y → Btw Y Z X := by
    intro Y hYm hYZ hYfwd
    rcases ElemPlane.btw_total hYm hZm hXm hYZ (Ne.symm hX.1)
      (fun h => hYfwd (h ▸ hX)) with hb' | hb' | hb'
    · exact hb'
    · exact absurd (fwd Y hYZ (onRay_of_btw_mid hb')) hYfwd
    · exact absurd (fwd Y hYZ (onRay_of_btw (ElemPlane.btw_symm hb'))) hYfwd
  have hUZX : Btw U Z X := step U hUm hUZ hU
  have hVZX : Btw V Z X := step V hVm hVZ hV
  exact ElemPlane.btw_asymm (btw_inner hUZX hb) (ElemPlane.btw_symm hVZX)

/--
**Edge collapse.**  If `V` lies strictly between `U` and `T` and the forward ray `Z→W` misses
all three, then the ray meets the closed edge `UT` in the interior exactly when it meets
exactly one of `UV`, `VT`.
-/
theorem edgeInd_collapse [ElemDim P] {Z W U V T : P} (hZW : Z ≠ W) (hb : Btw U V T)
    (hU : ¬ OnRayFwd Z W U) (hV : ¬ OnRayFwd Z W V) (hT : ¬ OnRayFwd Z W T) :
    edgeInd Z W U T = edgeInd Z W U V + edgeInd Z W V T := by
  classical
  obtain ⟨l, hUl, hVl, hTl⟩ := ElemPlane.btw_collinear hb
  obtain ⟨m, hZm, hWm⟩ := ElemPlane.post_1 hZW
  have hUV : U ≠ V := ne₁₂_of_btw hb
  have hVT : V ≠ T := ne₂₃_of_btw hb
  have hUT : U ≠ T := ne₁₃_of_btw hb
  -- the ray meets `UT` exactly when it meets one of the two pieces
  have hiff : RayMeetsEdge Z W (U, T) ↔
      (RayMeetsEdge Z W (U, V) ∨ RayMeetsEdge Z W (V, T)) := by
    constructor
    · rintro ⟨X, hX, hUXT⟩
      have hXV : X ≠ V := fun h => hV (h ▸ hX)
      have hXl : On X l := onMid_of_btw hUXT hUl hTl
      rcases ElemPlane.btw_total hUl hXl hVl (ne₁₂_of_btw hUXT) hXV hUV with h | h | h
      · exact Or.inl ⟨X, hX, h⟩
      · exact absurd (btw_of_onRay_extend h (onRay_of_btw hb) (Ne.symm hUT))
          (ElemPlane.btw_asymm hUXT)
      · exact Or.inr ⟨X, hX, btw_inner h hUXT⟩
    · rintro (⟨X, hX, hUXV⟩ | ⟨X, hX, hVXT⟩)
      · have hTX : T ≠ X := fun h => hT (by rw [h]; exact hX)
        exact ⟨X, hX, btw_of_onRay_extend hUXV (onRay_of_btw (btw_inner hUXV hb)) hTX⟩
      · have hb' : Btw T V U := ElemPlane.btw_symm hb
        have hTXV : Btw T X V := ElemPlane.btw_symm hVXT
        have hUX : U ≠ X := fun h => hU (by rw [h]; exact hX)
        exact ⟨X, hX, ElemPlane.btw_symm
          (btw_of_onRay_extend hTXV (onRay_of_btw (btw_inner hTXV hb')) hUX)⟩
  -- and it cannot meet both pieces
  have hnot : ¬ (RayMeetsEdge Z W (U, V) ∧ RayMeetsEdge Z W (V, T)) := by
    rintro ⟨⟨X₁, hX₁, hUX₁V⟩, ⟨X₂, hX₂, hVX₂T⟩⟩
    by_cases h : X₁ = X₂
    · subst h
      exact ElemPlane.btw_asymm (btw_inner hUX₁V hb) hVX₂T
    · have hX₁l : On X₁ l := onMid_of_btw hUX₁V hUl hVl
      have hX₂l : On X₂ l := onMid_of_btw hVX₂T hVl hTl
      have hX₁m : On X₁ m := on_of_onRay hX₁.2 hZW hZm hWm
      have hX₂m : On X₂ m := on_of_onRay hX₂.2 hZW hZm hWm
      have hlm : l = m := ElemPlane.line_unique h hX₁l hX₂l hX₁m hX₂m
      exact not_onRayFwd_btw_of_offRay hZm hWm hZW (hlm ▸ hUl) (hlm ▸ hVl) hU hV hUX₁V hX₁
  by_cases h₁ : RayMeetsEdge Z W (U, V)
  · have h₂ : ¬ RayMeetsEdge Z W (V, T) := fun k => hnot ⟨h₁, k⟩
    have h₀ : RayMeetsEdge Z W (U, T) := hiff.2 (Or.inl h₁)
    simp [edgeInd, edgeCrossings, h₀, h₁, h₂]
  · by_cases h₂ : RayMeetsEdge Z W (V, T)
    · have h₀ : RayMeetsEdge Z W (U, T) := hiff.2 (Or.inr h₂)
      simp [edgeInd, edgeCrossings, h₀, h₁, h₂]
    · have h₀ : ¬ RayMeetsEdge Z W (U, T) := by
        intro k
        rcases hiff.1 k with k' | k'
        · exact h₁ k'
        · exact h₂ k'
      simp [edgeInd, edgeCrossings, h₀, h₁, h₂]



/-- The raw arc children count every parent edge once and the chord twice. -/
theorem rawSplitParityXor {F : Fig P} {A B : P} {α β : List P}
    (harc : ArcSplit F A α B β) (Z W : P) :
    crossings F Z W % 2 =
      ((crossings (arcFig A α B) Z W + crossings (arcFig B β A) Z W) % 2) := by
  have hF : crossings F Z W
      = edgeCrossings (arcChain A α B) Z W + edgeCrossings (arcChain B β A) Z W := by
    rw [crossings_rot harc, crossings_eq_edgeCrossings, figEdges_arcSplitList,
      edgeCrossings_append]
  have hL : crossings (arcFig A α B) Z W
      = edgeCrossings (arcChain A α B) Z W + edgeInd Z W B A := by
    rw [crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append]; rfl
  have hR : crossings (arcFig B β A) Z W
      = edgeCrossings (arcChain B β A) Z W + edgeInd Z W A B := by
    rw [crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append]; rfl
  have hsym : edgeInd Z W B A = edgeInd Z W A B := edgeInd_symm Z W B A
  omega

/--
**Endpoint normalization does not change any ray-crossing count.**  Each of the four spine
row-12 geometries fuses consecutive collinear boundary edges at a chord endpoint that the
generic ray misses, so `edgeInd_collapse` applies verbatim.
-/
theorem crossings_normalize [ElemDim P] {A B : P} {α : List P} {G : Fig P} {Z W : P}
    (hZW : Z ≠ W) (hnorm : ArcEndpointNormalize A B α G)
    (hoff : ∀ V ∈ arcFig A α B, ¬ OnRayFwd Z W V) :
    crossings G Z W = crossings (arcFig A α B) Z W := by
  have hA : ¬ OnRayFwd Z W A := hoff A (by simp [arcFig])
  have hB : ¬ OnRayFwd Z W B := hoff B (by simp [arcFig])
  cases hnorm with
  | keep => rfl
  | @dropStart C γ hα hbt =>
      subst hα
      have hC : ¬ OnRayFwd Z W C := hoff C (by simp [arcFig])
      have hcol : edgeInd Z W B C = edgeInd Z W B A + edgeInd Z W A C :=
        edgeInd_collapse hZW hbt hB hA hC
      have hG : crossings ((C :: γ) ++ [B] : Fig P) Z W
          = edgeCrossings (arcChain C γ B) Z W + edgeInd Z W B C := by
        rw [show ((C :: γ) ++ [B] : Fig P) = arcFig C γ B from rfl,
          crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append]
        rfl
      have hRaw : crossings (arcFig A (C :: γ) B) Z W
          = edgeInd Z W A C + edgeCrossings (arcChain C γ B) Z W + edgeInd Z W B A := by
        rw [crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append,
          arcChain_cons, edgeCrossings_cons]
        rfl
      rw [hG, hRaw]
      omega
  | @dropEnd γ D hα hbt =>
      subst hα
      have hD : ¬ OnRayFwd Z W D :=
        hoff D (List.mem_append_left _
          (List.mem_cons_of_mem A (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      have hcol : edgeInd Z W D A = edgeInd Z W D B + edgeInd Z W B A :=
        edgeInd_collapse hZW (ElemPlane.btw_symm hbt) hD hB hA
      have hG : crossings ((A :: γ) ++ [D] : Fig P) Z W
          = edgeCrossings (arcChain A γ D) Z W + edgeInd Z W D A := by
        rw [show ((A :: γ) ++ [D] : Fig P) = arcFig A γ D from rfl,
          crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append]
        rfl
      have hRaw : crossings (arcFig A (γ ++ [D]) B) Z W
          = edgeCrossings (arcChain A γ D) Z W + edgeInd Z W D B + edgeInd Z W B A := by
        rw [crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append,
          arcChain_concat, edgeCrossings_append]
        rfl
      rw [hG, hRaw]
      omega
  | @dropBoth C D γ δ h₁ h₂ hbtC hbtD =>
      subst h₁
      have hC : ¬ OnRayFwd Z W C := hoff C (by simp [arcFig])
      have hDmem : D ∈ (C :: γ : List P) := by
        rw [h₂]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      have hD : ¬ OnRayFwd Z W D :=
        hoff D (List.mem_append_left _ (List.mem_cons_of_mem A hDmem))
      have hDA : D ≠ A := fun h => (ne₁₃_of_btw hbtD) h.symm
      have hDAC : Btw D A C :=
        ElemPlane.btw_symm (btw_of_onRay_extend (ElemPlane.btw_symm hbtC)
          (onRay_of_btw hbtD) hDA)
      have hcol₁ : edgeInd Z W D A = edgeInd Z W D B + edgeInd Z W B A :=
        edgeInd_collapse hZW (ElemPlane.btw_symm hbtD) hD hB hA
      have hcol₂ : edgeInd Z W D C = edgeInd Z W D A + edgeInd Z W A C :=
        edgeInd_collapse hZW hDAC hD hA hC
      have hlast : figLast C γ = D := figLast_eq_of_concat h₂
      have hG : crossings (C :: γ : Fig P) Z W
          = edgeCrossings (wayEdgesS8B (C :: γ)) Z W + edgeInd Z W D C := by
        rw [crossings_eq_edgeCrossings, figEdges_cons_eq, edgeCrossings_append, hlast]
        rfl
      have hRaw : crossings (arcFig A (C :: γ) B) Z W
          = edgeInd Z W A C
            + (edgeCrossings (wayEdgesS8B (C :: γ)) Z W + edgeInd Z W D B)
            + edgeInd Z W B A := by
        rw [crossings_eq_edgeCrossings, figEdges_arcFig, edgeCrossings_append,
          arcChain_cons, edgeCrossings_cons, arcChain, edgeCrossings_append, hlast]
        rfl
      rw [hG, hRaw]
      omega

/-- **S8B-L14** (spine row 38). -/
def NormalizedSplitParityXorS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B Z W : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    Z ≠ W →
    RayGeneric F Z W →
    RayGeneric (arcFig A α B) Z W →
    RayGeneric (arcFig B β A) Z W →
    RayGeneric G Z W → RayGeneric H Z W →
    crossings F Z W % 2 =
      ((crossings G Z W + crossings H Z W) % 2)

/-- **Spine row 38 is proved.** -/
theorem normalizedSplitParityXorS8B [ElemDim P] : NormalizedSplitParityXorS8B P := by
  intro F A B Z W α β G H hsp hZW hgF _ _ _ _
  have hoffL : ∀ V ∈ arcFig A α B, ¬ OnRayFwd Z W V :=
    fun V hV => hgF V (hsp.mem_left hV)
  have hoffR : ∀ V ∈ arcFig B β A, ¬ OnRayFwd Z W V :=
    fun V hV => hgF V (hsp.mem_right hV)
  rw [crossings_normalize hZW hsp.left.normalize hoffL,
    crossings_normalize hZW hsp.right.normalize hoffR]
  exact rawSplitParityXor hsp.split.arc Z W



/-! ## §6  Spine row 39 — L15, a common exterior point -/

/-- **S8B-L15** (spine row 39). -/
def CommonExteriorPointForSplitS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    ∃ O : P, Outside F O ∧ Outside G O ∧ Outside H O

section FarPoint

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

omit [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P]
  [ElemAngles P] in
/-- A point of a line strictly beyond every vertex of `K` is outside `K`: the ray along that
line meets no boundary edge at all. -/
theorem outside_of_far {K : Fig P} {cap : Line P} {X O W : P}
    (hall : ∀ V ∈ K, SameSide cap X V) (hO : On O cap) (hW : On W cap) (hOW : O ≠ W) :
    Outside K O := by
  classical
  have hbd : ¬ OnBoundary K O := fun h => (sameSide_of_onBoundary hall h).2.1 hO
  have hgen : RayGeneric K O W := fun V hV hfwd =>
    (hall V hV).2.1 (on_of_onRay hfwd.2 hOW hO hW)
  refine ⟨hbd, W, hOW, hgen, ?_⟩
  have hzero : crossings K O W = 0 := by
    refine List.countP_eq_zero.mpr ?_
    intro e he
    simp only [decide_eq_true_eq]
    rintro ⟨Q, hQfwd, hQe⟩
    have hQb : OnBoundary K Q := ⟨e, he, Or.inr (Or.inr hQe)⟩
    exact (sameSide_of_onBoundary hall hQb).2.1 (on_of_onRay hQfwd.2 hOW hO hW)
  rw [hzero]

/--
**Spine row 39 is proved.**  S6 introduces no new vertex, so one S4-style far line beyond
every parent vertex is beyond every vertex of both normalized children as well; the ray along
that line has zero crossings for all three figures.
-/
theorem commonExteriorPointForSplitS8B [ElemParallel P] :
    CommonExteriorPointForSplitS8B P := by
  intro F A B α β G H hsp
  obtain ⟨X, hX⟩ := exists_mem_of_simple hsp.split.simple
  obtain ⟨c₀, hXc⟩ := exists_line_through (P := P) X
  obtain ⟨cap, _, hall⟩ := exists_farParallel (P := P) F hXc
  obtain ⟨O, W, hOW, hO, hW⟩ := ElemPlane.line_two_points (P := P) cap
  exact ⟨O, outside_of_far hall hO hW hOW,
    outside_of_far (fun V hV => hall V (hsp.left.vertices V hV)) hO hW hOW,
    outside_of_far (fun V hV => hall V (hsp.right.vertices V hV)) hO hW hOW⟩

end FarPoint

/-! ## §7  Spine row 40 — L16, no leakage -/

/-- A closed subsegment of a closed segment. -/
theorem onSegment_trans [ElemDim P] {U V X Y : P}
    (hX : OnSegment U V X) (hY : OnSegment U X Y) : OnSegment U V Y := by
  rcases hX with rfl | rfl | hbX
  · rcases hY with rfl | rfl | hbY
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact absurd rfl (ne₁₃_of_btw hbY)
  · exact hY
  · rcases hY with rfl | rfl | hbY
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hbX)
    · exact Or.inr (Or.inr (btw_outer hbY hbX))

section Leakage

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- Every point of a boundary-free way starting outside `F` is itself outside `F`. -/
theorem way_points_outside (hseg : SegmentParityTransportS8B P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∀ (w : List P) {O : P}, w.head? = some O → Outside F O →
      (∀ e ∈ wayEdgesS8B w, ∀ Y : P, OnSegment e.1 e.2 Y → ¬ OnBoundary F Y) →
      ∀ e ∈ wayEdgesS8B w, ∀ Y : P, OnSegment e.1 e.2 Y → Outside F Y
  | [], _, hh, _, _ => by simp [List.head?] at hh
  | [_], _, _, _, _ => by intro e he; simp at he
  | a :: b :: t, O, hh, hO, hfree => by
      have ha : a = O := by simpa [List.head?] using hh
      subst ha
      have hab : ∀ Y : P, OnSegment a b Y → ¬ OnBoundary F Y :=
        fun Y hY => hfree (a, b) (by simp) Y hY
      have hstep : ∀ Y : P, OnSegment a b Y → Outside F Y := by
        intro Y hY
        have hsub : ∀ R : P, OnSegment a Y R → ¬ OnBoundary F R :=
          fun R hR => hab R (onSegment_trans hY hR)
        exact (aspect_transport_of_segment hseg hF hsub).2.mp hO
      have hb : Outside F b := hstep b (Or.inr (Or.inl rfl))
      intro e he Y hY
      rw [wayEdgesS8B_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hstep Y hY
      · exact way_points_outside hseg hF (b :: t) rfl hb
          (fun e' he' Y' hY' => hfree e' (by simp [he']) Y' hY') e he Y hY

end Leakage

/-- **S8B-L16** (spine row 40), the no-leakage core. -/
def ParentOutsideChildrenOutsideS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B Z : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    Outside F Z →
    Outside G Z ∧ Outside H Z

/--
**Spine row 40 is proved** from L11, L15 and spine row 33.

A boundary-free parent way from the common exterior point of L15 to `Z` consists entirely of
points outside `F`; it therefore cannot meet the chord (its endpoints are parent vertices and
its open points are parent-*inside* by `ChordInside`), so by L11 it misses both child
boundaries and transports the outside aspect to `G` and `H`.
-/
theorem parentOutsideChildrenOutsideS8B_of_principles [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hgate : TwoGateAccessibilityExistsS8B P) :
    ParentOutsideChildrenOutsideS8B P := by
  intro F A B Z α β G H hsp hZ
  have hcoh : SimplePolygonRayParityCoherenceS8 P :=
    simplePolygonRayParityCoherence_of_local hloc
  have hseg : SegmentParityTransportS8B P := segmentParityTransportS8B_of_local hloc
  have hway : WayAspectTransportS8B P := wayAspectTransportS8B_of_local hloc
  have hout : OutsideAccessibilityS8B P := outsideAccessibilityS8B_of_principles hloc hgate
  obtain ⟨O, hOF, hOG, hOH⟩ := commonExteriorPointForSplitS8B hsp
  obtain ⟨w, ⟨hh, hl⟩, hfree⟩ := hout hsp.split.simple hOF hZ
  have hpts := way_points_outside hseg hsp.split.simple w hh hOF hfree
  have hchild : ∀ K : Fig P, (∀ Y : P, OnBoundary K Y →
      OnBoundary F Y ∨ OnSegment A B Y) →
      ∀ e ∈ wayEdgesS8B w, ∀ Y : P, OnSegment e.1 e.2 Y → ¬ OnBoundary K Y := by
    intro K hKun e he Y hY hKY
    rcases hKun Y hKY with h | h
    · exact hfree e he Y hY h
    · rcases h with rfl | rfl | hbtw
      · exact hfree e he Y hY (onBoundary_of_mem hsp.memA)
      · exact hfree e he Y hY (onBoundary_of_mem hsp.memB)
      · exact inside_not_outside_of_coherence hcoh hsp.split.simple
          (hsp.split.inside Y hbtw) (hpts e he Y hY)
  have hG : AccessibleS8B G O Z :=
    ⟨w, ⟨hh, hl⟩, hchild G (fun Y hY => (normalizedBoundaryUnionS8B hsp Y).1 (Or.inl hY))⟩
  have hH : AccessibleS8B H O Z :=
    ⟨w, ⟨hh, hl⟩, hchild H (fun Y hY => (normalizedBoundaryUnionS8B hsp Y).1 (Or.inr hY))⟩
  exact ⟨(hway hsp.left.simple hG).2.mp hOG, (hway hsp.right.simple hH).2.mp hOH⟩

/-! ## §8  Spine row 41 — L17, the finite exterior nudge

This is the one genuinely new piece of finite local geometry in L11–L18 (the controlling
checkpoint's §14 says so in as many words: *"Only L3–L7 and L17 contain genuinely new finite
geometry"*).  It is therefore carried as a **named `Prop`**, exactly as WS-V7-B carries rows
27–30, and threaded as a hypothesis of the row-42 assembly.  See
`tools/v7/WSV7C_OBSTRUCTION.md`.
-/

/-- **S8B-L17** (spine row 41). -/
def BoundaryExteriorNudgeS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F G : Fig P} {Z : P},
    SimpleRectilinearFig F →
    SimpleRectilinearFig G →
    OnBoundary F Z →
    ¬ OnBoundary G Z →
    ∃ Q : P, Outside F Q ∧
      ∀ R : P, OnSegment Z Q R → ¬ OnBoundary G R



/-! ## §9  Spine row 42 — L18, normalized straight-chord source soundness -/

/-- **Spine row 42.**  The source meaning of one recursive dissection step. -/
structure NormalizedInternalSplitSoundS8B (F G H : Fig P) (A B : P) : Prop where
  boundary_union :
    ∀ Z : P,
      (OnBoundary G Z ∨ OnBoundary H Z) ↔
      (OnBoundary F Z ∨ OnSegment A B Z)
  boundary_intersection :
    ∀ Z : P,
      (OnBoundary G Z ∧ OnBoundary H Z) ↔ OnSegment A B Z
  left_contained :
    ∀ Z : P, Inside G Z → Inside F Z
  right_contained :
    ∀ Z : P, Inside H Z → Inside F Z
  interior_partition :
    ∀ Z : P, Inside F Z → ¬ OnSegment A B Z →
      ((Inside G Z ∧ Outside H Z) ∨
       (Inside H Z ∧ Outside G Z))
  interiors_disjoint :
    ∀ Z : P, ¬ (Inside G Z ∧ Inside H Z)
  closed_region :
    ∀ Z : P,
      ClosedRegionS8B F Z ↔
      (ClosedRegionS8B G Z ∨ ClosedRegionS8B H Z)

/-- **S8B-L18** (spine row 42). -/
def NormalizedInternalSplitSourceSoundS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P} {α β : List P} {G H : Fig P},
    NormalizedGeometricSplitS8B F A α B β G H →
    NormalizedInternalSplitSoundS8B F G H A B

/--
**Spine row 42 is proved**, producing every field of `NormalizedInternalSplitSoundS8B`.

The chain inherits exactly three named open inputs and no others:
`SegmentTriangleCrossingParity` (WS-V7-A), `TwoGateAccessibilityExistsS8B` (spine row 30,
WS-V7-B) and `BoundaryExteriorNudgeS8B` (spine row 41).  No `StableInside`, no supplied
`TwoRegion`, no supplied accessibility, no Jordan axiom, no triangulation and no I.45 premise
occurs anywhere in the split certificate.
-/
theorem normalizedInternalSplitSourceSoundS8B_of_principles [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hgate : TwoGateAccessibilityExistsS8B P)
    (hnudge : BoundaryExteriorNudgeS8B P) :
    NormalizedInternalSplitSourceSoundS8B P := by
  intro F A B α β G H hsp
  have hcoh : SimplePolygonRayParityCoherenceS8 P :=
    simplePolygonRayParityCoherence_of_local hloc
  have hsegp : SegmentParityTransportS8B P := segmentParityTransportS8B_of_local hloc
  have hL16 : ParentOutsideChildrenOutsideS8B P :=
    parentOutsideChildrenOutsideS8B_of_principles hloc hgate
  have hFs := hsp.split.simple
  have hGs := hsp.left.simple
  have hHs := hsp.right.simple
  have hun := fun Z : P => normalizedBoundaryUnionS8B hsp Z
  have hint := fun Z : P => normalizedBoundaryIntersectionS8B hsp Z
  -- (C) child interiors are contained in the parent interior
  have contain : ∀ K : Fig P, SimpleRectilinearFig K →
      (∀ Y : P, Outside F Y → Outside K Y) →
      ∀ Z : P, Inside K Z → Inside F Z := by
    intro K hKs hleak Z hKin
    have hnotFb : ¬ OnBoundary F Z := by
      intro hFb
      obtain ⟨Q, hQout, hQfree⟩ := hnudge hFs hKs hFb hKin.1
      exact inside_not_outside_of_coherence hcoh hKs hKin
        ((aspect_transport_of_segment hsegp hKs hQfree).2.mpr (hleak Q hQout))
    obtain ⟨W, hZW, hgen⟩ := exists_genericRay (P := P) F Z
    rcases inside_or_outside_of_generic hnotFb hZW hgen with h | h
    · exact h
    · exact absurd hKin (outside_not_inside_of_coherence hcoh hKs (hleak Z h))
  have hcontG : ∀ Z : P, Inside G Z → Inside F Z :=
    contain G hGs (fun _ h => (hL16 hsp h).1)
  have hcontH : ∀ Z : P, Inside H Z → Inside F Z :=
    contain H hHs (fun _ h => (hL16 hsp h).2)
  -- (P) an interior point off the chord is interior to exactly one child
  have part : ∀ Z : P, Inside F Z → ¬ OnSegment A B Z →
      ((Inside G Z ∧ Outside H Z) ∨ (Inside H Z ∧ Outside G Z)) := by
    intro Z hFin hchord
    have hGb : ¬ OnBoundary G Z := by
      intro h
      rcases (hun Z).1 (Or.inl h) with k | k
      · exact hFin.1 k
      · exact hchord k
    have hHb : ¬ OnBoundary H Z := by
      intro h
      rcases (hun Z).1 (Or.inr h) with k | k
      · exact hFin.1 k
      · exact hchord k
    obtain ⟨W, hZW, hgF, hgL, hgR, hgG, hgH⟩ :=
      commonGenericRayForSplitS8B hsp hFin.1 hGb hHb
    have hFodd : crossings F Z W % 2 = 1 := crossings_odd_of_inside hcoh hFs hFin hZW hgF
    have hxor := normalizedSplitParityXorS8B hsp hZW hgF hgL hgR hgG hgH
    rw [hFodd] at hxor
    rcases Nat.mod_two_eq_zero_or_one (crossings G Z W) with hg | hg
    · exact Or.inr ⟨⟨hHb, W, hZW, hgH, by omega⟩, ⟨hGb, W, hZW, hgG, hg⟩⟩
    · exact Or.inl ⟨⟨hGb, W, hZW, hgG, hg⟩, ⟨hHb, W, hZW, hgH, by omega⟩⟩
  -- (D) the child interiors are disjoint
  have disj : ∀ Z : P, ¬ (Inside G Z ∧ Inside H Z) := by
    rintro Z ⟨hG, hH⟩
    have hchord : ¬ OnSegment A B Z := fun k => hG.1 ((hint Z).2 k).1
    rcases part Z (hcontG Z hG) hchord with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact inside_not_outside_of_coherence hcoh hHs hH hout
    · exact inside_not_outside_of_coherence hcoh hGs hG hout
  -- (R) the closed regions
  have chordClosed : ∀ Y : P, OnSegment A B Y → ClosedRegionS8B F Y := by
    intro Y hY
    rcases hY with rfl | rfl | hb
    · exact Or.inr (onBoundary_of_mem hsp.memA)
    · exact Or.inr (onBoundary_of_mem hsp.memB)
    · exact Or.inl (hsp.split.inside Y hb)
  refine ⟨hun, hint, hcontG, hcontH, part, disj, ?_⟩
  intro Z
  constructor
  · rintro (hin | hb)
    · by_cases hchord : OnSegment A B Z
      · exact Or.inl (Or.inr ((hint Z).2 hchord).1)
      · rcases part Z hin hchord with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
    · rcases (hun Z).2 (Or.inl hb) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl (hcontG Z h)
    · rcases (hun Z).1 (Or.inl h) with k | k
      · exact Or.inr k
      · exact chordClosed Z k
    · exact Or.inl (hcontH Z h)
    · rcases (hun Z).1 (Or.inr h) with k | k
      · exact Or.inr k
      · exact chordClosed Z k



/-! ## §10  Unconditional corollaries

`SegmentTriangleCrossingParity` is a theorem of `Elements/I45/TriangleParityProof.lean`
(WS-V7-A), so it need no longer be threaded.  The `_of_principles` forms above are kept as
they stand — they are the honest record of what each row consumes — and the two corollaries
here simply discharge that one input, leaving the row-30 and row-41 statements as the whole
open surface of the S8B normalized-split layer.
-/

section Unconditional

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-- **Spine row 40 from the row-30 statement alone.** -/
theorem parentOutsideChildrenOutsideS8B_of_gate
    (hgate : TwoGateAccessibilityExistsS8B P) : ParentOutsideChildrenOutsideS8B P :=
  parentOutsideChildrenOutsideS8B_of_principles segmentTriangleCrossingParity hgate

/--
**Spine row 42 from the two remaining spine statements alone**: the row-30 Forder X.10
two-gate existence and the row-41 finite exterior nudge.  Nothing else — no axiom, no class
field, no ambient assumption, and in particular no `StableInside`, supplied `TwoRegion`,
supplied accessibility, Jordan axiom, triangulation or I.45 premise.
-/
theorem normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge
    (hgate : TwoGateAccessibilityExistsS8B P)
    (hnudge : BoundaryExteriorNudgeS8B P) :
    NormalizedInternalSplitSourceSoundS8B P :=
  normalizedInternalSplitSourceSoundS8B_of_principles segmentTriangleCrossingParity hgate
    hnudge

end Unconditional


end I45Research
end Elements
