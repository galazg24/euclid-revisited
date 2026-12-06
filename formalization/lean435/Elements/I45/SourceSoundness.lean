module

public import Elements.I45.ParityTransport

@[expose] public section


/-!
# I.45 repair — S8A ray parity and source-side coherence  (WS-V7-A, spine rows 18–23)

Port of `handoff/book-i-v7-completion/i45-research/supporting/s8a/I45_S8A_SourceSoundnessSpec.lean`
(§§1–3), **as corrected by** `i45-research/controlling/` — the S8B checkpoint supersedes the
S8A raw-child semantics and the cyclic path representation, so §§4–5 of the research file
(`RawSplitParityXor`, `BoundaryEqPreservesParityS8`, `PolygonalWayS8`,
`BoundaryFreePolygonalWayS8`, `OutsideAccessibilityS8`, `RawInternalSplitSoundS8`,
`ForderStraightCutSoundnessS8`) are deliberately **not** ported here: their controlling
successors are WS-V7-B/WS-V7-C material (`wayEdgesS8B`, `AccessibleS8B`,
`NormalizedSplitParityXorS8B`, `NormalizedInternalSplitSoundS8B`).

Spine rows delivered:

| row | declaration |
|---|---|
| 18 | `TwoRayFarCap`, `TwoRayFarCapExists` (**proved** in `Elements/I45/FarCap.lean`) |
| 19 | `RayTruncationAtTwoCap` — **proved** (`rayTruncationAtTwoCap`) |
| 20 | `NoncollinearGenericRayParity` — **reduced** to rows 18/19 + P05 |
| 21 | `GenericRayOffLineExists` — **proved** (`genericRayOffLineExists`) |
| 22 | `FigureRayParityInvariantS8`, `SimplePolygonRayParityCoherenceS8` — **reduced** to 20/21 |
| 23 | `inside_not_outside_of_invariant_s8`, `outside_not_inside_of_invariant_s8` — **proved** |

The net effect (`simplePolygonRayParityCoherence_of_principles` here, and
`simplePolygonRayParityCoherence_of_triangleParity` once `Elements/I45/FarCap.lean` has
discharged row 18) is that the whole S8A layer rests on exactly **one** named packaged
obligation: the S4/P05 `TriangleBoundaryParityPrinciple`.  Nothing here is an axiom, a class
field, or a hypothesis of a completed canonical theorem.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. The corrected source split: no stable-inside premise -/

/--
The source-geometric split actually constructed by S5.

Unlike S7's research `StableInternalSplit`, this certificate does not demand `¬ Outside`
pointwise as input.  S8A derives non-ambiguity from ray-parity coherence instead.
-/
structure GeometricInternalSplitS8 (F : Fig P) (A : P) (α : List P) (B : P)
    (β : List P) : Prop where
  simple : SimpleRectilinearFig F
  arc : ArcSplit F A α B β
  nonadj : NonAdjacentVertices F A B
  visible : BoundaryVisible F A B
  inside : ChordInside F A B

def GeometricInternalSplitS8.left {F : Fig P} {A B : P} {α β : List P}
    (_ : GeometricInternalSplitS8 F A α B β) : Fig P :=
  arcFig A α B

def GeometricInternalSplitS8.right {F : Fig P} {A B : P} {α β : List P}
    (_ : GeometricInternalSplitS8 F A α B β) : Fig P :=
  arcFig B β A

/-! ## 2. A common far cap for two non-collinear generic rays (row 18) -/

/--
**S8A-L1** (spine row 18).  A finite cap line beyond the polygon that meets two named forward
generic rays.

`T` and `S` are on the respective forward rays, the cap line contains both, and every polygon
vertex lies strictly on the `Z` side of the cap.
-/
structure TwoRayFarCap (F : Fig P) (Z W₁ W₂ : P) where
  line : Line P
  T : P
  S : P
  T_on : On T line
  S_on : On S line
  T_ray : OnRay Z W₁ T
  S_ray : OnRay Z W₂ S
  TS_ne : T ≠ S
  allNear : ∀ V ∈ F, SameSide line Z V

/--
**S8A-L2** (spine row 18).  Existence of the common cap in the non-collinear case, at the full
pre-I.45 Euclidean interface used by S4.

The mathematical construction (S8A checkpoint) projects the finite vertex set onto the first
ray along lines parallel to an initial transversal joining the two rays, then translates that
transversal past all projections.
-/
def TwoRayFarCapExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {Z W₁ W₂ : P},
    SimpleRectilinearFig F →
    ¬ OnBoundary F Z →
    Z ≠ W₁ → Z ≠ W₂ →
    RayGeneric F Z W₁ → RayGeneric F Z W₂ →
    ¬ Collinear Z W₁ W₂ →
    Nonempty (TwoRayFarCap F Z W₁ W₂)

/-! ### Derived geometry of a far cap -/

section CapFacts

variable [ElemDim P] {F : Fig P} {Z W₁ W₂ : P}

/-- The cap misses `Z` (the figure has a vertex, and every vertex is strictly on `Z`'s side). -/
theorem TwoRayFarCap.notOn_Z (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F) :
    ¬ On Z c.line := by
  obtain ⟨V, hV⟩ := hne
  exact (c.allNear V hV).1

theorem TwoRayFarCap.T_ne (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F) : c.T ≠ Z := by
  intro h
  have hT := c.T_on
  rw [h] at hT
  exact c.notOn_Z hne hT

theorem TwoRayFarCap.S_ne (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F) : c.S ≠ Z := by
  intro h
  have hS := c.S_on
  rw [h] at hS
  exact c.notOn_Z hne hS

/-- A ray whose forward part reaches the cap is nondegenerate. -/
theorem TwoRayFarCap.Z_ne_W₁ (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F) : Z ≠ W₁ := by
  intro h
  subst h
  rcases c.T_ray with h | h | h | h
  · exact c.T_ne hne h
  · exact c.T_ne hne h
  · exact (ElemPlane.btw_ne h).2.2 rfl
  · exact (ElemPlane.btw_ne h).1 rfl

theorem TwoRayFarCap.Z_ne_W₂ (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F) : Z ≠ W₂ := by
  intro h
  subst h
  rcases c.S_ray with h | h | h | h
  · exact c.S_ne hne h
  · exact c.S_ne hne h
  · exact (ElemPlane.btw_ne h).2.2 rfl
  · exact (ElemPlane.btw_ne h).1 rfl

/-- Truncation, pointwise: for a boundary edge, being met by the forward ray `Z→W₁` is the
same as being met by the finite segment from `Z` to the cap point `T`. -/
theorem TwoRayFarCap.rayMeets_iff_segMeets_T (c : TwoRayFarCap F Z W₁ W₂)
    {e : P × P} (he : e ∈ figEdges F) :
    RayMeetsEdge Z W₁ e ↔ SegMeetsEdge Z c.T e := by
  obtain ⟨h₁, h₂⟩ := figEdges_mem he
  have hne : ∃ V, V ∈ F := ⟨e.1, h₁⟩
  have hTZ : c.T ≠ Z := c.T_ne hne
  have hZW : Z ≠ W₁ := c.Z_ne_W₁ hne
  constructor
  · rintro ⟨X, hfwd, hXe⟩
    have hXside : SameSide c.line Z X :=
      sameSide_of_btw_of_sameSide (c.allNear _ h₁) (c.allNear _ h₂) hXe
    have hXT : X ≠ c.T := fun h => hXside.2.1 (h ▸ c.T_on)
    rcases btw_or_btw_of_onRay hZW hfwd.2 c.T_ray hfwd.1 hTZ hXT with hb | hb
    · exact ⟨X, hb, hXe⟩
    · exact absurd ⟨c.T, c.T_on, hb⟩ hXside.2.2
  · rintro ⟨X, hb, hXe⟩
    exact ⟨X, ⟨Ne.symm (ne₁₂_of_btw hb),
      onRay_of_btw_of_onRay c.T_ray hTZ (Ne.symm hZW) hb⟩, hXe⟩

theorem TwoRayFarCap.rayMeets_iff_segMeets_S (c : TwoRayFarCap F Z W₁ W₂)
    {e : P × P} (he : e ∈ figEdges F) :
    RayMeetsEdge Z W₂ e ↔ SegMeetsEdge Z c.S e := by
  obtain ⟨h₁, h₂⟩ := figEdges_mem he
  have hne : ∃ V, V ∈ F := ⟨e.1, h₁⟩
  have hSZ : c.S ≠ Z := c.S_ne hne
  have hZW : Z ≠ W₂ := c.Z_ne_W₂ hne
  constructor
  · rintro ⟨X, hfwd, hXe⟩
    have hXside : SameSide c.line Z X :=
      sameSide_of_btw_of_sameSide (c.allNear _ h₁) (c.allNear _ h₂) hXe
    have hXS : X ≠ c.S := fun h => hXside.2.1 (h ▸ c.S_on)
    rcases btw_or_btw_of_onRay hZW hfwd.2 c.S_ray hfwd.1 hSZ hXS with hb | hb
    · exact ⟨X, hb, hXe⟩
    · exact absurd ⟨c.S, c.S_on, hb⟩ hXside.2.2
  · rintro ⟨X, hb, hXe⟩
    exact ⟨X, ⟨Ne.symm (ne₁₂_of_btw hb),
      onRay_of_btw_of_onRay c.S_ray hSZ (Ne.symm hZW) hb⟩, hXe⟩

end CapFacts

/-! ## 3. Truncation at the cap (row 19) -/

/--
**S8A-L3** (spine row 19).  At a cap lying beyond the whole finite polygon, the parity of a
ray is the parity of the finite segment from its origin to the cap intersection.
-/
def RayTruncationAtTwoCap (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {Z W₁ W₂ : P} (c : TwoRayFarCap F Z W₁ W₂),
    RayGeneric F Z W₁ → RayGeneric F Z W₂ →
    crossings F Z W₁ % 2 = segCrossings F Z c.T % 2 ∧
    crossings F Z W₂ % 2 = segCrossings F Z c.S % 2

/-- **Spine row 19 is proved.**  In fact the two counts are equal, not merely equal mod 2. -/
theorem rayTruncationAtTwoCap [ElemDim P] : RayTruncationAtTwoCap P := by
  classical
  intro F Z W₁ W₂ c _ _
  constructor
  · have : crossings F Z W₁ = segCrossings F Z c.T := by
      refine List.countP_congr ?_
      intro e he
      have h := c.rayMeets_iff_segMeets_T he
      by_cases hx : RayMeetsEdge Z W₁ e
      · simp [decide_eq_true_eq, hx, h.mp hx]
      · have hy : ¬ SegMeetsEdge Z c.T e := fun k => hx (h.mpr k)
        simp [decide_eq_true_eq, hx, hy]
    rw [this]
  · have : crossings F Z W₂ = segCrossings F Z c.S := by
      refine List.countP_congr ?_
      intro e he
      have h := c.rayMeets_iff_segMeets_S he
      by_cases hx : RayMeetsEdge Z W₂ e
      · simp [decide_eq_true_eq, hx, h.mp hx]
      · have hy : ¬ SegMeetsEdge Z c.S e := fun k => hx (h.mpr k)
        simp [decide_eq_true_eq, hx, hy]
    rw [this]

/-! ## 4. Parity of two non-collinear generic rays (row 20) -/

/--
**S8A-L4** (spine row 20).  Triangle-boundary parity plus a common far cap compares two
non-collinear generic rays from the same point.
-/
def NoncollinearGenericRayParity (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {Z W₁ W₂ : P},
    SimpleRectilinearFig F →
    ¬ OnBoundary F Z →
    Z ≠ W₁ → Z ≠ W₂ →
    RayGeneric F Z W₁ → RayGeneric F Z W₂ →
    ¬ Collinear Z W₁ W₂ →
    crossings F Z W₁ % 2 = crossings F Z W₂ % 2

section Row20

variable [ElemDim P] {F : Fig P} {Z W₁ W₂ : P}

/-- The cap triangle `Z T S` is nondegenerate. -/
theorem TwoRayFarCap.not_collinear (c : TwoRayFarCap F Z W₁ W₂) (hne : ∃ V, V ∈ F)
    (hnc : ¬ Collinear Z W₁ W₂) : ¬ Collinear Z c.T c.S := by
  rintro ⟨m, hZm, hTm, hSm⟩
  exact hnc ⟨m, hZm,
    on_of_onRayFwd ⟨c.T_ne hne, c.T_ray⟩ hZm hTm,
    on_of_onRayFwd ⟨c.S_ne hne, c.S_ray⟩ hZm hSm⟩

/-- No vertex lies strictly inside the cap segment `TS`. -/
theorem TwoRayFarCap.segmentVertexGeneric_TS (c : TwoRayFarCap F Z W₁ W₂) :
    SegmentVertexGeneric F c.T c.S := by
  intro V hV hb
  exact (c.allNear V hV).2.1 (onMid_of_btw hb c.T_on c.S_on)

/-- The cap segment `TS` crosses no boundary edge at all. -/
theorem TwoRayFarCap.segCrossings_TS (c : TwoRayFarCap F Z W₁ W₂) :
    segCrossings F c.T c.S = 0 := by
  classical
  refine List.countP_eq_zero.mpr ?_
  intro e he
  simp only [decide_eq_true_eq]
  rintro ⟨X, hTXS, hXe⟩
  obtain ⟨h₁, h₂⟩ := figEdges_mem he
  have hXside : SameSide c.line Z X :=
    sameSide_of_btw_of_sameSide (c.allNear _ h₁) (c.allNear _ h₂) hXe
  exact hXside.2.1 (onMid_of_btw hTXS c.T_on c.S_on)

/-- The cap points are off the boundary. -/
theorem TwoRayFarCap.notOnBoundary_T (c : TwoRayFarCap F Z W₁ W₂) :
    ¬ OnBoundary F c.T := fun h =>
  (sameSide_of_onBoundary c.allNear h).2.1 c.T_on

theorem TwoRayFarCap.notOnBoundary_S (c : TwoRayFarCap F Z W₁ W₂) :
    ¬ OnBoundary F c.S := fun h =>
  (sameSide_of_onBoundary c.allNear h).2.1 c.S_on

/-- The cap triangle is generic for `F`. -/
theorem TwoRayFarCap.triangleVertexGeneric (c : TwoRayFarCap F Z W₁ W₂)
    (hne : ∃ V, V ∈ F) (hZbd : ¬ OnBoundary F Z)
    (hg₁ : RayGeneric F Z W₁) (hg₂ : RayGeneric F Z W₂) :
    TriangleVertexGeneric F Z c.T c.S := by
  refine ⟨?_, c.segmentVertexGeneric_TS, ?_, hZbd, c.notOnBoundary_T, c.notOnBoundary_S⟩
  · intro V hV hb
    exact hg₁ V hV ⟨Ne.symm (ne₁₂_of_btw hb),
      onRay_of_btw_of_onRay c.T_ray (c.T_ne hne) (Ne.symm (c.Z_ne_W₁ hne)) hb⟩
  · intro V hV hb
    exact hg₂ V hV ⟨ne₂₃_of_btw hb,
      onRay_of_btw_of_onRay c.S_ray (c.S_ne hne) (Ne.symm (c.Z_ne_W₂ hne))
        (ElemPlane.btw_symm hb)⟩

end Row20

/-- **Spine row 20 is reduced to row 18 and P05.**  Given the far cap (row 18) and the S4
triangle-boundary parity principle (P05), two non-collinear generic rays at one off-boundary
point of an accepted simple polygon have equal crossing parity. -/
theorem noncollinearGenericRayParity_of_principles [ElemDim P]
    (hcap : TwoRayFarCapExists P) (htri : TriangleBoundaryParityPrinciple P) :
    NoncollinearGenericRayParity P := by
  intro F Z W₁ W₂ hF hZbd hZW₁ hZW₂ hg₁ hg₂ hnc
  obtain ⟨c⟩ := hcap hF hZbd hZW₁ hZW₂ hg₁ hg₂ hnc
  have hne : ∃ V, V ∈ F := exists_mem_of_simple hF
  obtain ⟨htrunc₁, htrunc₂⟩ := rayTruncationAtTwoCap (P := P) c hg₁ hg₂
  have hparity :=
    htri F Z c.T c.S hF (c.not_collinear hne hnc)
      (c.triangleVertexGeneric hne hZbd hg₁ hg₂)
  rw [c.segCrossings_TS, segCrossings_symm F c.S Z] at hparity
  omega

/-! ## 5. A generic ray off one further line (row 21) -/

/--
**S8A-L5** (spine row 21).  Finite general position with one additional forbidden line: from
an off-boundary point choose a generic ray not lying on a named line through the point.
-/
def GenericRayOffLineExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {Z : P} {l : Line P},
    SimpleRectilinearFig F → ¬ OnBoundary F Z → On Z l →
    ∃ W : P, Z ≠ W ∧ RayGeneric F Z W ∧ ¬ On W l

/-- **Spine row 21 is proved** — by the re-derived R2A finite-avoidance engine
(`Elements/I45/GeneralPosition.lean`).  Neither simplicity nor the off-boundary hypothesis is
needed. -/
theorem genericRayOffLineExists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    GenericRayOffLineExists P :=
  fun _ _ hZl => exists_genericRay_off_line _ hZl

/-! ## 6. Global ray-parity coherence (row 22) -/

/--
**S8A-L6** (spine row 22).  The global ray-parity invariant for one accepted simple polygon
at the I.45 interface.
-/
def FigureRayParityInvariantS8 (F : Fig P) : Prop :=
  ∀ {Z W W' : P},
    ¬ OnBoundary F Z →
    Z ≠ W → Z ≠ W' →
    RayGeneric F Z W → RayGeneric F Z W' →
    crossings F Z W % 2 = crossings F Z W' % 2

def SimplePolygonRayParityCoherenceS8 (P : Type u) [ElemPlane P] : Prop :=
  ∀ F : Fig P, SimpleRectilinearFig F → FigureRayParityInvariantS8 F

/-- **Spine row 22 is reduced to rows 20 and 21.**  The collinear case is handled by a third
generic ray off the common line. -/
theorem simplePolygonRayParityCoherence_of_noncollinear [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hnc : NoncollinearGenericRayParity P) : SimplePolygonRayParityCoherenceS8 P := by
  intro F hF Z W W' hZbd hZW hZW' hg hg'
  by_cases hcol : Collinear Z W W'
  · obtain ⟨m, hZm, hWm, hW'm⟩ := hcol
    obtain ⟨W'', hZW'', hg'', hW''m⟩ :=
      genericRayOffLineExists (P := P) hF hZbd hZm
    have h₁ : ¬ Collinear Z W W'' := by
      rintro ⟨k, hZk, hWk, hW''k⟩
      exact hW''m (ElemPlane.line_unique hZW hZk hWk hZm hWm ▸ hW''k)
    have h₂ : ¬ Collinear Z W' W'' := by
      rintro ⟨k, hZk, hW'k, hW''k⟩
      exact hW''m (ElemPlane.line_unique hZW' hZk hW'k hZm hW'm ▸ hW''k)
    rw [hnc hF hZbd hZW hZW'' hg hg'' h₁, hnc hF hZbd hZW' hZW'' hg' hg'' h₂]
  · exact hnc hF hZbd hZW hZW' hg hg' hcol

/-- **The S8A endpoint.**  Ray-parity coherence for every accepted simple polygon follows
from exactly two packaged obligations: the far-cap existence of spine row 18 and the S4/P05
triangle-boundary parity principle.  Everything else in rows 19–22 is proved above. -/
theorem simplePolygonRayParityCoherence_of_principles [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hcap : TwoRayFarCapExists P) (htri : TriangleBoundaryParityPrinciple P) :
    SimplePolygonRayParityCoherenceS8 P :=
  simplePolygonRayParityCoherence_of_noncollinear
    (noncollinearGenericRayParity_of_principles hcap htri)

/-! ## 7. Stable aspect is a theorem consequence, not a split premise (row 23) -/

/--
If all generic rays at `Z` have the same parity, an odd witness excludes an even witness.
This is the proposition-level content that replaces S7's input-side `StableInside`.
-/
theorem inside_not_outside_of_invariant_s8 {F : Fig P} {Z : P}
    (hinv : FigureRayParityInvariantS8 F) (hin : Inside F Z) : ¬ Outside F Z := by
  intro hout
  obtain ⟨hZ, W, hZW, hgen, hodd⟩ := hin
  obtain ⟨hZ', W', hZW', hgen', heven⟩ := hout
  have hp := hinv hZ hZW hZW' hgen hgen'
  rw [hodd, heven] at hp
  exact absurd hp (by decide)

theorem outside_not_inside_of_invariant_s8 {F : Fig P} {Z : P}
    (hinv : FigureRayParityInvariantS8 F) (hout : Outside F Z) : ¬ Inside F Z :=
  fun hin => inside_not_outside_of_invariant_s8 hinv hin hout

/--
`StableInside` is defined **theorem-side only**.  Per `SUPERSESSION.md` it must never appear
as caller data, as a constructor premise, or as a hypothesis of the canonical I.45; it exists
solely so that `stableInside_of_invariant_s8` can record what parity coherence buys.
-/
def StableInside (F : Fig P) (Z : P) : Prop := Inside F Z ∧ ¬ Outside F Z

theorem stableInside_of_invariant_s8 {F : Fig P} {Z : P}
    (hinv : FigureRayParityInvariantS8 F) (hin : Inside F Z) : StableInside F Z :=
  ⟨hin, inside_not_outside_of_invariant_s8 hinv hin⟩

/-- Under coherence, `Inside`/`Outside` are exclusive for every accepted simple polygon —
the ray-independent output that WS-V7-B consumes. -/
theorem inside_not_outside_of_coherence {F : Fig P}
    (hcoh : SimplePolygonRayParityCoherenceS8 P) (hF : SimpleRectilinearFig F) {Z : P}
    (hin : Inside F Z) : ¬ Outside F Z :=
  inside_not_outside_of_invariant_s8 (hcoh F hF) hin

theorem outside_not_inside_of_coherence {F : Fig P}
    (hcoh : SimplePolygonRayParityCoherenceS8 P) (hF : SimpleRectilinearFig F) {Z : P}
    (hout : Outside F Z) : ¬ Inside F Z :=
  outside_not_inside_of_invariant_s8 (hcoh F hF) hout

end I45Research
end Elements
