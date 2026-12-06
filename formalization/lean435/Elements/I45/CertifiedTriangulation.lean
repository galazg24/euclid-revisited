module

public import Elements.I45.NormalizedTriangulation

@[expose] public section


/-!
# I.45 repair — the source-sound certified triangulation certificate  (WS-V7-E, spine row 43)

Workstream **WS-V7-E**, checkpoint **V7-5** (`docs/PLAN-V7.md` §4): spine row **43** of
`I45_REPAIR_THEOREM_SPINE.md` — the exact contract of
`handoff/book-i-v7-completion/CERTIFIED_TRIANGULATION_INTERFACE.md`.

## What this module is

`CertifiedTriangulation F ts` is the least recursive relation with two cases:

* a **triangle leaf**: `F = triFig t`, with `¬ Collinear t.1 t.2.1 t.2.2` and `ConvexFig`
  of the leaf; output list `[t]`;
* a **normalized split**: parent simplicity, the arc split, the S5 geometric internal
  diagonal, the two S6 `NormalizedArcChild` packages, the two recursive certificates, and
  result list exactly `ts₁ ++ ts₂`.

and the **source-only producer**

```text
∀ F : Fig P, SimpleRectilinearFig F → ∃ ts : List (P × P × P), CertifiedTriangulation F ts
```

is `exists_certifiedTriangulation` in §4.  It is **unconditional**: the caller supplies `F`
and `SimpleRectilinearFig F` and nothing else, and the theorem has no named open input.

## What this module is *not*

Per `I45_S8B_ROOT_REVISION.md` §§2–3 and `SUPERSESSION.md`, the certificate stores **no**
semantic soundness data.  There is no `StableInside`, no `StableChordInside`, no
`StableInternalSplit`, no supplied `TwoRegion`, no supplied `Dissect`, no supplied
`NormalizedInternalSplitSoundS8B`, and no supplied `Triangulation`.  The S8B source-soundness
fields are *produced by theorems* from the stored geometry, in
`Elements/I45/CertifiedSoundness.lean`.

The historical S7 skeleton (`i45-research/historical/s7/`) is provenance only: its
`StableInternalSplit` certificate field and its stored `CarrierFacing` witness are exactly
what the controlling S8B root revision removes from production planning.

## Placement note (`PLAN-V7.md` §7 decision V7-D4; root revision §6)

This module was deliberately kept to the *definition* plus consequences of the definition, so
that WS-V7-F could promote the certificate core below `Dissect` in `Elements/Axioms.lean`.

**That promotion has happened (WS-V7-F, checkpoint V7-6).**  The inductive
`CertifiedTriangulation` itself is now declared in `Elements/Axioms.lean`, in the sub-section
"The I.45 certificate core" immediately above `Dissect`, together with the whole of the
vocabulary it is written in (`ArcSplit`, `BoundaryVisible`, `ChordInside`, `VertAdj`,
`GeometricInternalDiagonal`, `arcFig`, `BoundaryEq`, `ArcEndpointNormalize`,
`NormalizedArcChild`, `triFig`, and the `OnBoundary`/`crossings`/`Inside` parity vocabulary
those need).  It keeps the namespace `Elements.I45Research` and its exact two cases; not one
field was added, removed or reordered.  What stays in this file is everything *about* the
certificate: §2 (the accepted class of a leaf), §3 (what the certificate entails), §4 (the
source-only producer, spine row 43) and §5 (audit).

This module still does **not** import `Elements/Area.lean` (hence not `Elements/Model.lean`),
which is why the triangle-convexity fact of §2 is re-derived here rather than imported from
`Elements.convexFig_triangle`.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The certificate

Declared in `Elements/Axioms.lean` since WS-V7-F — see the placement note above. -/

/-! ## §2  The accepted class of a triangle leaf

`Elements/Area.lean` proves `convexFig_triangle` already; it is re-proved here because this
module must not import `Elements/Area.lean` (see the placement note above).  The companion
`simpleRectilinearFig_triFig` is new: it is what makes `CertifiedTriangulation.simple` — every
node of the recursion, leaf or internal, is in the frozen accepted class — a theorem.
-/

omit [ElemPlane P] in
/-- The edges of a triangle, computed. -/
theorem figEdges_triFig (A B C : P) :
    figEdges ([A, B, C] : Fig P) = [(A, B), (B, C), (C, A)] := rfl

/-- Noncollinearity is invariant under cyclic rotation of the triple. -/
theorem not_collinear_rot {A B C : P} (h : ¬ Collinear A B C) : ¬ Collinear B C A :=
  fun ⟨l, hB, hC, hA⟩ => h ⟨l, hA, hB, hC⟩

/-- A noncollinear triple is a convex figure (re-derivation of `Elements.convexFig_triangle`
without the `Elements/Area.lean` import). -/
theorem convexFig_triFig [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) :
    ConvexFig ([A, B, C] : Fig P) := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear h
  have hAC : A ≠ C := ne₁₃_of_not_collinear h
  have hBC : B ≠ C := ne₁₂_of_not_collinear (not_collinear_rot h)
  refine ⟨by simp, ⟨?_, ?_, by simp, trivial⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact hBC
  · intro e he
    rw [figEdges_triFig] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨l, hAl, hBl⟩ := ElemPlane.post_1 hAB
      refine ⟨l, hAl, hBl, ?_⟩
      have hCl : ¬ On C l := fun hx => h ⟨l, hAl, hBl, hx⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hCl
    · obtain ⟨l, hBl, hCl⟩ := ElemPlane.post_1 hBC
      refine ⟨l, hBl, hCl, ?_⟩
      have hAl : ¬ On A l := fun hx => h ⟨l, hx, hBl, hCl⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hAl
    · obtain ⟨l, hCl, hAl⟩ := ElemPlane.post_1 (Ne.symm hAC)
      refine ⟨l, hCl, hAl, ?_⟩
      have hBl : ¬ On B l := fun hx => h ⟨l, hAl, hx, hCl⟩
      intro X hX Y hY hX1 hX2 hY1 hY2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hX1 | exact absurd rfl hX2
          | exact absurd rfl hY1 | exact absurd rfl hY2
          | exact sameSide_refl hBl

/-- A noncollinear triple is an **accepted simple rectilinear figure**.  Its three edges are
pairwise adjacent, so the disjointness clause is vacuous, and the three consecutive-edge
noncollinearity obligations are the three cyclic rotations of the hypothesis. -/
theorem simpleRectilinearFig_triFig [ElemDim P] {A B C : P} (h : ¬ Collinear A B C) :
    SimpleRectilinearFig ([A, B, C] : Fig P) := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear h
  have hAC : A ≠ C := ne₁₃_of_not_collinear h
  have hBC : B ≠ C := ne₁₂_of_not_collinear (not_collinear_rot h)
  refine ⟨by simp, ⟨?_, ?_, by simp, trivial⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact hBC
  · intro e he f hf hef hfe
    rw [figEdges_triFig] at he hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      first
        | exact h
        | exact not_collinear_rot h
        | exact not_collinear_rot (not_collinear_rot h)
        | exact absurd hef hAB
        | exact absurd hef.symm hAB
        | exact absurd hef hAC
        | exact absurd hef.symm hAC
        | exact absurd hef hBC
        | exact absurd hef.symm hBC
  · intro e he f hf hadj
    exfalso
    apply hadj
    rw [figEdges_triFig] at he hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      simp [EdgeAdjacent]

/-! ## §3  What the certificate entails

Exactly the list of `CERTIFIED_TRIANGULATION_INTERFACE.md`: `ts ≠ []`; every leaf noncollinear
and convex; every leaf vertex a vertex of the source parent; every node an accepted figure and
every internal node an accepted normalized child.  No fixed arity and no `n-2` leaf count is
claimed, and none is needed.
-/

namespace CertifiedTriangulation

/-- The certified triangle list is never empty. -/
theorem ne_nil {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    ts ≠ [] := by
  induction h with
  | triangle _ _ => simp
  | split _ _ _ _ _ _ _ ih₁ _ =>
      intro he
      exact ih₁ (List.append_eq_nil_iff.mp he).1

/-- Every listed leaf is a genuine triangle. -/
theorem noncollinear {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    ∀ t ∈ ts, ¬ Collinear t.1 t.2.1 t.2.2 := by
  induction h with
  | triangle hnc _ =>
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact hnc
  | split _ _ _ _ _ _ _ ih₁ ih₂ =>
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ih₁ t ht
      · exact ih₂ t ht

/-- Every listed leaf is convex — the invariant the frozen area layer consumes of a part. -/
theorem convex {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    ∀ t ∈ ts, ConvexFig (triFig t) := by
  induction h with
  | triangle _ hcv =>
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact hcv
  | split _ _ _ _ _ _ _ ih₁ ih₂ =>
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ih₁ t ht
      · exact ih₂ t ht

/-- Every leaf vertex is a vertex of the source parent: normalisation introduces no Steiner
point anywhere in the recursion. -/
theorem vertices {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    ∀ t ∈ ts, t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F := by
  induction h with
  | triangle _ _ =>
      intro t ht
      rw [List.mem_singleton.mp ht]
      simp
  | @split F G₁ G₂ A B α β ts₁ ts₂ _ _ _ hn₁ hn₂ _ _ ih₁ ih₂ =>
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨h₁, h₂, h₃⟩ := ih₁ t ht
        exact ⟨hn₁.vertices _ h₁, hn₁.vertices _ h₂, hn₁.vertices _ h₃⟩
      · obtain ⟨h₁, h₂, h₃⟩ := ih₂ t ht
        exact ⟨hn₂.vertices _ h₁, hn₂.vertices _ h₂, hn₂.vertices _ h₃⟩

/-- Every node of the recursion — the source parent included — is in the frozen accepted
class.  For an internal node this is the stored parent simplicity; for a leaf it is
`simpleRectilinearFig_triFig`. -/
theorem simple [ElemDim P] {F : Fig P} {ts : List (P × P × P)}
    (h : CertifiedTriangulation F ts) : SimpleRectilinearFig F := by
  cases h with
  | triangle hnc _ => exact simpleRectilinearFig_triFig hnc
  | split hF _ _ _ _ _ _ => exact hF

end CertifiedTriangulation

/-! ### The S6 relation, recovered

A certified triangulation is in particular a `NormalizedTriangulation` (spine row 17): the
certificate is a *strengthening* of the S6 output, adding leaf convexity and keeping the
recursion's split data explicit.  Nothing is weakened.
-/

/-- The certificate refines the S6 `NDissect` recursion. -/
theorem CertifiedTriangulation.toNDissect {F : Fig P} {ts : List (P × P × P)}
    (h : CertifiedTriangulation F ts) : NDissect F (ts.map triFig) := by
  induction h with
  | triangle hnc _ => simpa using NDissect.triangle hnc
  | split hF harc hdiag hn₁ hn₂ _ _ ih₁ ih₂ =>
      rw [List.map_append]
      exact NDissect.split hF hdiag harc hn₁ hn₂ ih₁ ih₂

/-- **The certificate entails the spine-row-17 output.** -/
theorem CertifiedTriangulation.toNormalizedTriangulation [ElemDim P] {F : Fig P}
    {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    NormalizedTriangulation F ts :=
  ⟨h.simple, h.ne_nil, h.noncollinear, h.vertices, h.toNDissect⟩

/-! ## §4  The source-only producer (spine row 43)

The induction is the row-16 induction of `Elements/I45/NormalizedTriangulation.lean`, run for
the certificate instead of for `NDissect`: strong induction on the vertex count, with the
*proved* `NormalizedArcChild.shorter` as the measure.  The only additional obligation over
row 16 is the leaf convexity, discharged by `convexFig_triFig`.
-/

/-- **Spine row 43, the induction.**  Stated with the row-10 diagonal-existence target as a
named input, exactly as row 16 is, so that the shape of the dependency stays visible. -/
theorem exists_certifiedTriangulation_aux [ElemDim P]
    (hD : GeometricInternalDiagonalExists P) :
    ∀ (n : Nat) (F : Fig P), F.length ≤ n → SimpleRectilinearFig F →
      ∃ ts : List (P × P × P), CertifiedTriangulation F ts := by
  intro n
  induction n with
  | zero =>
      intro F hlen hF
      have h3 := hF.1
      omega
  | succ n ih =>
      intro F hlen hF
      by_cases hthree : F.length = 3
      · obtain ⟨A, B, C, rfl⟩ : ∃ A B C : P, F = [A, B, C] := by
          match F, hthree with
          | [A, B, C], _ => exact ⟨A, B, C, rfl⟩
        have hnc : ¬ Collinear A B C := noncollinear_of_length_three hF rfl
        exact ⟨[(A, B, C)], CertifiedTriangulation.triangle hnc (convexFig_triFig hnc)⟩
      · have hlen4 : 4 ≤ F.length := by
          have := hF.1
          omega
        obtain ⟨A, B, hdiag⟩ := hD F hF hlen4
        obtain ⟨α, β, harc⟩ :=
          vertexArcSplitExists F A B hF.2.1 hdiag.memA hdiag.memB hdiag.ne
        obtain ⟨G₁, G₂, hn₁, hn₂⟩ := normalizedArcChildrenExists hF harc hdiag
        obtain ⟨ts₁, hc₁⟩ := ih G₁ (by have := hn₁.shorter; omega) hn₁.simple
        obtain ⟨ts₂, hc₂⟩ := ih G₂ (by have := hn₂.shorter; omega) hn₂.simple
        exact ⟨ts₁ ++ ts₂,
          CertifiedTriangulation.split hF harc hdiag hn₁ hn₂ hc₁ hc₂⟩

/-- **Spine row 43**, with the row-10 target as its single named input. -/
theorem exists_certifiedTriangulation_of_diagonal [ElemDim P]
    (hD : GeometricInternalDiagonalExists P) {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), CertifiedTriangulation F ts :=
  exists_certifiedTriangulation_aux hD F.length F (Nat.le_refl _) hF

/--
**Spine row 43 — the source-only producer, UNCONDITIONAL.**

```text
∀ F : Fig P, SimpleRectilinearFig F → ∃ ts : List (P × P × P), CertifiedTriangulation F ts
```

The caller supplies `F` and `SimpleRectilinearFig F`.  Nothing else: not `ts`, not the split
tree, not a chord, not an arc split, not a normalized child, not a `Triangulation`, not a
`Dissect`, not a `TwoRegion`, not a `StableInside`, not any soundness evidence.  Everything
else is an internal or existential output, and there is no named open hypothesis.
-/
theorem exists_certifiedTriangulation
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), CertifiedTriangulation F ts :=
  exists_certifiedTriangulation_of_diagonal geometricInternalDiagonalExists hF

/-- The spine-row-43 contract as a named `Prop`, in the exact shape
`CERTIFIED_TRIANGULATION_INTERFACE.md` writes it. -/
def CertifiedTriangulationExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ F : Fig P, SimpleRectilinearFig F →
    ∃ ts : List (P × P × P), CertifiedTriangulation F ts

/-- **Spine row 43 discharged.** -/
theorem certifiedTriangulationExists
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    CertifiedTriangulationExists P :=
  fun _ hF => exists_certifiedTriangulation hF

/-! ## §5  Audit

`#guard_msgs`-enforced axiom closures.  Every declaration below must close within
`{propext, Classical.choice, Quot.sound}` (`VALIDATION.md` §B); the guards fail the build if
that ever changes.  The last two are the row-43 producer itself.
-/

/-- info: 'Elements.I45Research.simpleRectilinearFig_triFig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simpleRectilinearFig_triFig

/-- info: 'Elements.I45Research.convexFig_triFig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convexFig_triFig

/-- info: 'Elements.I45Research.CertifiedTriangulation.ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertifiedTriangulation.ne_nil

/-- info: 'Elements.I45Research.CertifiedTriangulation.convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertifiedTriangulation.convex

/-- info: 'Elements.I45Research.CertifiedTriangulation.vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertifiedTriangulation.vertices

/-- info: 'Elements.I45Research.CertifiedTriangulation.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertifiedTriangulation.simple

/--
info: 'Elements.I45Research.CertifiedTriangulation.toNormalizedTriangulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertifiedTriangulation.toNormalizedTriangulation

/-- info: 'Elements.I45Research.exists_certifiedTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_certifiedTriangulation

/-- info: 'Elements.I45Research.certifiedTriangulationExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certifiedTriangulationExists

end I45Research
end Elements
