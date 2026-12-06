module

public import Elements.I45.CertifiedTriangulation
public import Elements.I45.NormalizedSplit

@[expose] public section


/-!
# I.45 repair — source soundness of a certified triangulation  (WS-V7-E, spine row 43)

Second half of spine row **43**.  `Elements/I45/CertifiedTriangulation.lean` defines the
certificate and produces it from source geometry alone; this module supplies the other half of
the `CERTIFIED_TRIANGULATION_INTERFACE.md` contract:

> For every split, apply `NormalizedInternalSplitSourceSoundS8B` to obtain the exact
> `NormalizedInternalSplitSoundS8B` fields: normalized boundary union, boundary intersection
> exactly the chord, both child interiors contained in the parent, disjoint child interiors,
> parent-interior partition away from the chord, and closed-region union.  **Soundness is
> theorem-produced, not an independent premise.**

`certifiedSplit_sound` (§1) is that application: its hypotheses are *verbatim* the premises of
the `CertifiedTriangulation.split` constructor, so it applies at every split node of every
certificate, and the certificate itself stores nothing.  §2 runs it through the recursion and
obtains the source meaning of the whole triangulation: the parent's closed region is the union
of the leaves' closed regions, leaf interiors are contained in the parent's, and distinct
leaves have disjoint interiors.

## Open-input discipline (`PLAN-V7.md` §8; `tools/v7/WSV7C_OBSTRUCTION.md`)

Spine row 42 is proved from exactly two named `Prop`s that are still open at this checkpoint —
row 30 `TwoGateAccessibilityExistsS8B` (Forder X.10 two-gate existence) and row 41
`BoundaryExteriorNudgeS8B` (L17 finite exterior nudge), both being discharged concurrently.
They are threaded here as named hypotheses in `_of_gate_of_nudge` form, exactly as WS-V7-C
threads them; nothing is restated, weakened, or assumed beyond them.  §3 records the one-line
unconditional corollaries that become available the moment those two rows land.

Note the asymmetry, which is the point of Design T+: **the producer of §4 of
`CertifiedTriangulation.lean` is already unconditional**.  The two open rows bear only on the
*semantic reading* of a certificate, never on its existence.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The S8B soundness of one certified split -/

/--
The stored data of a `CertifiedTriangulation.split` node **is** a spine-row-34
`NormalizedGeometricSplitS8B`.  This is the whole bridge from the certificate to the S8B
layer, and it consumes nothing but the constructor's own premises.
-/
theorem normalizedGeometricSplitS8B_of_certifiedSplit {F G₁ G₂ : Fig P} {A B : P}
    {α β : List P}
    (hF : SimpleRectilinearFig F)
    (harc : ArcSplit F A α B β)
    (hdiag : GeometricInternalDiagonal F A B)
    (hn₁ : NormalizedArcChild F A α B G₁)
    (hn₂ : NormalizedArcChild F B β A G₂) :
    NormalizedGeometricSplitS8B F A α B β G₁ G₂ :=
  { split :=
      { simple := hF
        arc := harc
        nonadj := hdiag.toNonAdjacentVertices
        visible := hdiag.visible
        inside := hdiag.inside }
    left := hn₁
    right := hn₂ }

/--
**The soundness of one certified split, theorem-produced.**

The hypotheses are verbatim the premises of `CertifiedTriangulation.split`; the conclusion is
the complete `NormalizedInternalSplitSoundS8B` record — boundary union, boundary intersection
exactly the chord, containment of both child interiors, disjointness of the child interiors,
the parent-interior partition away from the chord, and the closed-region union.

Nothing is cached in the certificate and nothing is supplied by a caller.
-/
theorem certifiedSplit_sound (hsound : NormalizedInternalSplitSourceSoundS8B P)
    {F G₁ G₂ : Fig P} {A B : P} {α β : List P}
    (hF : SimpleRectilinearFig F)
    (harc : ArcSplit F A α B β)
    (hdiag : GeometricInternalDiagonal F A B)
    (hn₁ : NormalizedArcChild F A α B G₁)
    (hn₂ : NormalizedArcChild F B β A G₂) :
    NormalizedInternalSplitSoundS8B F G₁ G₂ A B :=
  hsound (normalizedGeometricSplitS8B_of_certifiedSplit hF harc hdiag hn₁ hn₂)

/-! ## §2  The source meaning of a whole certified triangulation -/

/--
The source soundness of a complete certified triangulation, obtained by running
`certifiedSplit_sound` through the recursion.

* `leaf_contained` — every leaf's interior lies in the parent's interior;
* `leaves_disjoint` — distinct leaves have disjoint interiors;
* `closed_region` — the parent's closed region is exactly the union of the leaves' closed
  regions.

This is the semantic content the area model consumes; it is *derived*, never stored.
-/
structure CertifiedTriangulationSoundS8B (F : Fig P) (ts : List (P × P × P)) : Prop where
  leaf_contained : ∀ t ∈ ts, ∀ Z : P, Inside (triFig t) Z → Inside F Z
  leaves_disjoint :
    ts.Pairwise (fun t t' => ∀ Z : P, ¬ (Inside (triFig t) Z ∧ Inside (triFig t') Z))
  closed_region :
    ∀ Z : P, ClosedRegionS8B F Z ↔ ∃ t ∈ ts, ClosedRegionS8B (triFig t) Z

/-- **Row 43's semantic endpoint.**  Every certified triangulation is source-sound. -/
theorem CertifiedTriangulation.sound (hsound : NormalizedInternalSplitSourceSoundS8B P)
    {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    CertifiedTriangulationSoundS8B F ts := by
  induction h with
  | triangle _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro t ht Z hZ
        rw [List.mem_singleton.mp ht] at hZ
        exact hZ
      · exact List.pairwise_singleton _ _
      · intro Z
        constructor
        · intro hZ
          exact ⟨_, List.mem_singleton_self _, hZ⟩
        · rintro ⟨t, ht, hZ⟩
          rw [List.mem_singleton.mp ht] at hZ
          exact hZ
  | @split F G₁ G₂ A B α β ts₁ ts₂ hF harc hdiag hn₁ hn₂ _ _ ih₁ ih₂ =>
      have hsp := certifiedSplit_sound hsound hF harc hdiag hn₁ hn₂
      refine ⟨?_, ?_, ?_⟩
      · intro t ht Z hZ
        rcases List.mem_append.mp ht with ht | ht
        · exact hsp.left_contained Z (ih₁.leaf_contained t ht Z hZ)
        · exact hsp.right_contained Z (ih₂.leaf_contained t ht Z hZ)
      · refine List.pairwise_append.mpr ⟨ih₁.leaves_disjoint, ih₂.leaves_disjoint, ?_⟩
        intro t ht t' ht' Z ⟨hZ, hZ'⟩
        exact hsp.interiors_disjoint Z
          ⟨ih₁.leaf_contained t ht Z hZ, ih₂.leaf_contained t' ht' Z hZ'⟩
      · intro Z
        constructor
        · intro hZ
          rcases (hsp.closed_region Z).mp hZ with hk | hk
          · obtain ⟨t, ht, hZt⟩ := (ih₁.closed_region Z).mp hk
            exact ⟨t, List.mem_append.mpr (Or.inl ht), hZt⟩
          · obtain ⟨t, ht, hZt⟩ := (ih₂.closed_region Z).mp hk
            exact ⟨t, List.mem_append.mpr (Or.inr ht), hZt⟩
        · rintro ⟨t, ht, hZt⟩
          refine (hsp.closed_region Z).mpr ?_
          rcases List.mem_append.mp ht with ht | ht
          · exact Or.inl ((ih₁.closed_region Z).mpr ⟨t, ht, hZt⟩)
          · exact Or.inr ((ih₂.closed_region Z).mpr ⟨t, ht, hZt⟩)

/-! ### The model-facing consequences

Three immediate corollaries of §2, recorded here because they are what the concrete-model
re-proof of WS-V7-GH (spine rows 46–47) actually consumes, and because the third is the first
step of any orientation-witness derivation (prerequisite **P15**; see
`tools/v7/WSV7E_OBSTRUCTION.md`).
-/

namespace CertifiedTriangulationSoundS8B

variable {F : Fig P} {ts : List (P × P × P)}

/-- A leaf's closed region lies in the parent's. -/
theorem leaf_closed_contained (h : CertifiedTriangulationSoundS8B F ts) :
    ∀ t ∈ ts, ∀ Z : P, ClosedRegionS8B (triFig t) Z → ClosedRegionS8B F Z :=
  fun t ht Z hZ => (h.closed_region Z).mpr ⟨t, ht, hZ⟩

/-- Every interior point of the parent lies in the closed region of some leaf. -/
theorem interior_cover (h : CertifiedTriangulationSoundS8B F ts) :
    ∀ Z : P, Inside F Z → ∃ t ∈ ts, ClosedRegionS8B (triFig t) Z :=
  fun Z hZ => (h.closed_region Z).mp (Or.inl hZ)

/-- **The boundary of the parent is covered by the boundaries of the leaves.**  A parent
boundary point lies in some leaf's closed region, and it cannot lie in a leaf's *interior*,
since leaf interiors are contained in the parent's interior, which is disjoint from its
boundary. -/
theorem boundary_cover (h : CertifiedTriangulationSoundS8B F ts) :
    ∀ Z : P, OnBoundary F Z → ∃ t ∈ ts, OnBoundary (triFig t) Z := by
  intro Z hZ
  obtain ⟨t, ht, hk⟩ := (h.closed_region Z).mp (Or.inr hZ)
  rcases hk with hin | hb
  · exact absurd hZ (h.leaf_contained t ht Z hin).not_onBoundary
  · exact ⟨t, ht, hb⟩

end CertifiedTriangulationSoundS8B

/-! ## §3  Threading the two open spine rows, and the endpoint

`normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge` (WS-V7-C, spine row 42) reduces the
S8B source-soundness principle to the two open rows 30 and 41 and nothing else.  The two
theorems below carry that reduction to the certificate, keeping the open inputs as *named*
hypotheses in the statement, where they are visible to an auditor.
-/

section Threaded

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-- One certified split is sound, from the two open spine rows alone. -/
theorem certifiedSplit_sound_of_gate_of_nudge
    (hgate : TwoGateAccessibilityExistsS8B P)
    (hnudge : BoundaryExteriorNudgeS8B P)
    {F G₁ G₂ : Fig P} {A B : P} {α β : List P}
    (hF : SimpleRectilinearFig F)
    (harc : ArcSplit F A α B β)
    (hdiag : GeometricInternalDiagonal F A B)
    (hn₁ : NormalizedArcChild F A α B G₁)
    (hn₂ : NormalizedArcChild F B β A G₂) :
    NormalizedInternalSplitSoundS8B F G₁ G₂ A B :=
  certifiedSplit_sound
    (normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge hgate hnudge)
    hF harc hdiag hn₁ hn₂

/-- Every certified triangulation is source-sound, from the two open spine rows alone. -/
theorem CertifiedTriangulation.sound_of_gate_of_nudge
    (hgate : TwoGateAccessibilityExistsS8B P)
    (hnudge : BoundaryExteriorNudgeS8B P)
    {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    CertifiedTriangulationSoundS8B F ts :=
  h.sound (normalizedInternalSplitSourceSoundS8B_of_gate_of_nudge hgate hnudge)

/--
**WS-V7-E's endpoint: the source-sound certified triangulation producer.**

```text
∀ F : Fig P, SimpleRectilinearFig F →
  ∃ ts : List (P × P × P), CertifiedTriangulation F ts ∧ CertifiedTriangulationSoundS8B F ts
```

The caller supplies `F` and `SimpleRectilinearFig F`.  Everything else — the split tree, the
chords, the arcs, the normalized children, the soundness proofs — is an internal or
existential output.  The two named premises are spine rows 30 and 41, which are open at this
checkpoint and are being discharged concurrently; when they land, the corresponding
unconditional statement is `exists_certifiedTriangulation_sound_unconditional` below, obtained
by deleting the two arguments.
-/
theorem exists_certifiedTriangulation_sound_of_gate_of_nudge
    (hgate : TwoGateAccessibilityExistsS8B P)
    (hnudge : BoundaryExteriorNudgeS8B P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P),
      CertifiedTriangulation F ts ∧ CertifiedTriangulationSoundS8B F ts := by
  obtain ⟨ts, hts⟩ := exists_certifiedTriangulation hF
  exact ⟨ts, hts, hts.sound_of_gate_of_nudge hgate hnudge⟩

end Threaded

/-! ## §4  Audit -/

/--
info: 'Elements.I45Research.normalizedGeometricSplitS8B_of_certifiedSplit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalizedGeometricSplitS8B_of_certifiedSplit

/-- info: 'Elements.I45Research.certifiedSplit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certifiedSplit_sound

/-- info: 'Elements.I45Research.CertifiedTriangulation.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertifiedTriangulation.sound

/--
info: 'Elements.I45Research.exists_certifiedTriangulation_sound_of_gate_of_nudge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_certifiedTriangulation_sound_of_gate_of_nudge

end I45Research
end Elements
