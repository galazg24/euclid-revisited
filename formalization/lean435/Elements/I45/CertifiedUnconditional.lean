module

public import Elements.I45.CertifiedSoundness
public import Elements.I45.ForderSpine

@[expose] public section


/-!
# I.45 repair — unconditional certified-triangulation soundness  (WS-V7-E closure)

`CertifiedSoundness.lean` §3 threads spine rows 30 and 41 as named hypotheses and records
that, the moment those rows land, the unconditional corollaries are obtained by deleting the
two arguments.  Rows 30 and 41 are now theorems (`ForderSpine.lean`, `NudgeEngine.lean`), so
this module states exactly those corollaries — one line each, as the record prescribes.
Nothing else: no new mathematics, no restatement.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

section Unconditional

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]

/-- Every certified triangulation is source-sound — **unconditional**. -/
theorem CertifiedTriangulation.sound_unconditional
    {F : Fig P} {ts : List (P × P × P)} (h : CertifiedTriangulation F ts) :
    CertifiedTriangulationSoundS8B F ts :=
  h.sound normalizedInternalSplitSourceSoundS8B

/-- **The source-sound certified triangulation producer — unconditional.**  The caller
supplies `F` and `SimpleRectilinearFig F`; everything else is theorem-produced. -/
theorem exists_certifiedTriangulation_sound_unconditional
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P),
      CertifiedTriangulation F ts ∧ CertifiedTriangulationSoundS8B F ts := by
  obtain ⟨ts, hts⟩ := exists_certifiedTriangulation hF
  exact ⟨ts, hts, hts.sound_unconditional⟩

end Unconditional

/-! ## Audit -/

/--
info: 'Elements.I45Research.CertifiedTriangulation.sound_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertifiedTriangulation.sound_unconditional

/--
info: 'Elements.I45Research.exists_certifiedTriangulation_sound_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_certifiedTriangulation_sound_unconditional

end I45Research
end Elements
