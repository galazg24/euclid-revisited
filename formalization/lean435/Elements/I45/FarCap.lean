module

public import Elements.I45.SourceSoundness

@[expose] public section


/-!
# I.45 repair — the two-ray far cap  (WS-V7-A, spine row 18)

Lean discharge of `TwoRayFarCapExists` (`I45_S8A_SourceSoundnessSpec.lean` S8A-L2,
spine row 18).  The construction is the one named in the S8A checkpoint: project the finite
vertex set onto the first ray along lines parallel to the transversal `W₁W₂` joining the two
rays, then translate that transversal past every projection.

Order of business:

1. `ParFoot` / `exists_parFoot` — the parallel projection of an arbitrary point of the plane
   onto a named axis, along the family of lines parallel to a named transversal;
2. `exists_rayCeiling` — dual of S2's `exists_rayFloor_s2`: a point of a forward ray beyond
   every member of a finite list;
3. `twoRayFarCapExists` — the cap itself.

Like S2 this consumes `[ElemParallel P]`, through I.30/I.31.  No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. Parallel projection onto an axis -/

/-- `V` projected onto `axis` along the line through `V` parallel to (or equal to) the
transversal `c₀`. -/
structure ParFoot (c₀ axis : Line P) (V : P) where
  par : Line P
  foot : P
  V_on : On V par
  parOrEq : par = c₀ ∨ Parallel par c₀
  foot_par : On foot par
  foot_axis : On foot axis

/-- Every point of the plane has such a projection, provided the axis is distinct from the
transversal and actually meets it. -/
theorem exists_parFoot [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {c₀ axis : Line P} {M : P} (hne : axis ≠ c₀) (hMa : On M axis) (hMc : On M c₀) (V : P) :
    Nonempty (ParFoot c₀ axis V) := by
  classical
  obtain ⟨par, hVpar, hpar⟩ : ∃ g : Line P, On V g ∧ (g = c₀ ∨ Parallel g c₀) := by
    by_cases hV : On V c₀
    · exact ⟨c₀, hV, Or.inl rfl⟩
    · obtain ⟨g, hVg, hgc⟩ := prop_I_31 (P := P) hV
      exact ⟨g, hVg, Or.inr hgc⟩
  have hmeet : ¬ Parallel c₀ axis := fun h => h.2 ⟨M, hMc, hMa⟩
  have hpar_ne : par ≠ axis := by
    intro h
    subst h
    rcases hpar with h | h
    · exact hne h
    · exact hmeet (parallel_symm h)
  have hnp : ¬ Parallel par axis := by
    intro hp
    rcases hpar with h | h
    · exact hmeet (h ▸ hp)
    · rcases prop_I_30 (parallel_symm h) (parallel_symm hp) with he | hp'
      · exact hne he.symm
      · exact hmeet hp'
  obtain ⟨E, hEpar, hEaxis⟩ := lines_meet_of_not_parallel hpar_ne hnp
  exact ⟨⟨par, E, hVpar, hpar, hEpar, hEaxis⟩⟩

/-- Fix one projection for each point. -/
noncomputable def chosenParFoot [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {c₀ axis : Line P} {M : P} (hne : axis ≠ c₀) (hMa : On M axis) (hMc : On M c₀) (V : P) :
    ParFoot c₀ axis V :=
  Classical.choice (exists_parFoot hne hMa hMc V)

/-! ## 2. A point of a forward ray beyond finitely many points -/

/-- `E` is not strictly beyond `T` as seen from `Z`. -/
def Before (Z T E : P) : Prop := E ≠ T ∧ ¬ Btw Z T E

theorem before_mono [ElemDim P] {Z T T' E : P} (h : Before Z T E) (hTT' : Btw Z T T') :
    Before Z T' E := by
  refine ⟨?_, ?_⟩
  · intro hE
    exact h.2 (hE ▸ hTT')
  · intro hb
    exact h.2 (btw_outer hTT' hb)

/-- **Dual of `exists_rayFloor_s2`.**  On any forward ray there is a point beyond every
member of a given finite list. -/
theorem exists_rayCeiling [ElemDim P] {Z W : P} (hZW : Z ≠ W) :
    ∀ (L : List P), ∃ T : P, OnRay Z W T ∧ T ≠ Z ∧ ∀ E ∈ L, Before Z T E := by
  intro L
  induction L with
  | nil => exact ⟨W, onRay_self Z W, Ne.symm hZW, by intro E hE; simp at hE⟩
  | cons E t ih =>
      obtain ⟨T, hTray, hTZ, hTt⟩ := ih
      by_cases hEZ : E = Z
      · refine ⟨T, hTray, hTZ, ?_⟩
        intro H hH
        rcases List.mem_cons.mp hH with rfl | hHt
        · exact ⟨fun h => hTZ (hEZ ▸ h.symm), fun hb => (ElemPlane.btw_ne hb).2.2 hEZ.symm⟩
        · exact hTt H hHt
      · by_cases hBE : Before Z T E
        · refine ⟨T, hTray, hTZ, ?_⟩
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hHt
          · exact hBE
          · exact hTt H hHt
        · obtain ⟨T', hZET'⟩ :=
            ElemPlane.btw_extend (show Z ≠ E from fun h => hEZ h.symm)
          have hTT' : Btw Z T T' := by
            by_cases hET : E = T
            · exact hET ▸ hZET'
            · have hbte : Btw Z T E := by
                by_contra hb
                exact hBE ⟨hET, hb⟩
              exact btw_outer hbte hZET'
          have hT'ray : OnRay Z W T' :=
            onRay_trans (Ne.symm hTZ) (onRay_swap hTray hTZ) (onRay_of_btw hTT')
              (Ne.symm hZW)
          refine ⟨T', hT'ray, Ne.symm (ne₁₃_of_btw hTT'), ?_⟩
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hHt
          · exact ⟨ne₂₃_of_btw hZET', not_btw_acb hZET'⟩
          · exact before_mono (hTt H hHt) hTT'

/-! ## 3. Spine row 18 -/

/-- **Spine row 18 is proved.**  Two non-collinear generic forward rays from an off-boundary
point of an accepted simple polygon admit a common far cap. -/
theorem twoRayFarCapExists [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    TwoRayFarCapExists P := by
  classical
  intro F Z W₁ W₂ _ _ hZW₁ hZW₂ _ _ hnc
  -- the transversal `c₀ = W₁W₂` and the two ray axes
  have hW₁W₂ : W₁ ≠ W₂ := by
    rintro rfl
    obtain ⟨m, hZm, hWm⟩ := ElemPlane.post_1 hZW₁
    exact hnc ⟨m, hZm, hWm, hWm⟩
  obtain ⟨c₀, hW₁c, hW₂c⟩ := ElemPlane.post_1 hW₁W₂
  obtain ⟨axis₁, hZa₁, hW₁a₁⟩ := ElemPlane.post_1 hZW₁
  obtain ⟨axis₂, hZa₂, hW₂a₂⟩ := ElemPlane.post_1 hZW₂
  have hZc : ¬ On Z c₀ := fun h => hnc ⟨c₀, h, hW₁c, hW₂c⟩
  have ha₁c : axis₁ ≠ c₀ := fun h => hZc (h ▸ hZa₁)
  have ha₂c : axis₂ ≠ c₀ := fun h => hZc (h ▸ hZa₂)
  -- `axis₁` meets `c₀` only at `W₁`
  have hmeet₁ : ∀ X : P, On X axis₁ → On X c₀ → X = W₁ := by
    intro X hXa hXc
    by_contra hne
    exact ha₁c (ElemPlane.line_unique hne hXa hW₁a₁ hXc hW₁c)
  have hmeet₂ : ∀ X : P, On X axis₂ → On X c₀ → X = W₂ := by
    intro X hXa hXc
    by_contra hne
    exact ha₂c (ElemPlane.line_unique hne hXa hW₂a₂ hXc hW₂c)
  -- project every point onto `axis₁`
  let proj : (V : P) → ParFoot c₀ axis₁ V :=
    fun V => chosenParFoot ha₁c hW₁a₁ hW₁c V
  -- a point of the forward ray `Z→W₁` beyond every projection foot and beyond `W₁`
  obtain ⟨T, hTray, hTZ, hTbeyond⟩ :=
    exists_rayCeiling (P := P) hZW₁ (F.map (fun V => (proj V).foot) ++ [W₁])
  have hTfeet : ∀ V ∈ F, Before Z T (proj V).foot := by
    intro V hV
    exact hTbeyond _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨V, hV, rfl⟩)))
  have hTW₁ : Before Z T W₁ := hTbeyond _ (List.mem_append.mpr (Or.inr (by simp)))
  have hTa₁ : On T axis₁ := on_of_onRay hTray hZW₁ hZa₁ hW₁a₁
  have hTc : ¬ On T c₀ := fun h => hTW₁.1 (hmeet₁ T hTa₁ h).symm
  -- the cap: the parallel to `c₀` through `T`
  obtain ⟨cap, hTcap, hcapc⟩ := prop_I_31 (P := P) hTc
  have hcapa₁ : cap ≠ axis₁ := by
    intro h
    exact hcapc.2 ⟨W₁, h ▸ hW₁a₁, hW₁c⟩
  have hcapmeet₁ : ∀ X : P, On X cap → On X axis₁ → X = T := by
    intro X hXcap hXa
    by_contra hne
    exact hcapa₁ (ElemPlane.line_unique hne hXcap hTcap hXa hTa₁)
  have hZcap : ¬ On Z cap := fun h => hTZ (hcapmeet₁ Z h hZa₁).symm
  -- every vertex is strictly on `Z`'s side of the cap
  have hall : ∀ V ∈ F, SameSide cap Z V := by
    intro V hV
    have hBefore := hTfeet V hV
    have hEcap : ¬ On (proj V).foot cap := fun h =>
      hBefore.1 (hcapmeet₁ _ h (proj V).foot_axis)
    have hZE : SameSide cap Z (proj V).foot := by
      refine ⟨hZcap, hEcap, ?_⟩
      rintro ⟨X, hXcap, hXb⟩
      have hXa : On X axis₁ := onMid_of_btw hXb hZa₁ (proj V).foot_axis
      exact hBefore.2 (hcapmeet₁ X hXcap hXa ▸ hXb)
    have hparcap : cap ≠ (proj V).par := by
      intro h
      exact hBefore.1 (hcapmeet₁ _ (h ▸ (proj V).foot_par) (proj V).foot_axis)
    have hpar : Parallel cap (proj V).par := by
      rcases (proj V).parOrEq with h | h
      · rw [h]; exact hcapc
      · rcases prop_I_30 hcapc h with he | hp
        · exact absurd he hparcap
        · exact hp
    have hVE : SameSide cap V (proj V).foot :=
      sameSide_of_parallel hpar (proj V).V_on (proj V).foot_par
    exact sameSide_trans hZE (sameSide_symm hVE)
  -- the cap meets the second axis, and does so on the forward ray `Z→W₂`
  have hW₁T : Btw Z W₁ T := by
    rcases btw_or_btw_of_onRay hZW₁ (onRay_self Z W₁) hTray (Ne.symm hZW₁) hTZ
        hTW₁.1 with hb | hb
    · exact hb
    · exact absurd hb hTW₁.2
  have hSepZT : Sep c₀ Z T := sep_of_btw hW₁c hZc hTc hW₁T
  have hcapa₂ : cap ≠ axis₂ := by
    intro h
    exact hcapc.2 ⟨W₂, h ▸ hW₂a₂, hW₂c⟩
  have hnpa₂ : ¬ Parallel cap axis₂ := by
    intro hp
    rcases prop_I_30 (parallel_symm hcapc) (parallel_symm hp) with he | hp'
    · exact hZc (he ▸ hZa₂)
    · exact hp'.2 ⟨W₂, hW₂c, hW₂a₂⟩
  obtain ⟨S, hScap, hSa₂⟩ := lines_meet_of_not_parallel hcapa₂ hnpa₂
  have hSc : ¬ On S c₀ := fun h => hcapc.2 ⟨S, hScap, h⟩
  have hTS_c₀ : SameSide c₀ T S := sameSide_of_parallel (parallel_symm hcapc) hTcap hScap
  have hSepZS : Sep c₀ Z S := sep_of_sep_of_sameSide hSepZT hTS_c₀
  obtain ⟨X, hXc, hZXS⟩ := hSepZS.2.2
  have hXW₂ : X = W₂ := hmeet₂ X (onMid_of_btw hZXS hZa₂ hSa₂) hXc
  have hSray : OnRay Z W₂ S := onRay_of_btw (hXW₂ ▸ hZXS)
  -- the two cap points are distinct
  have hTSne : T ≠ S := by
    intro h
    have hSa₁ : On S axis₁ := h ▸ hTa₁
    have ha₁a₂ : axis₁ ≠ axis₂ := by
      intro he
      exact hnc ⟨axis₁, hZa₁, hW₁a₁, he ▸ hW₂a₂⟩
    have hSZ : S = Z := by
      by_contra hne
      exact ha₁a₂ (ElemPlane.line_unique hne hSa₁ hZa₁ hSa₂ hZa₂)
    exact hZcap (hSZ ▸ hScap)
  exact ⟨⟨cap, T, S, hTcap, hScap, hTray, hSray, hTSne, hall⟩⟩

/-! ## 4. The S8A endpoint with row 18 discharged -/

/-- With spine row 18 now proved, S8A ray-parity coherence rests on the single packaged
obligation P05 `TriangleBoundaryParityPrinciple`. -/
theorem simplePolygonRayParityCoherence_of_triangleParity [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P] (htri : TriangleBoundaryParityPrinciple P) :
    SimplePolygonRayParityCoherenceS8 P :=
  simplePolygonRayParityCoherence_of_principles twoRayFarCapExists htri

/-- Likewise for spine row 20. -/
theorem noncollinearGenericRayParity_of_triangleParity [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P] (htri : TriangleBoundaryParityPrinciple P) :
    NoncollinearGenericRayParity P :=
  noncollinearGenericRayParity_of_principles twoRayFarCapExists htri

end I45Research
end Elements
