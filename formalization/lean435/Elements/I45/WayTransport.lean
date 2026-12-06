module

public import Elements.I45.Accessibility

@[expose] public section


/-!
# I.45 repair — S8B aspect transport along finite ways  (WS-V7-B, spine rows 31–33)

Port of `handoff/book-i-v7-completion/i45-research/controlling/I45_S8B_SourceSoundnessSpec.lean`
§3 per `PLAN-V7.md` §3; the mathematics is `S8B_SOURCE_SOUNDNESS_CHECKPOINT.md` §§3–5.

| row | declaration | status |
|---|---|---|
| 31 | `SegmentParityTransportS8B` (L8) | **proved** from the single S8A input |
| 32 | `WayAspectTransportS8B` (L9) | **proved** from row 31 |
| 33 | `SameAspectAccessibilityS8B`, `OutsideAccessibilityS8B` (L10) | **proved** from rows 25, 30, 32 |

## The L8 construction

The checkpoint (§3, "Lemma S8B-B") proves segment parity transport by putting a line beyond
all polygon vertices and closing a quadrilateral by two triangles.  The implementation below
uses the equivalent — and considerably cheaper — *single* far point: for two off-boundary
origins `X`, `Y` there is one point `T` such that

* `T` lies on a line `cap` having every vertex of `F` strictly on the near side, so each of
  the two forward rays `X→T`, `Y→T` has all its boundary crossings before `T`
  (`crossings = segCrossings`, exactly the WS-V7-A truncation lemma of spine row 19);
* both rays are generic (`T` avoids the finitely many lines `XV`, `YV`, `V ∈ F`);
* `X`, `Y`, `T` are noncollinear (`cap` is parallel to the line `XY`).

Then a single application of the S4 triangle-boundary parity principle to `X Y T`, whose side
`XY` has zero crossings by hypothesis, yields
`segCrossings F Y T ≡ segCrossings F X T (mod 2)`; S8A ray-parity coherence removes the
dependence on the initially chosen rays.  One triangle instead of two, and no diagonal in
general position to arrange.

## Open-input discipline

Every theorem of this module that has mathematical content is stated *from* the single named
S8A obligation `SegmentTriangleCrossingParity` (`Elements/I45/TriangleParity.lean`), which is
being discharged separately; row 33 additionally consumes the row-30 Forder X.10 statement
`TwoGateAccessibilityExistsS8B` as a named hypothesis.  Nothing here is an axiom, a class
field, or a hypothesis of a completed canonical theorem.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. A far line beyond a finite point list, parallel to a named line -/

/--
A line parallel to `c₀` with every member of the finite list `L` strictly on the same side as
a named point `X` of `c₀`.

This is the S4/S8A far-cap construction (`Elements/I45/FarCap.lean`) with the two rays
replaced by a single parallel direction: project every point of `L` onto a transversal axis
through `X` along parallels to `c₀`, run out along the axis past every projection, and take
the parallel to `c₀` there.
-/
theorem exists_farParallel [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (L : List P) {c₀ : Line P} {X : P} (hXc : On X c₀) :
    ∃ cap : Line P, Parallel cap c₀ ∧ ∀ V ∈ L, SameSide cap X V := by
  classical
  obtain ⟨W₀, hW₀c⟩ := exists_point_off_line (P := P) c₀
  have hXW₀ : X ≠ W₀ := fun h => hW₀c (h ▸ hXc)
  obtain ⟨axis, hXa, hW₀a⟩ := ElemPlane.post_1 hXW₀
  have haxc : axis ≠ c₀ := fun h => hW₀c (h ▸ hW₀a)
  have hmeet : ∀ Q : P, On Q axis → On Q c₀ → Q = X := by
    intro Q hQa hQc
    by_contra hne
    exact haxc (ElemPlane.line_unique hne hQa hXa hQc hXc)
  let proj : (V : P) → ParFoot c₀ axis V := fun V => chosenParFoot haxc hXa hXc V
  obtain ⟨T₀, hT₀ray, hT₀X, hT₀beyond⟩ :=
    exists_rayCeiling (P := P) hXW₀ (L.map (fun V => (proj V).foot))
  have hT₀feet : ∀ V ∈ L, Before X T₀ (proj V).foot := by
    intro V hV
    exact hT₀beyond _ (List.mem_map.mpr ⟨V, hV, rfl⟩)
  have hT₀a : On T₀ axis := on_of_onRay hT₀ray hXW₀ hXa hW₀a
  have hT₀c : ¬ On T₀ c₀ := fun h => hT₀X (hmeet T₀ hT₀a h)
  obtain ⟨cap, hT₀cap, hcapc⟩ := prop_I_31 (P := P) hT₀c
  have hcapa : cap ≠ axis := fun h => hcapc.2 ⟨X, h ▸ hXa, hXc⟩
  have hcapmeet : ∀ Q : P, On Q cap → On Q axis → Q = T₀ := by
    intro Q hQcap hQa
    by_contra hne
    exact hcapa (ElemPlane.line_unique hne hQcap hT₀cap hQa hT₀a)
  have hXcap : ¬ On X cap := fun h => hT₀X (hcapmeet X h hXa).symm
  refine ⟨cap, hcapc, ?_⟩
  intro V hV
  have hBefore := hT₀feet V hV
  have hEcap : ¬ On (proj V).foot cap := fun h =>
    hBefore.1 (hcapmeet _ h (proj V).foot_axis)
  have hXE : SameSide cap X (proj V).foot := by
    refine ⟨hXcap, hEcap, ?_⟩
    rintro ⟨Q, hQcap, hQb⟩
    have hQa : On Q axis := onMid_of_btw hQb hXa (proj V).foot_axis
    exact hBefore.2 (hcapmeet Q hQcap hQa ▸ hQb)
  have hparcap : cap ≠ (proj V).par := fun h =>
    hBefore.1 (hcapmeet _ (h ▸ (proj V).foot_par) (proj V).foot_axis)
  have hpar : Parallel cap (proj V).par := by
    rcases (proj V).parOrEq with h | h
    · rw [h]; exact hcapc
    · rcases prop_I_30 hcapc h with he | hp
      · exact absurd he hparcap
      · exact hp
  have hVE : SameSide cap V (proj V).foot :=
    sameSide_of_parallel hpar (proj V).V_on (proj V).foot_par
  exact sameSide_trans hXE (sameSide_symm hVE)

/-! ## 2. One target point, generic for two origins at once -/

/-- If a point of a line is off every "ray foot" of the finite vertex list, the forward ray
to it is generic.  (The R2A finite-avoidance argument of `exists_genericRay_off_line`, here
with the target constrained to a named line instead of the ray constrained to avoid one.) -/
theorem rayGeneric_of_not_mem_rayFeet [ElemDim P] (F : Fig P) {X : P} {g : Line P} {A T : P}
    (hXg : ¬ On X g) (hTg : On T g)
    (hT : T ∉ F.map (fun V => rayFootOn g X V A)) : RayGeneric F X T := by
  classical
  intro V hVF hfwd
  have hex : ∃ Q : P, On Q g ∧ OnRayFwd X Q V := ⟨T, hTg, hfwd⟩
  obtain ⟨hQg, hQfwd⟩ := rayFootOn_spec (dflt := A) hex
  have hVX : V ≠ X := hfwd.1
  obtain ⟨m, hXm, hVm⟩ := ElemPlane.post_1 (Ne.symm hVX)
  have hTm : On T m := on_of_onRayFwd hfwd hXm hVm
  have hQm : On (rayFootOn g X V A) m := on_of_onRayFwd hQfwd hXm hVm
  have hTQ : T = rayFootOn g X V A := by
    by_contra hne
    exact hXg (ElemPlane.line_unique hne hTg hQg hTm hQm ▸ hXm)
  exact hT (List.mem_map.mpr ⟨V, hVF, hTQ.symm⟩)

/-- A point of a named line generic for two origins simultaneously. -/
theorem exists_genericTarget_on_line [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (F : Fig P) {X Y : P} {g : Line P} (hXg : ¬ On X g) (hYg : ¬ On Y g) :
    ∃ T : P, On T g ∧ RayGeneric F X T ∧ RayGeneric F Y T := by
  classical
  obtain ⟨A, B, hAB, hAg, hBg⟩ := ElemPlane.line_two_points (P := P) g
  obtain ⟨T, hATB, hTL⟩ :=
    exists_btw_not_mem (P := P)
      (F.map (fun V => rayFootOn g X V A) ++ F.map (fun V => rayFootOn g Y V A)) hAB
  have hTg : On T g := onMid_of_btw hATB hAg hBg
  refine ⟨T, hTg, ?_, ?_⟩
  · exact rayGeneric_of_not_mem_rayFeet F hXg hTg
      (fun h => hTL (List.mem_append.mpr (Or.inl h)))
  · exact rayGeneric_of_not_mem_rayFeet F hYg hTg
      (fun h => hTL (List.mem_append.mpr (Or.inr h)))

/--
**The L8 far point.**  For two distinct points `X`, `Y` there is a line `cap` beyond the whole
finite vertex list of `F` and parallel to `XY`, and a point `T` of `cap` whose forward rays
from `X` and from `Y` are both generic for `F`.
-/
theorem exists_commonFarPoint_s8b [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (F : Fig P) {X Y : P} (hXY : X ≠ Y) :
    ∃ (cap : Line P) (T : P),
      On T cap ∧ ¬ On X cap ∧ ¬ On Y cap ∧
      (∀ V ∈ F, SameSide cap X V) ∧ (∀ V ∈ F, SameSide cap Y V) ∧
      RayGeneric F X T ∧ RayGeneric F Y T ∧ ¬ Collinear X Y T := by
  classical
  obtain ⟨c₀, hXc, hYc⟩ := ElemPlane.post_1 hXY
  obtain ⟨cap, hcapc, hnear⟩ := exists_farParallel (P := P) F hXc
  have hXcap : ¬ On X cap := fun h => hcapc.2 ⟨X, h, hXc⟩
  have hYcap : ¬ On Y cap := fun h => hcapc.2 ⟨Y, h, hYc⟩
  have hXYside : SameSide cap X Y := sameSide_of_parallel hcapc hXc hYc
  obtain ⟨T, hTcap, hgX, hgY⟩ := exists_genericTarget_on_line (P := P) F hXcap hYcap
  refine ⟨cap, T, hTcap, hXcap, hYcap, hnear, ?_, hgX, hgY, ?_⟩
  · intro V hV
    exact sameSide_trans (sameSide_symm hXYside) (hnear V hV)
  · rintro ⟨m, hXm, hYm, hTm⟩
    have : m = c₀ := ElemPlane.line_unique hXY hXm hYm hXc hYc
    exact hcapc.2 ⟨T, hTcap, this ▸ hTm⟩

/-! ## 3. Truncation at a far line, for one origin -/

/-- Spine row 19's truncation, in the form needed here: for an origin `X` with every vertex
strictly on its side of `cap` and a target `T` on `cap`, the forward ray `X→T` meets exactly
the edges that the finite segment `XT` meets. -/
theorem rayMeets_iff_segMeets_of_far [ElemDim P] {F : Fig P} {cap : Line P} {X T : P}
    (hTcap : On T cap) (hnear : ∀ V ∈ F, SameSide cap X V) (hXT : X ≠ T)
    {e : P × P} (he : e ∈ figEdges F) :
    RayMeetsEdge X T e ↔ SegMeetsEdge X T e := by
  obtain ⟨h₁, h₂⟩ := figEdges_mem he
  constructor
  · rintro ⟨Q, hfwd, hQe⟩
    have hQside : SameSide cap X Q :=
      sameSide_of_btw_of_sameSide (hnear _ h₁) (hnear _ h₂) hQe
    have hQT : Q ≠ T := fun h => hQside.2.1 (h ▸ hTcap)
    rcases btw_or_btw_of_onRay hXT hfwd.2 (onRay_self X T) hfwd.1
        (Ne.symm hXT) hQT with hb | hb
    · exact ⟨Q, hb, hQe⟩
    · exact absurd ⟨T, hTcap, hb⟩ hQside.2.2
  · rintro ⟨Q, hb, hQe⟩
    exact ⟨Q, ⟨Ne.symm (ne₁₂_of_btw hb),
      onRay_of_btw_of_onRay (onRay_self X T) (Ne.symm hXT) (Ne.symm hXT) hb⟩, hQe⟩

theorem crossings_eq_segCrossings_of_far [ElemDim P] {F : Fig P} {cap : Line P} {X T : P}
    (hTcap : On T cap) (hnear : ∀ V ∈ F, SameSide cap X V) (hXT : X ≠ T) :
    crossings F X T = segCrossings F X T := by
  classical
  refine List.countP_congr ?_
  intro e he
  have h := rayMeets_iff_segMeets_of_far hTcap hnear hXT he
  by_cases hx : RayMeetsEdge X T e
  · simp [hx, h.mp hx]
  · have hy : ¬ SegMeetsEdge X T e := fun k => hx (h.mpr k)
    simp [hx, hy]

/-! ## 4. L8 — segment parity transport (spine row 31) -/

/--
**S8B-L8** (spine row 31).  Unrestricted endpoint form of S4 local transport: a closed
boundary-free segment preserves generic-ray parity.
-/
def SegmentParityTransportS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X Y WX WY : P},
    SimpleRectilinearFig F →
    (∀ Z : P, OnSegment X Y Z → ¬ OnBoundary F Z) →
    X ≠ WX → Y ≠ WY →
    RayGeneric F X WX → RayGeneric F Y WY →
    crossings F X WX % 2 = crossings F Y WY % 2

/-- A boundary-free segment crosses no edge at all. -/
theorem segCrossings_eq_zero_of_boundaryFree {F : Fig P} {X Y : P}
    (hfree : ∀ Z : P, OnSegment X Y Z → ¬ OnBoundary F Z) : segCrossings F X Y = 0 := by
  classical
  refine List.countP_eq_zero.mpr ?_
  intro e he
  simp only [decide_eq_true_eq]
  rintro ⟨Q, hQXY, hQe⟩
  exact hfree Q (Or.inr (Or.inr hQXY)) ⟨e, he, Or.inr (Or.inr hQe)⟩

/-- **Spine row 31 is proved**, from the single named S8A obligation. -/
theorem segmentParityTransportS8B_of_local [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P) : SegmentParityTransportS8B P := by
  intro F X Y WX WY hF hfree hXWX hYWY hgX hgY
  have hcoh : SimplePolygonRayParityCoherenceS8 P :=
    simplePolygonRayParityCoherence_of_local hloc
  have htri : TriangleBoundaryParityPrinciple P :=
    triangleBoundaryParityPrinciple_of_local hloc
  have hXbd : ¬ OnBoundary F X := hfree X (Or.inl rfl)
  have hYbd : ¬ OnBoundary F Y := hfree Y (Or.inr (Or.inl rfl))
  by_cases hXY : X = Y
  · subst hXY
    exact hcoh F hF hXbd hXWX hYWY hgX hgY
  obtain ⟨cap, T, hTcap, hXcap, hYcap, hnearX, hnearY, hgXT, hgYT, hnc⟩ :=
    exists_commonFarPoint_s8b (P := P) F hXY
  have hXT : X ≠ T := fun h => hXcap (h ▸ hTcap)
  have hYT : Y ≠ T := fun h => hYcap (h ▸ hTcap)
  have hTbd : ¬ OnBoundary F T := fun h =>
    (sameSide_of_onBoundary hnearX h).2.1 hTcap
  -- the triangle `X Y T` is in general position for `F`
  have hgen : TriangleVertexGeneric F X Y T := by
    refine ⟨?_, ?_, ?_, hXbd, hYbd, hTbd⟩
    · intro V hV hb
      exact hfree V (Or.inr (Or.inr hb)) (onBoundary_of_mem hV)
    · intro V hV hb
      exact hgYT V hV ⟨Ne.symm (ne₁₂_of_btw hb), onRay_of_btw_mid hb⟩
    · intro V hV hb
      exact hgXT V hV ⟨ne₂₃_of_btw hb, onRay_of_btw_mid (ElemPlane.btw_symm hb)⟩
  have hparity := htri F X Y T hF hnc hgen
  rw [segCrossings_eq_zero_of_boundaryFree hfree, segCrossings_symm F T X] at hparity
  -- truncation at the far line, for each origin
  have htrX := crossings_eq_segCrossings_of_far hTcap hnearX hXT
  have htrY := crossings_eq_segCrossings_of_far hTcap hnearY hYT
  -- coherence removes the dependence on the initially chosen rays
  have hcX : crossings F X WX % 2 = crossings F X T % 2 :=
    hcoh F hF hXbd hXWX hXT hgX hgXT
  have hcY : crossings F Y WY % 2 = crossings F Y T % 2 :=
    hcoh F hF hYbd hYWY hYT hgY hgYT
  rw [hcX, hcY, htrX, htrY]
  omega

/-! ## 5. L9 — aspect transport along a way (spine row 32) -/

/-- **S8B-L9** (spine row 32). -/
def WayAspectTransportS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X Y : P},
    SimpleRectilinearFig F →
    AccessibleS8B F X Y →
    ((Inside F X ↔ Inside F Y) ∧ (Outside F X ↔ Outside F Y))

theorem getLast?_cons_cons (a b : P) (t : List P) :
    (a :: b :: t).getLast? = (b :: t).getLast? :=
  getLast?_append_cons [a] b t

/-- One boundary-free segment already transports the aspect. -/
theorem aspect_transport_of_segment [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hseg : SegmentParityTransportS8B P) {F : Fig P} {X Y : P}
    (hF : SimpleRectilinearFig F)
    (hfree : ∀ Z : P, OnSegment X Y Z → ¬ OnBoundary F Z) :
    (Inside F X ↔ Inside F Y) ∧ (Outside F X ↔ Outside F Y) := by
  have hXbd : ¬ OnBoundary F X := hfree X (Or.inl rfl)
  have hYbd : ¬ OnBoundary F Y := hfree Y (Or.inr (Or.inl rfl))
  have hfree' : ∀ Z : P, OnSegment Y X Z → ¬ OnBoundary F Z :=
    fun Z hZ => hfree Z (onSegment_symm hZ)
  constructor
  · constructor
    · rintro ⟨-, W, hXW, hgW, hodd⟩
      obtain ⟨S, hYS, hgS⟩ := exists_genericRay (P := P) F Y
      refine ⟨hYbd, S, hYS, hgS, ?_⟩
      rw [← hseg hF hfree hXW hYS hgW hgS]; exact hodd
    · rintro ⟨-, W, hYW, hgW, hodd⟩
      obtain ⟨S, hXS, hgS⟩ := exists_genericRay (P := P) F X
      refine ⟨hXbd, S, hXS, hgS, ?_⟩
      rw [← hseg hF hfree' hYW hXS hgW hgS]; exact hodd
  · constructor
    · rintro ⟨-, W, hXW, hgW, hev⟩
      obtain ⟨S, hYS, hgS⟩ := exists_genericRay (P := P) F Y
      refine ⟨hYbd, S, hYS, hgS, ?_⟩
      rw [← hseg hF hfree hXW hYS hgW hgS]; exact hev
    · rintro ⟨-, W, hYW, hgW, hev⟩
      obtain ⟨S, hXS, hgS⟩ := exists_genericRay (P := P) F X
      refine ⟨hXbd, S, hXS, hgS, ?_⟩
      rw [← hseg hF hfree' hYW hXS hgW hgS]; exact hev

/-- Aspect transport along a whole finite way, by induction on the way. -/
theorem aspect_transport_along [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hseg : SegmentParityTransportS8B P) {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∀ (w : List P) {X Y : P}, w.head? = some X → w.getLast? = some Y →
      (∀ e ∈ wayEdgesS8B w, ∀ Z : P, OnSegment e.1 e.2 Z → ¬ OnBoundary F Z) →
      ((Inside F X ↔ Inside F Y) ∧ (Outside F X ↔ Outside F Y))
  | [], _, _, hh, _, _ => by simp [List.head?] at hh
  | [a], X, Y, hh, hl, _ => by
      have hX : a = X := by simpa [List.head?] using hh
      have hY : a = Y := by simpa [List.getLast?, List.getLast] using hl
      subst hX; subst hY
      exact ⟨Iff.rfl, Iff.rfl⟩
  | a :: b :: t, X, Y, hh, hl, hfree => by
      have hX : a = X := by simpa [List.head?] using hh
      subst hX
      have hstep : (Inside F a ↔ Inside F b) ∧ (Outside F a ↔ Outside F b) :=
        aspect_transport_of_segment hseg hF
          (fun Z hZ => hfree (a, b) (by simp) Z hZ)
      have hrest :=
        aspect_transport_along hseg hF (b :: t) (X := b) (Y := Y) rfl
          (by rw [← getLast?_cons_cons a b t]; exact hl)
          (fun e he Z hZ => hfree e (by simp [he]) Z hZ)
      exact ⟨hstep.1.trans hrest.1, hstep.2.trans hrest.2⟩

/-- **Spine row 32 is proved**, from row 31. -/
theorem wayAspectTransportS8B_of_segment [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hseg : SegmentParityTransportS8B P) : WayAspectTransportS8B P := by
  rintro F X Y hF ⟨w, ⟨hh, hl⟩, hfree⟩
  exact aspect_transport_along hseg hF w hh hl hfree

/-- **Spine row 32 from the single named S8A obligation.** -/
theorem wayAspectTransportS8B_of_local [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P) : WayAspectTransportS8B P :=
  wayAspectTransportS8B_of_segment (segmentParityTransportS8B_of_local hloc)

/-! ## 6. L10 — the two accessibility classes are the two parity classes (spine row 33) -/

/-- Same-parity points are exactly the two finite accessibility classes. -/
def SameAspectAccessibilityS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P},
    SimpleRectilinearFig F →
    (∀ {X Y : P}, Inside F X → Inside F Y → AccessibleS8B F X Y) ∧
    (∀ {X Y : P}, Outside F X → Outside F Y → AccessibleS8B F X Y)

/-- S8B-1, with the corrected non-cyclic path representation. -/
def OutsideAccessibilityS8B (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X Y : P},
    SimpleRectilinearFig F →
    Outside F X → Outside F Y →
    AccessibleS8B F X Y

/-- Swapping the two gates. -/
theorem TwoGateDataS8B.symm {F : Fig P} {D₀ D₁ : P} (h : TwoGateDataS8B F D₀ D₁) :
    TwoGateDataS8B F D₁ D₀ where
  off₀ := h.off₁
  off₁ := h.off₀
  every := fun B hB => (h.every B hB).symm
  oppositeParity := by
    obtain ⟨W₀, W₁, h₀, h₁, hg₀, hg₁, hp⟩ := h.oppositeParity
    exact ⟨W₁, W₀, h₁, h₀, hg₁, hg₀, Ne.symm hp⟩

section Gates

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P]

/-- Under coherence, an inside point has odd parity on *every* generic ray. -/
theorem crossings_odd_of_inside (hcoh : SimplePolygonRayParityCoherenceS8 P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {Z W : P}
    (hin : Inside F Z) (hZW : Z ≠ W) (hgen : RayGeneric F Z W) :
    crossings F Z W % 2 = 1 := by
  obtain ⟨hbd, W', hZW', hgen', hodd⟩ := hin
  rw [hcoh F hF hbd hZW hZW' hgen hgen']
  exact hodd

theorem crossings_even_of_outside (hcoh : SimplePolygonRayParityCoherenceS8 P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {Z W : P}
    (hout : Outside F Z) (hZW : Z ≠ W) (hgen : RayGeneric F Z W) :
    crossings F Z W % 2 = 0 := by
  obtain ⟨hbd, W', hZW', hgen', hev⟩ := hout
  rw [hcoh F hF hbd hZW hZW' hgen hgen']
  exact hev

/-- The two gates cannot both be inside: their prescribed rays have different parity. -/
theorem not_both_inside_gates (hcoh : SimplePolygonRayParityCoherenceS8 P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {D₀ D₁ : P}
    (hdata : TwoGateDataS8B F D₀ D₁) (h₀ : Inside F D₀) : ¬ Inside F D₁ := by
  intro h₁
  obtain ⟨W₀, W₁, hne₀, hne₁, hg₀, hg₁, hp⟩ := hdata.oppositeParity
  exact hp (by rw [crossings_odd_of_inside hcoh hF h₀ hne₀ hg₀,
    crossings_odd_of_inside hcoh hF h₁ hne₁ hg₁])

theorem not_both_outside_gates (hcoh : SimplePolygonRayParityCoherenceS8 P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {D₀ D₁ : P}
    (hdata : TwoGateDataS8B F D₀ D₁) (h₀ : Outside F D₀) : ¬ Outside F D₁ := by
  intro h₁
  obtain ⟨W₀, W₁, hne₀, hne₁, hg₀, hg₁, hp⟩ := hdata.oppositeParity
  exact hp (by rw [crossings_even_of_outside hcoh hF h₀ hne₀ hg₀,
    crossings_even_of_outside hcoh hF h₁ hne₁ hg₁])

/-- If the second gate is not inside, every inside point reaches the first. -/
theorem accessible_inside_gate (hway : WayAspectTransportS8B P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {D₀ D₁ X : P}
    (hdata : TwoGateDataS8B F D₀ D₁) (h₁ : ¬ Inside F D₁) (hX : Inside F X) :
    AccessibleS8B F X D₀ := by
  rcases hdata.every X hX.1 with h | h
  · exact h
  · exact absurd ((hway hF h).1.mp hX) h₁

theorem accessible_outside_gate (hway : WayAspectTransportS8B P)
    {F : Fig P} (hF : SimpleRectilinearFig F) {D₀ D₁ X : P}
    (hdata : TwoGateDataS8B F D₀ D₁) (h₁ : ¬ Outside F D₁) (hX : Outside F X) :
    AccessibleS8B F X D₀ := by
  rcases hdata.every X hX.1 with h | h
  · exact h
  · exact absurd ((hway hF h).2.mp hX) h₁

end Gates

/-- **Spine row 33 is proved** from rows 25, 30 and 32: the two finite accessibility classes
are exactly the two parity classes. -/
theorem sameAspectAccessibilityS8B_of_principles [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hgate : TwoGateAccessibilityExistsS8B P) : SameAspectAccessibilityS8B P := by
  have hcoh : SimplePolygonRayParityCoherenceS8 P :=
    simplePolygonRayParityCoherence_of_local hloc
  have hway : WayAspectTransportS8B P := wayAspectTransportS8B_of_local hloc
  intro F hF
  obtain ⟨⟨D₀, D₁, hdata⟩⟩ := hgate F hF
  obtain ⟨W₀, W₁, hne₀, hne₁, hg₀, hg₁, hpar⟩ := hdata.oppositeParity
  have hgates : Inside F D₀ ∨ Outside F D₀ :=
    inside_or_outside_of_generic hdata.off₀ hne₀ hg₀
  constructor
  · intro X Y hX hY
    have key : ∀ {E₀ E₁ : P}, TwoGateDataS8B F E₀ E₁ → ¬ Inside F E₁ →
        AccessibleS8B F X Y := by
      intro E₀ E₁ hd h₁
      exact accessibleS8B_trans
        (accessible_inside_gate hway hF hd h₁ hX)
        (accessibleS8B_symm (accessible_inside_gate hway hF hd h₁ hY))
    rcases hgates with h | h
    · exact key hdata (not_both_inside_gates hcoh hF hdata h)
    · exact key hdata.symm (outside_not_inside_of_coherence hcoh hF h)
  · intro X Y hX hY
    have key : ∀ {E₀ E₁ : P}, TwoGateDataS8B F E₀ E₁ → ¬ Outside F E₁ →
        AccessibleS8B F X Y := by
      intro E₀ E₁ hd h₁
      exact accessibleS8B_trans
        (accessible_outside_gate hway hF hd h₁ hX)
        (accessibleS8B_symm (accessible_outside_gate hway hF hd h₁ hY))
    rcases hgates with h | h
    · exact key hdata.symm (inside_not_outside_of_coherence hcoh hF h)
    · exact key hdata (not_both_outside_gates hcoh hF hdata h)

/-- **Spine row 33, outside form.** -/
theorem outsideAccessibilityS8B_of_principles [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hgate : TwoGateAccessibilityExistsS8B P) : OutsideAccessibilityS8B P :=
  fun hF hX hY => (sameAspectAccessibilityS8B_of_principles hloc hgate hF).2 hX hY

end I45Research
end Elements
