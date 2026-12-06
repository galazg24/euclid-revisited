module

public import Elements.I45.FiniteSupport
public import Elements.Meet
public import Elements.BookI_30
public import Elements.BookI_30_34

@[expose] public section


/-!
# I.45 repair — S2 projecting cross-section  (WS-V7-A, prerequisite P04)

Port of `handoff/book-i-v7-completion/i45-research/supporting/s2/I45_S2_ProjectingSupport.lean`
per `PLAN-V7.md` §3: statements transcribed, proofs re-established against the frozen tree.

Spine prerequisite **P04**: `SupportAxis`, `RayProjection`, `ProjectingLevel`,
`exists_projectingLevel_of_strictSupport_s2`, `exists_projectingVertexData_s2`,
`projectingLevel_meets_incident_sides_s2` (consumers: rows 3, 5, 7, 10, **18**, 30, 39).

S1 produces a strict supporting line `m` through a vertex `R`.  S2 translates `m` a
sufficiently small distance into the populated half-plane so that the translate `n` strictly
separates `R` from **every** other vertex: project each vertex to the support axis along a
parallel to `m`, take a point of the axis strictly before all the (finitely many) feet, and
draw the parallel to `m` there.

Unlike S1 this deliberately uses `[ElemParallel P]` (through I.30/I.31); that is legitimate
below I.45 but must stay visible in the dependency record.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1. A support axis -/

/-- The straight-line through the support tip and its named same-side witness. -/
structure SupportAxis {F : Fig P} (s : StrictSupport F) where
  line : Line P
  tip_on : On s.tip line
  witness_on : On s.witness line

/-- The support tip and witness determine a support axis. -/
theorem exists_supportAxis_s2 {F : Fig P} (s : StrictSupport F) :
    Nonempty (SupportAxis s) := by
  obtain ⟨p, hRp, hBp⟩ := ElemPlane.post_1 (Ne.symm s.witness_ne)
  exact ⟨⟨p, hRp, hBp⟩⟩

/-- The support axis is distinct from the support line. -/
theorem SupportAxis.ne_support {F : Fig P} {s : StrictSupport F} (a : SupportAxis s) :
    a.line ≠ s.line := by
  intro h
  exact s.witness_off (h ▸ a.witness_on)

/-- The support line and support axis are not parallel: they meet at the support tip. -/
theorem SupportAxis.not_parallel_support {F : Fig P} {s : StrictSupport F}
    (a : SupportAxis s) : ¬ Parallel s.line a.line := by
  intro h
  exact h.2 ⟨s.tip, s.tip_on, a.tip_on⟩

/-! ## 2. A line/ray conversion used by the projections -/

/-- If `E` and `B` lie on one straight-line through `R` and are on the same side of a second
line through `R`, then `E` lies on the ray `R→B`. -/
theorem onRay_of_sameSide_on_axis_s2 [ElemDim P] {p m : Line P} {R E B : P}
    (hRp : On R p) (hRm : On R m) (hEp : On E p) (hBp : On B p)
    (hs : SameSide m E B) : OnRay R B E := by
  have hER : E ≠ R := fun he => hs.1 (he ▸ hRm)
  have hBR : B ≠ R := fun he => hs.2.1 (he ▸ hRm)
  by_cases hEB : E = B
  · exact Or.inr (Or.inl hEB)
  · rcases ElemPlane.btw_total hEp hRp hBp hER (Ne.symm' hBR) hEB with hb | hb | hb
    · exact absurd ⟨R, hRm, hb⟩ hs.2.2
    · exact onRay_of_btw_mid hb
    · exact onRay_of_btw (ElemPlane.btw_symm hb)

/-! ## 3. Projection of every vertex to the support axis -/

/-- A projection record.  The `proper` clause is needed only when `V` is an actual non-tip
vertex of `F`; otherwise the record uses the witness as a harmless default, so that a single
choice function is available on all points. -/
structure RayProjection {F : Fig P} (s : StrictSupport F) (a : SupportAxis s) (V : P) where
  foot : P
  aux : Line P
  foot_ne_tip : foot ≠ s.tip
  foot_ray : OnRay s.tip s.witness foot
  proper : V ∉ F ∨ V = s.tip ∨
    (On V aux ∧ On foot aux ∧ On foot a.line ∧ Parallel aux s.line ∧ aux ≠ a.line)

/-- Every point has a projection record; for actual non-tip vertices the record is the
parallel projection to the support axis. -/
theorem exists_rayProjection_s2
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (s : StrictSupport F) (a : SupportAxis s) (V : P) :
    Nonempty (RayProjection s a V) := by
  classical
  by_cases hVF : V ∈ F
  · by_cases hVR : V = s.tip
    · exact ⟨
        { foot := s.witness
          aux := a.line
          foot_ne_tip := s.witness_ne
          foot_ray := onRay_self s.tip s.witness
          proper := Or.inr (Or.inl hVR) }⟩
    · have hsBV : SameSide s.line s.witness V := s.others V hVF hVR
      have hVoff : ¬ On V s.line := hsBV.2.1
      obtain ⟨h, hVh, hhm⟩ := prop_I_31 (P := P) hVoff
      have hha : h ≠ a.line := by
        intro he
        have hap : Parallel a.line s.line := he ▸ hhm
        exact hap.2 ⟨s.tip, a.tip_on, s.tip_on⟩
      have hnp : ¬ Parallel h a.line := by
        intro hpar
        rcases prop_I_30 (parallel_symm hhm) (parallel_symm hpar) with he | hp
        · exact a.ne_support he.symm
        · exact a.not_parallel_support hp
      obtain ⟨E, hEh, hEp⟩ := lines_meet_of_not_parallel hha hnp
      have hER : E ≠ s.tip := by
        intro he
        subst E
        exact hhm.2 ⟨s.tip, hEh, s.tip_on⟩
      have hsVE : SameSide s.line V E :=
        sameSide_of_parallel (parallel_symm hhm) hVh hEh
      have hsBE : SameSide s.line s.witness E :=
        sameSide_trans hsBV hsVE
      have hray : OnRay s.tip s.witness E :=
        onRay_of_sameSide_on_axis_s2 a.tip_on s.tip_on hEp a.witness_on
          (sameSide_symm hsBE)
      exact ⟨
        { foot := E
          aux := h
          foot_ne_tip := hER
          foot_ray := hray
          proper := Or.inr (Or.inr ⟨hVh, hEh, hEp, hhm, hha⟩) }⟩
  · exact ⟨
      { foot := s.witness
        aux := a.line
        foot_ne_tip := s.witness_ne
        foot_ray := onRay_self s.tip s.witness
        proper := Or.inl hVF }⟩

/-- Fix one projection record for each point. -/
noncomputable def chosenRayProjection_s2
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (s : StrictSupport F) (a : SupportAxis s) (V : P) : RayProjection s a V :=
  Classical.choice (exists_rayProjection_s2 s a V)

/-! ## 4. A point strictly before finitely many points of one ray -/

/-- A finite family of non-origin points of the same ray has a common strict predecessor
which is still strictly between the origin and the ray's defining point. -/
theorem exists_rayFloor_s2 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {R B : P} (hRB : R ≠ B) :
    ∀ (L : List P),
      (∀ E ∈ L, E ≠ R ∧ OnRay R B E) →
      ∃ D : P, Btw R D B ∧ ∀ E ∈ L, Btw R D E := by
  intro L
  induction L with
  | nil =>
      intro _
      obtain ⟨D, hRDB⟩ := btw_dense_s1 (P := P) hRB
      exact ⟨D, hRDB, by intro E hE; simp at hE⟩
  | cons E t ih =>
      intro hgood
      have hEgood := hgood E (List.mem_cons_self ..)
      have htgood : ∀ H ∈ t, H ≠ R ∧ OnRay R B H := by
        intro H hHt
        exact hgood H (List.mem_cons_of_mem _ hHt)
      obtain ⟨D, hRDB, hDt⟩ := ih htgood
      have hDR : D ≠ R := Ne.symm (ne₁₂_of_btw hRDB)
      by_cases hDE : D = E
      · obtain ⟨C, hRCD⟩ := btw_dense_s1 (P := P) (Ne.symm hDR)
        have hRCB : Btw R C B := btw_outer hRCD hRDB
        refine ⟨C, hRCB, ?_⟩
        intro H hH
        rcases List.mem_cons.mp hH with hHE | hHt
        · subst H
          exact hDE ▸ hRCD
        · exact btw_outer hRCD (hDt H hHt)
      · rcases btw_or_btw_of_onRay hRB (onRay_of_btw_mid hRDB) hEgood.2
            hDR hEgood.1 hDE with hRDE | hRED
        · refine ⟨D, hRDB, ?_⟩
          intro H hH
          rcases List.mem_cons.mp hH with hHE | hHt
          · exact hHE ▸ hRDE
          · exact hDt H hHt
        · obtain ⟨C, hRCE⟩ := btw_dense_s1 (P := P) (ne₁₂_of_btw hRED)
          have hRCD : Btw R C D := btw_outer hRCE hRED
          have hRCB : Btw R C B := btw_outer hRCD hRDB
          refine ⟨C, hRCB, ?_⟩
          intro H hH
          rcases List.mem_cons.mp hH with hHE | hHt
          · exact hHE ▸ hRCE
          · exact btw_outer hRCD (hDt H hHt)

/-! ## 5. The projecting cross-section -/

/-- A line which strictly separates a named vertex from every other polygon vertex. -/
structure ProjectingLevel (F : Fig P) (R : P) where
  line : Line P
  separates : ∀ V ∈ F, V ≠ R → Sep line R V

/-- If the floor point `D` and projection foot `E` both lie on the support axis, and
`D ≠ E`, then `D` cannot lie on the projection auxiliary line. -/
theorem floor_not_on_projection_aux_s2 {F : Fig P} {s : StrictSupport F}
    {a : SupportAxis s} {D V : P} (q : RayProjection s a V)
    (hDa : On D a.line) (hDE : D ≠ q.foot)
    (hEq : On q.foot q.aux) (hEa : On q.foot a.line) (hne : q.aux ≠ a.line) :
    ¬ On D q.aux := by
  intro hDq
  have heq : a.line = q.aux :=
    ElemPlane.line_unique hDE hDa hEa hDq hEq
  exact hne heq.symm

/-- **S2 principal theorem.**  A strict support vertex admits a projecting level. -/
theorem exists_projectingLevel_of_strictSupport_s2
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (s : StrictSupport F) : Nonempty (ProjectingLevel F s.tip) := by
  classical
  obtain ⟨a⟩ := exists_supportAxis_s2 s
  let proj : (V : P) → RayProjection s a V := fun V => chosenRayProjection_s2 s a V
  let feet : List P := F.map (fun V => (proj V).foot)
  have hfeet : ∀ E ∈ feet, E ≠ s.tip ∧ OnRay s.tip s.witness E := by
    intro E hE
    rcases List.mem_map.mp hE with ⟨V, hVF, hEV⟩
    subst hEV
    exact ⟨(proj V).foot_ne_tip, (proj V).foot_ray⟩
  obtain ⟨D, hRDB, hfloor⟩ :=
    exists_rayFloor_s2 (P := P) (Ne.symm s.witness_ne) feet hfeet
  have hDa : On D a.line := onMid_of_btw hRDB a.tip_on a.witness_on
  have hDm : ¬ On D s.line := by
    intro hDm
    exact s.witness_off (on₃_of_btw hRDB s.tip_on hDm)
  obtain ⟨n, hDn, hnm⟩ := prop_I_31 (P := P) hDm
  refine ⟨⟨n, ?_⟩⟩
  intro V hVF hVR
  have hqmem : (proj V).foot ∈ feet := List.mem_map.mpr ⟨V, hVF, rfl⟩
  have hRDq : Btw s.tip D (proj V).foot := hfloor (proj V).foot hqmem
  have hRn : ¬ On s.tip n := fun hRn => hnm.2 ⟨s.tip, hRn, s.tip_on⟩
  have hproper :
      On V (proj V).aux ∧ On (proj V).foot (proj V).aux ∧ On (proj V).foot a.line ∧
        Parallel (proj V).aux s.line ∧ (proj V).aux ≠ a.line := by
    rcases (proj V).proper with hnotmem | htip | hp
    · exact absurd hVF hnotmem
    · exact absurd htip hVR
    · exact hp
  obtain ⟨hVq, hEq, hEa, hqm, hqane⟩ := hproper
  have hDE : D ≠ (proj V).foot := ne₂₃_of_btw hRDq
  have hDqaux : ¬ On D (proj V).aux :=
    floor_not_on_projection_aux_s2 (proj V) hDa hDE hEq hEa hqane
  have hqn : Parallel (proj V).aux n := by
    rcases prop_I_30 hqm hnm with he | hp
    · exact absurd (by rw [he]; exact hDn) hDqaux
    · exact hp
  have hsEV : SameSide n (proj V).foot V :=
    sameSide_of_parallel (parallel_symm hqn) hEq hVq
  have hsepRE : Sep n s.tip (proj V).foot :=
    sep_of_btw hDn hRn hsEV.1 hRDq
  exact sep_of_sep_of_sameSide hsepRE hsEV

/-! ## 6. Cyclic predecessor/successor data at the selected support tip -/

/-- Split a list at a specified member. -/
theorem exists_append_cons_of_mem_s2 {R : P} : ∀ {F : List P}, R ∈ F →
    ∃ p s : List P, F = p ++ R :: s
  | [], h => by simp at h
  | a :: t, h => by
      rcases List.mem_cons.1 h with h | ht
      · subst a
        exact ⟨[], t, by simp⟩
      · obtain ⟨p, s, hs⟩ := exists_append_cons_of_mem_s2 ht
        exact ⟨a :: p, s, by simp [hs]⟩

/-- Every nonempty list has an initial part and a last entry. -/
theorem exists_init_last_of_ne_nil_s2 : ∀ (L : List P), L ≠ [] →
    ∃ I : List P, ∃ X : P, L = I ++ [X]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, by simp⟩
  | a :: b :: t, _ => by
      obtain ⟨I, X, h⟩ := exists_init_last_of_ne_nil_s2 (b :: t) (by simp)
      exact ⟨a :: I, X, by simp [h]⟩

/-- Every specified vertex of a polygon with at least three distinct vertices has cyclic
predecessor/successor data in `ArcSplit` form. -/
theorem exists_earArc_at_vertex_s2 {F : Fig P} {R : P}
    (hlen : 3 ≤ F.length) (hR : R ∈ F) :
    ∃ X Y : P, ∃ β : List P, ArcSplit F X [R] Y β := by
  obtain ⟨p, s, hF⟩ := exists_append_cons_of_mem_s2 hR
  subst F
  cases s with
  | cons Y srest =>
      by_cases hp : p = []
      · subst p
        have hsrest : srest ≠ [] := by
          intro h
          subst srest
          simp at hlen
        obtain ⟨I, X, hlast⟩ := exists_init_last_of_ne_nil_s2 srest hsrest
        subst srest
        exact ⟨X, Y, I, R :: Y :: I, [X], by simp, by simp⟩
      · obtain ⟨p0, X, hp0⟩ := exists_init_last_of_ne_nil_s2 p hp
        subst p
        exact ⟨X, Y, srest ++ p0, p0, X :: R :: Y :: srest, by simp, by simp⟩
  | nil =>
      cases p with
      | nil => simp at hlen
      | cons Y rest =>
          have hrest : rest ≠ [] := by
            intro h
            subst rest
            simp at hlen
          obtain ⟨I, X, hlast⟩ := exists_init_last_of_ne_nil_s2 rest hrest
          subst rest
          exact ⟨X, Y, I, Y :: I, [X, R], by simp, by simp⟩

/-- **S2 package for a simple figure.**  There is a cyclic vertex `R` with arc data and a
straight-line which separates `R` from every other vertex. -/
theorem exists_projectingVertexData_s2
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ R X Y : P, ∃ β : List P,
      ArcSplit F X [R] Y β ∧ Nonempty (ProjectingLevel F R) := by
  obtain ⟨s⟩ := exists_strictSupport_of_simple_s1 (P := P) hF
  have hlev := exists_projectingLevel_of_strictSupport_s2 s
  obtain ⟨X, Y, β, harc⟩ := exists_earArc_at_vertex_s2 hF.1 s.tip_mem
  exact ⟨s.tip, X, Y, β, harc, hlev⟩

/-! ## 7. Boundary consequences -/

/-- A projecting level cuts each of the two sides incident to the projecting vertex. -/
theorem projectingLevel_meets_incident_sides_s2 {F : Fig P} {R X Y : P}
    (hlev : ProjectingLevel F R) (hXF : X ∈ F) (hYF : Y ∈ F)
    (hXR : X ≠ R) (hYR : Y ≠ R) :
    (∃ U, On U hlev.line ∧ Btw R U X) ∧
    (∃ V, On V hlev.line ∧ Btw R V Y) :=
  ⟨(hlev.separates X hXF hXR).2.2, (hlev.separates Y hYF hYR).2.2⟩

/-- Every segment joining two non-tip vertices lies wholly on the far side of a projecting
level; in particular no point of that segment lies on the level. -/
theorem projectingLevel_nonTip_segment_avoids_s2 {F : Fig P} {R A B Z : P}
    (hlev : ProjectingLevel F R) (hAF : A ∈ F) (hBF : B ∈ F)
    (hAR : A ≠ R) (hBR : B ≠ R) (hZ : OnSegment A B Z) :
    ¬ On Z hlev.line := by
  have hsAB : SameSide hlev.line A B :=
    sameSide_of_sep_of_sep (hlev.separates A hAF hAR) (hlev.separates B hBF hBR)
  rcases hZ with rfl | rfl | hAZB
  · exact hsAB.1
  · exact hsAB.2.1
  · intro hZl
    exact hsAB.2.2 ⟨Z, hZl, hAZB⟩

/-- Every boundary edge with neither endpoint equal to the projecting tip misses the
projecting level completely. -/
theorem projectingLevel_nonincident_edge_avoids_s2 {F : Fig P} {R : P}
    (hlev : ProjectingLevel F R) {e : P × P} (he : e ∈ figEdges F)
    (h₁ : e.1 ≠ R) (h₂ : e.2 ≠ R) :
    ∀ Z, OnSegment e.1 e.2 Z → ¬ On Z hlev.line := by
  have hm := figEdges_mem he
  intro Z hZ
  exact projectingLevel_nonTip_segment_avoids_s2 hlev hm.1 hm.2 h₁ h₂ hZ

end I45Research
end Elements
