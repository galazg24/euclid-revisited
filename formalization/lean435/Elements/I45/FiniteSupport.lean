module

public import Elements.I45.Core
public import Elements.BookI_16_18
public import Elements.BookI_19_21
public import Elements.BookI_AngTri0
public import Elements.BookI_09_12
public import Elements.EuclidOrderI8.Midpoint

@[expose] public section


/-!
# I.45 repair — S1 finite strict support  (WS-V7-A, prerequisite P03)

Port of `handoff/book-i-v7-completion/i45-research/supporting/s1/I45_S1_FiniteSupport.lean`
into the real tree, per `PLAN-V7.md` §3: the *statements* are transcribed, every *proof* is
re-established against the frozen `Elements/` primitives (the research file imported
`Elements.I45Research.OrderTools` / `…Separation`, which do not exist here; the helpers it
used are supplied instead by `Elements/Order.lean`, `Elements/Basic.lean`,
`Elements/BookI_18_21.lean` and `Elements/BookI_19_21.lean`).

Spine prerequisite **P03**: `vertexPairs`, `exists_segMax_pairList`, `VertexDiameter`,
`exists_vertexDiameter`, `StrictSupport`, `exists_strictSupport_of_simple_s1`
(consumers: rows 3, 5, 7, 10, **18**, 30, 39).

Mathematical idea (unchanged from S1): choose a globally maximal vertex-to-vertex segment
`AB`; erect at `A` the perpendicular to `AB`.  A vertex on or beyond that perpendicular would
give a right triangle with `BA` a leg and `BC` at least the hypotenuse, so `BA < BC`,
contradicting maximality.  Neutral: no `ElemParallel`, no polygon interior, no Jordan.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 0. Two collinearity permutations not present in the frozen tree -/

theorem collinear_perm₁₂ {A B C : P} (h : Collinear A B C) : Collinear B A C := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hB, hA, hC⟩

theorem collinear_perm₁₃ {A B C : P} (h : Collinear A B C) : Collinear C B A := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hC, hB, hA⟩

/-- Density of betweenness, from the frozen midpoint construction. -/
theorem btw_dense_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {A B : P} (hAB : A ≠ B) :
    ∃ D : P, Btw A D B :=
  let ⟨D, hD, _⟩ := EuclidOrderI8.midpoint_exists (P := P) hAB
  ⟨D, hD⟩

/-! ## 1. Segment-comparison glue -/

/-- Right-endpoint reversal preserves strict segment comparison. -/
theorem segLt_flip_right_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D : P} (hCD : C ≠ D) (h : SegLt A B C D) : SegLt A B D C :=
  segLt_congr_right (Ne.symm hCD) h (ElemPlane.segCong_rev C D)

/-- Strict segment comparison is transitive. -/
theorem segLt_trans_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {A B C D E F : P} (h₁ : SegLt A B C D) (h₂ : SegLt C D E F) :
    SegLt A B E F := by
  obtain ⟨G, hCGD, hABCG⟩ := h₁
  obtain ⟨H, hEHF, hCDEH⟩ := h₂
  have hEH : E ≠ H := ne₁₂_of_btw hEHF
  obtain ⟨K, hEKH, hCGEK⟩ :=
    exists_part_of_segCong (P := P) hEH hCGD hCDEH
  exact ⟨K, btw_outer hEKH hEHF, segCong_trans' hABCG hCGEK⟩

/-! ## 2. The finite list of unordered vertex pairs -/

/-- Every unordered pair of entries of a list, represented once in list order. -/
def vertexPairs : List P → List (P × P)
  | [] => []
  | a :: t => t.map (fun b => (a, b)) ++ vertexPairs t

/-- Both endpoints of a pair produced by `vertexPairs` occur in the source list. -/
theorem mem_of_mem_vertexPairs : ∀ {L : List P} {A B : P},
    (A, B) ∈ vertexPairs L → A ∈ L ∧ B ∈ L := by
  intro L
  induction L with
  | nil =>
      intro A B h
      simp [vertexPairs] at h
  | cons a t ih =>
      intro A B h
      simp only [vertexPairs, List.mem_append] at h
      rcases h with h | h
      · rcases List.mem_map.mp h with ⟨b, hb, hab⟩
        cases hab
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- In an `AllDistinct` list every pair produced by `vertexPairs` is non-degenerate. -/
theorem ne_of_mem_vertexPairs : ∀ {L : List P}, AllDistinct L →
    ∀ {A B : P}, (A, B) ∈ vertexPairs L → A ≠ B := by
  intro L
  induction L with
  | nil =>
      intro _ A B h
      simp [vertexPairs] at h
  | cons a t ih =>
      intro hd A B h
      simp only [vertexPairs, List.mem_append] at h
      rcases h with h | h
      · rcases List.mem_map.mp h with ⟨b, hb, hab⟩
        cases hab
        exact hd.1 _ hb
      · exact ih hd.2 h

/-- Two distinct entries occur, in one orientation, in `vertexPairs`. -/
theorem mem_vertexPairs_of_two_mem : ∀ {L : List P} {A B : P},
    A ∈ L → B ∈ L → A ≠ B →
    (A, B) ∈ vertexPairs L ∨ (B, A) ∈ vertexPairs L := by
  intro L
  induction L with
  | nil =>
      intro A B hA
      simp at hA
  | cons a t ih =>
      intro A B hA hB hAB
      rcases List.mem_cons.mp hA with hA | hA
      · subst A
        have hBt : B ∈ t := by
          rcases List.mem_cons.mp hB with hB | hB
          · exact absurd hB.symm hAB
          · exact hB
        left
        simp [vertexPairs, hBt]
      · rcases List.mem_cons.mp hB with hB | hB
        · subst B
          right
          simp [vertexPairs, hA]
        · rcases ih hA hB hAB with h | h
          · exact Or.inl (List.mem_append.mpr (Or.inr h))
          · exact Or.inr (List.mem_append.mpr (Or.inr h))

/-- A list with at least two entries has a vertex pair. -/
theorem vertexPairs_nonempty_of_two : ∀ {L : List P}, 2 ≤ L.length → vertexPairs L ≠ [] := by
  intro L hlen
  cases L with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t' =>
          simp [vertexPairs]

/-! ## 3. A longest segment in a finite non-degenerate pair list -/

/-- A finite nonempty list of genuine segments has a member no shorter than any other. -/
theorem exists_segMax_pairList [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] :
    ∀ (ps : List (P × P)),
      (∀ q ∈ ps, q.1 ≠ q.2) → ps ≠ [] →
      ∃ p ∈ ps, ∀ q ∈ ps, ¬ SegLt p.1 p.2 q.1 q.2 := by
  intro ps
  induction ps with
  | nil =>
      intro _ hne
      exact absurd rfl hne
  | cons p t ih =>
      intro hgood _
      by_cases ht : t = []
      · subst t
        refine ⟨p, List.mem_cons_self .., ?_⟩
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst q
        exact cn5_not_segLt_self p.1 p.2
      · have hp : p.1 ≠ p.2 := hgood p (List.mem_cons_self ..)
        have hgoodt : ∀ q ∈ t, q.1 ≠ q.2 := by
          intro q hq
          exact hgood q (List.mem_cons_of_mem _ hq)
        obtain ⟨m, hm, hmax⟩ := ih hgoodt ht
        have hmne : m.1 ≠ m.2 := hgoodt m hm
        rcases segLt_trichotomy (P := P) hp hmne with hpm | hpm | hmp
        · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq
          · subst hqp
            intro hmp'
            exact segLt_asymm hpm hmp'
          · exact hmax q hq
        · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq
          · subst hqp
            exact not_segLt_of_segCong (segCong_symm hpm)
          · exact hmax q hq
        · refine ⟨p, List.mem_cons_self .., ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq
          · subst hqp
            exact cn5_not_segLt_self q.1 q.2
          · intro hpq
            exact hmax q hq (segLt_trans_s1 hmp hpq)

/-! ## 4. Diameter of the finite vertex set -/

/-- `AB` is a diameter of the finite vertex set `F`: no segment joining two distinct
vertices is strictly longer. -/
def VertexDiameter (F : Fig P) (A B : P) : Prop :=
  A ∈ F ∧ B ∈ F ∧ A ≠ B ∧
    ∀ C ∈ F, ∀ D ∈ F, C ≠ D → ¬ SegLt A B C D

/-- Every pairwise-distinct list with at least two entries has a vertex diameter. -/
theorem exists_vertexDiameter [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    {F : Fig P} (hlen : 2 ≤ F.length) (hd : AllDistinct F) :
    ∃ A B : P, VertexDiameter F A B := by
  have hpne : vertexPairs F ≠ [] := vertexPairs_nonempty_of_two hlen
  have hgood : ∀ q ∈ vertexPairs F, q.1 ≠ q.2 := by
    intro q hq
    exact ne_of_mem_vertexPairs hd (by simpa using hq)
  obtain ⟨p, hp, hmax⟩ := exists_segMax_pairList (P := P) (vertexPairs F) hgood hpne
  have hmem := mem_of_mem_vertexPairs (L := F) (A := p.1) (B := p.2) (by simpa using hp)
  refine ⟨p.1, p.2, hmem.1, hmem.2, hgood p hp, ?_⟩
  intro C hC D hD hCD
  rcases mem_vertexPairs_of_two_mem hC hD hCD with hpair | hpair
  · exact hmax (C, D) hpair
  · intro hlt
    have hrev : SegLt p.1 p.2 D C := segLt_flip_right_s1 hCD hlt
    exact hmax (D, C) hpair hrev

/-! ## 5. Right-angle transport, kept below I.45 -/

/-- An angle congruent to a right angle is right. -/
theorem isRight_congr_s1 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {a b c d e f : P}
    (h : IsRight a b c) (hnc : ¬ Collinear d e f) (hc : AngCong d e f a b c) :
    IsRight d e f := by
  obtain ⟨hnc', X, hbtw, hcong⟩ := h
  obtain ⟨Z, hZ⟩ := ElemPlane.btw_extend (ne₁₂_of_not_collinear hnc)
  have hsupp : AngCong c b X f e Z :=
    supplements_cong hbtw hZ hnc' hnc (angCong_symm hc)
  refine ⟨hnc, Z, hZ, ?_⟩
  exact angCong_trans' hc
    (angCong_trans' hcong
      (angCong_trans' (ElemPlane.angCong_rev X b c)
        (angCong_trans' hsupp (ElemPlane.angCong_rev f e Z))))

/-- The supplement of a right angle is right. -/
theorem isRight_supp_s1 [ElemDim P] [ElemAngleArm P] {A B C A' : P}
    (h : IsRight A B C) (hA' : Btw A B A') : IsRight A' B C := by
  obtain ⟨hnc, D, hABD, hcong⟩ := h
  have hray : OnRay B D A' := onRay_of_btw_of_btw hABD hA'
  have hA'B : A' ≠ B := Ne.symm' (ne₂₃_of_btw hA')
  have hncA' : ¬ Collinear A' B C := by
    intro hx
    obtain ⟨k, hAk, hBk, hA'k⟩ := ElemPlane.btw_collinear hA'
    obtain ⟨n, hA'n, hBn, hCn⟩ := hx
    exact hnc ⟨k, hAk, hBk,
      ElemPlane.line_unique hA'B hA'k hBk hA'n hBn ▸ hCn⟩
  refine ⟨hncA', A, ElemPlane.btw_symm hA', ?_⟩
  exact angCong_symm (angCong_trans' hcong (ElemAngleArm.arm hray hA'B))

/-- Rightness is symmetric in the two arms. -/
theorem isRight_flip_s1 [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {A B C : P}
    (h : IsRight A B C) : IsRight C B A := by
  have hnc : ¬ Collinear C B A := fun hc => h.1 (collinear_perm₁₃ hc)
  exact isRight_congr_s1 h hnc (ElemPlane.angCong_rev C B A)

/-- A perpendicular at a point of a line is right against every other point of that line. -/
theorem isRight_of_onLine_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] {m : Line P} {U D C X : P}
    (hUm : On U m) (hDm : On D m) (hXm : On X m) (hUD : U ≠ D) (hXD : X ≠ D)
    (hCm : ¬ On C m) (h : IsRight U D C) : IsRight X D C := by
  by_cases hXU : X = U
  · exact hXU ▸ h
  rcases ElemPlane.btw_total hUm hDm hXm hUD (Ne.symm' hXD) (fun he => hXU he.symm)
    with hb | hb | hb
  · exact isRight_supp_s1 h hb
  · exact isRight_congr_s1 h (not_collinear_of_off_line hXD hXm hDm hCm)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw hb) hXD))
  · exact isRight_congr_s1 h (not_collinear_of_off_line hXD hXm hDm hCm)
      (angCong_symm (ElemAngleArm.arm (onRay_of_btw_mid (ElemPlane.btw_symm hb)) hXD))

/-! ## 6. The metric fact behind the support argument -/

/-- In a right triangle a leg is strictly shorter than the hypotenuse.  Derived from
I.16 (the exterior angle) and I.19: no Pythagorean or area theory is involved. -/
theorem right_leg_lt_hyp_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] {B A D : P}
    (hr : IsRight B A D) : SegLt B A B D := by
  obtain ⟨hnc, E, hBAE, hright⟩ := hr
  have hlt : AngLt B D A D A E :=
    prop_I_16_remote (P := P)
      (fun hc => hnc (Collinear.perm₂₃ (collinear_perm₁₂ hc))) hBAE
  have hDAE_DAB : AngCong D A E D A B :=
    angCong_trans' (ElemPlane.angCong_rev D A E)
      (angCong_trans' (angCong_symm hright) (ElemPlane.angCong_rev B A D))
  have hncDAB : ¬ Collinear D A B := fun hc => hnc (collinear_perm₁₃ hc)
  have hlt' : AngLt B D A D A B :=
    angLt_congr_right (P := P) hncDAB hlt hDAE_DAB
  exact prop_I_19 (P := P) hnc hlt'

/-! ## 7. Strict support from a diameter -/

/-- A line through a vertex `tip` strictly supports the finite vertex set `F`, with
`witness` naming the common side: every other vertex is strictly on that side. -/
structure StrictSupport (F : Fig P) where
  tip : P
  witness : P
  line : Line P
  tip_mem : tip ∈ F
  witness_mem : witness ∈ F
  witness_ne : witness ≠ tip
  tip_on : On tip line
  witness_off : ¬ On witness line
  others : ∀ Z ∈ F, Z ≠ tip → SameSide line witness Z

/-- A diameter endpoint admits a strict supporting perpendicular. -/
theorem strictSupport_of_diameter [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {F : Fig P} {A B : P} (hdiam : VertexDiameter F A B) : Nonempty (StrictSupport F) := by
  obtain ⟨hAF, hBF, hAB, hmax⟩ := hdiam
  obtain ⟨g, hBg, hAg⟩ := ElemPlane.post_1 (Ne.symm hAB)
  obtain ⟨R, hright⟩ := prop_I_11 (P := P) (Ne.symm hAB) hBg hAg
  have hncABR : ¬ Collinear A B R := fun hc => hright.1 (collinear_perm₁₂ hc)
  have hAR : A ≠ R := ne₁₃_of_not_collinear hncABR
  obtain ⟨m, hAm, hRm⟩ := ElemPlane.post_1 hAR
  have hBm : ¬ On B m := fun h => hright.1 ⟨m, h, hAm, hRm⟩
  refine
    ⟨{ tip := A
       witness := B
       line := m
       tip_mem := hAF
       witness_mem := hBF
       witness_ne := Ne.symm hAB
       tip_on := hAm
       witness_off := hBm
       others := ?_ }⟩
  intro C hCF hCA
  by_cases hCB : C = B
  · subst C
    exact sameSide_refl hBm
  by_cases hCm : On C m
  · exfalso
    have hflip : IsRight R A B := isRight_flip_s1 hright
    have hCAB : IsRight C A B :=
      isRight_of_onLine_s1 hRm hAm hCm (Ne.symm hAR) hCA hBm hflip
    have hBAC : IsRight B A C := isRight_flip_s1 hCAB
    have hltBA : SegLt B A B C := right_leg_lt_hyp_s1 hBAC
    have hltAB : SegLt A B B C := segLt_flip_left hltBA
    exact hmax B hBF C hCF (fun h => hCB h.symm) hltAB
  · rcases sameSide_or_sep hBm hCm with hsame | hsep
    · exact hsame
    · obtain ⟨D, hDm, hBDC⟩ := hsep.2.2
      have hBC : B ≠ C := fun h => hCB h.symm
      have hltABBC : SegLt A B B C := by
        by_cases hDA : D = A
        · subst D
          exact ⟨A, hBDC, ElemPlane.segCong_rev A B⟩
        · have hflip : IsRight R A B := isRight_flip_s1 hright
          have hDAB : IsRight D A B :=
            isRight_of_onLine_s1 hRm hAm hDm (Ne.symm hAR) hDA hBm hflip
          have hBAD : IsRight B A D := isRight_flip_s1 hDAB
          have hltBA : SegLt B A B D := right_leg_lt_hyp_s1 hBAD
          have hltAB : SegLt A B B D := segLt_flip_left hltBA
          obtain ⟨E, hBED, hABBE⟩ := hltAB
          exact ⟨E, btw_outer hBED hBDC, hABBE⟩
      exact absurd hltABBC (hmax B hBF C hCF hBC)

/-- **Checkpoint S1.  Every accepted simple rectilinear figure has a strict supporting
vertex.**  Finite and neutral with respect to Postulate 5: choose a longest vertex-to-vertex
segment and erect a perpendicular at one endpoint.  No `ElemParallel`, no polygon `Inside`,
no Jordan separation. -/
theorem exists_strictSupport_of_simple_s1 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {F : Fig P} (hF : SimpleRectilinearFig F) : Nonempty (StrictSupport F) := by
  have h3 : 3 ≤ F.length := hF.1
  have hlen : 2 ≤ F.length := by omega
  obtain ⟨A, B, hdiam⟩ := exists_vertexDiameter (P := P) hlen hF.2.1
  exact strictSupport_of_diameter hdiam

end I45Research
end Elements
