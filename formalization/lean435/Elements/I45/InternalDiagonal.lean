module

public import Elements.I45.ProjectingSupport
public import Elements.I45.ParityTransport
public import Elements.I45.WayTransport
public import Elements.I45.TriangleParityProof

@[expose] public section


/-!
# I.45 repair — S3 projecting-cut interface and S5 geometric internal diagonal

Workstream **WS-V7-D**, checkpoint **V7-4** (`docs/PLAN-V7.md` §4).  This module carries

* the **S3 substrate**, prerequisite **P02** of `THEOREM_SPINE_PREREQUISITES.tsv`:
  `BoundaryVisible` and `VisibleVertexChord` (both already in `Elements/I45/Core.lean`),
  `simpleChord_of_visible_s3`, `internalChord_of_visible_seed_s3`;
* the **S5 spine**, rows 2–10 of `I45_REPAIR_THEOREM_SPINE.md`.

Sources (READ-ONLY research artefacts, re-proved here against the real tree per
`docs/PLAN-V7.md` §3): `i45-research/supporting/s3/I45_S3_ProjectingCutSpec.lean`,
`i45-research/supporting/s5/I45_S5_InternalDiagonalSpec.lean` and their checkpoints.

The base vocabulary those specifications assume (`OnBoundary`, `RayGeneric`, `crossings`,
`Inside`, `Outside`, `BoundaryVisible`, `ChordInside`, `VertAdj`, `NonAdjacentVertices`,
`VisibleVertexChord`, `arcFig`, `ArcSplit`, `InTri`) is supplied by
`Elements/I45/Core.lean`, and the S1/S2 substrate (`StrictSupport`, `ProjectingLevel`,
`exists_projectingVertexData_s2`; prerequisites P03/P04) by
`Elements/I45/{FiniteSupport,ProjectingSupport}.lean` — all WS-V7-A.  What is added here is
the chord/corner vocabulary the R1 checkpoint kept in its own `Triangulate` module, which is
not shipped with the handoff package and is therefore re-established below.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u v

variable {P : Type u} [ElemPlane P]

/-! ## §0  Finite edge facts (prerequisite P07)

`Elements/I45/Core.lean` imports only `Elements.Basic`, and the frozen `mem_figEdges`
lives in `Elements/BookI_45_simple.lean`, which spine row 50 will later *extend* with
canonical I.45 — importing it here would close a cycle.  The two membership facts and the
two cyclic-neighbour uniqueness facts are therefore proved here directly.
-/

omit [ElemPlane P] in
/-- AUXILIARY.  Every endpoint of an edge of `figEdgesAux first l` is an entry of `l`, except
that the second endpoint may be the closing vertex `first`. -/
theorem mem_figEdgesAux_i45 : ∀ {first : P} {l : List P} {e : P × P},
    e ∈ figEdgesAux first l → e.1 ∈ l ∧ (e.2 ∈ l ∨ e.2 = first)
  | _, [], _, he => by simp [figEdgesAux] at he
  | _, [_], e, he => by
      simp only [figEdgesAux, List.mem_singleton] at he
      subst he
      exact ⟨by simp, Or.inr rfl⟩
  | _, _ :: _ :: _, e, he => by
      simp only [figEdgesAux, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp, Or.inl (by simp)⟩
      · obtain ⟨h₁, h₂⟩ := mem_figEdgesAux_i45 he
        refine ⟨by simp [h₁], ?_⟩
        rcases h₂ with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr h

omit [ElemPlane P] in
/-- Both endpoints of a boundary edge are vertices of the figure. -/
theorem mem_figEdges' {F : Fig P} {e : P × P} (he : e ∈ figEdges F) : e.1 ∈ F ∧ e.2 ∈ F := by
  cases F with
  | nil => simp [figEdges] at he
  | cons a t =>
      obtain ⟨h₁, h₂⟩ := mem_figEdgesAux_i45 he
      refine ⟨h₁, ?_⟩
      rcases h₂ with h | h
      · exact h
      · rw [h]; simp

omit [ElemPlane P] in
/-- AUXILIARY.  In `figEdgesAux first l` the successor of an entry is determined. -/
theorem figEdgesAux_succ_unique {first : P} :
    ∀ {l : List P}, AllDistinct l → ∀ {a b c : P},
      (a, b) ∈ figEdgesAux first l → (a, c) ∈ figEdgesAux first l → b = c
  | [], _, _, _, _, ha, _ => by simp [figEdgesAux] at ha
  | [_], _, _, _, _, ha, hc => by
      simp only [figEdgesAux, List.mem_singleton, Prod.mk.injEq] at ha hc
      exact ha.2.trans hc.2.symm
  | x :: y :: t, hd, a, b, c, ha, hc => by
      simp only [figEdgesAux, List.mem_cons, Prod.mk.injEq] at ha hc
      rcases ha with ⟨rfl, rfl⟩ | ha
      · rcases hc with ⟨_, rfl⟩ | hc
        · rfl
        · exact absurd ((mem_figEdgesAux_i45 hc).1) (fun h => hd.1 _ h rfl)
      · rcases hc with ⟨rfl, rfl⟩ | hc
        · exact absurd ((mem_figEdgesAux_i45 ha).1) (fun h => hd.1 _ h rfl)
        · exact figEdgesAux_succ_unique hd.2 ha hc

omit [ElemPlane P] in
/-- In a figure whose vertices are pairwise distinct a vertex has at most one successor. -/
theorem figEdges_succ_unique {F : Fig P} (hd : AllDistinct F) {a b c : P}
    (hb : (a, b) ∈ figEdges F) (hc : (a, c) ∈ figEdges F) : b = c := by
  cases F with
  | nil => simp [figEdges] at hb
  | cons x t => exact figEdgesAux_succ_unique (l := x :: t) hd hb hc

omit [ElemPlane P] in
/-- AUXILIARY.  The second endpoint of an edge of `figEdgesAux first l` is a non-initial
entry of `l`, or the closing vertex `first`. -/
theorem figEdgesAux_snd {first : P} :
    ∀ {l : List P} {e : P × P}, e ∈ figEdgesAux first l → e.2 ∈ l.tail ∨ e.2 = first
  | [], _, he => by simp [figEdgesAux] at he
  | [_], e, he => by
      simp only [figEdgesAux, List.mem_singleton] at he
      exact Or.inr (by rw [he])
  | _ :: y :: _, e, he => by
      simp only [figEdgesAux, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl (by simp)
      · rcases figEdgesAux_snd he with h | h
        · exact Or.inl (by simpa using List.mem_cons_of_mem y h)
        · exact Or.inr h

omit [ElemPlane P] in
/-- AUXILIARY.  In `figEdgesAux first l`, with `first` distinct from every non-initial entry
of `l`, the predecessor of a point is determined. -/
theorem figEdgesAux_pred_unique {first : P} :
    ∀ {l : List P}, AllDistinct l → (∀ x ∈ l.tail, first ≠ x) → ∀ {a b c : P},
      (a, c) ∈ figEdgesAux first l → (b, c) ∈ figEdgesAux first l → a = b
  | [], _, _, _, _, _, ha, _ => by simp [figEdgesAux] at ha
  | [_], _, _, _, _, _, ha, hb => by
      simp only [figEdgesAux, List.mem_singleton, Prod.mk.injEq] at ha hb
      exact ha.1.trans hb.1.symm
  | _ :: y :: t, hd, hf, _, _, _, ha, hb => by
      have key : ∀ {d : P}, ((d, y) ∈ figEdgesAux first (y :: t)) → False := by
        intro d hd'
        rcases figEdgesAux_snd hd' with h | h
        · exact hd.2.1 y (by simpa using h) rfl
        · exact hf y (by simp) h.symm
      simp only [figEdgesAux, List.mem_cons, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ha
      · rcases hb with ⟨rfl, _⟩ | hb
        · rfl
        · exact absurd hb key
      · rcases hb with ⟨rfl, rfl⟩ | hb
        · exact absurd ha key
        · exact figEdgesAux_pred_unique hd.2
            (fun z hz => hf z (List.mem_cons_of_mem y (by simpa using hz))) ha hb

omit [ElemPlane P] in
/-- In a figure whose vertices are pairwise distinct a vertex has at most one predecessor. -/
theorem figEdges_pred_unique {F : Fig P} (hd : AllDistinct F) {a b c : P}
    (ha : (a, c) ∈ figEdges F) (hb : (b, c) ∈ figEdges F) : a = b := by
  cases F with
  | nil => simp [figEdges] at ha
  | cons x t =>
      exact figEdgesAux_pred_unique (l := x :: t) hd (by simpa using hd.1) ha hb

omit [ElemPlane P] in
/-- AUXILIARY.  Consecutive entries of the vertex list are consecutive in `figEdgesAux`. -/
theorem mem_figEdgesAux_of_cons₂ {first a b : P} :
    ∀ (u v : List P), (a, b) ∈ figEdgesAux first (u ++ a :: b :: v)
  | [], v => by simp [figEdgesAux]
  | x :: u, v => by
      have hne : (u ++ a :: b :: v) ≠ [] := by
        cases u <;> simp
      match h : u ++ a :: b :: v, hne with
      | y :: t, _ =>
          have := mem_figEdgesAux_of_cons₂ (first := first) (a := a) (b := b) u v
          rw [h] at this
          simp only [List.cons_append]
          rw [h]
          simp only [figEdgesAux, List.mem_cons]
          exact Or.inr this

omit [ElemPlane P] in
/-- **Consecutive vertices are joined by an edge.** -/
theorem mem_figEdges_of_cons₂ {F : Fig P} {a b : P} (u v : List P)
    (h : F = u ++ a :: b :: v) : (a, b) ∈ figEdges F := by
  subst h
  cases u with
  | nil => simpa [figEdges] using mem_figEdgesAux_of_cons₂ (first := a) [] v
  | cons x u' =>
      simpa [figEdges] using
        mem_figEdgesAux_of_cons₂ (first := x) (a := a) (b := b) (x :: u') v

omit [ElemPlane P] in
/-- AUXILIARY.  The closing edge of `figEdgesAux`. -/
theorem mem_figEdgesAux_closing {first a : P} :
    ∀ (L : List P), (a, first) ∈ figEdgesAux first (L ++ [a])
  | [] => by simp [figEdgesAux]
  | x :: L => by
      have hne : (L ++ [a]) ≠ [] := by cases L <;> simp
      match h : L ++ [a], hne with
      | y :: t, _ =>
          have := mem_figEdgesAux_closing (first := first) (a := a) L
          rw [h] at this
          simp only [List.cons_append]
          rw [h]
          simp only [figEdgesAux, List.mem_cons]
          exact Or.inr this

omit [ElemPlane P] in
/-- **The last vertex is joined to the first.** -/
theorem mem_figEdges_closing {F : Fig P} {a b : P} (L : List P)
    (h : F = b :: (L ++ [a])) : (a, b) ∈ figEdges F := by
  subst h
  simpa [figEdges] using mem_figEdgesAux_closing (first := b) (a := a) (b :: L)

omit [ElemPlane P] in
/-- The project's `AllDistinct` is Lean's `List.Nodup`. -/
theorem allDistinct_iff_nodup : ∀ L : List P, AllDistinct L ↔ L.Nodup
  | [] => by simp [AllDistinct]
  | a :: t => by
      rw [List.nodup_cons]
      constructor
      · intro h
        exact ⟨fun hmem => h.1 a hmem rfl, (allDistinct_iff_nodup t).1 h.2⟩
      · intro h
        refine ⟨fun x hx hax => h.1 (hax ▸ hx), (allDistinct_iff_nodup t).2 h.2⟩

omit [ElemPlane P] in
/-- `AllDistinct` transports along a cyclic rotation. -/
theorem allDistinct_of_rot {F H : Fig P} (hrot : Rot F H) (hd : AllDistinct F) :
    AllDistinct H := by
  obtain ⟨p, s, hF, hH⟩ := hrot
  subst hF; subst hH
  rw [allDistinct_iff_nodup] at hd ⊢
  exact (List.perm_append_comm (l₁ := p) (l₂ := s)).nodup hd

omit [ElemPlane P] in
/-- A cyclic rotation preserves the vertex count. -/
theorem length_of_rot {F H : Fig P} (hrot : Rot F H) : F.length = H.length := by
  obtain ⟨p, s, hF, hH⟩ := hrot
  subst hF; subst hH
  simp [Nat.add_comm]

omit [ElemPlane P] in
/-- **Consecutive vertices of any cyclic rotation are joined by an edge.**  This is the one
rotation-invariance fact the arc recursion needs. -/
theorem mem_figEdges_of_rot_cons₂ {F : Fig P} {a b : P} {u v : List P}
    (h : Rot F (u ++ a :: b :: v)) : (a, b) ∈ figEdges F := by
  obtain ⟨p, s, hF, hH⟩ := h
  rcases List.append_eq_append_iff.mp hH with ⟨w, hs, hp⟩ | ⟨w, _, hp⟩
  · cases w with
    | nil =>
        simp only [List.nil_append] at hp
        exact mem_figEdges_of_cons₂ [] (v ++ s) (by rw [hF, ← hp, hs]; simp)
    | cons c w' =>
        simp only [List.cons_append, List.cons.injEq] at hp
        obtain ⟨rfl, hp⟩ := hp
        cases w' with
        | nil =>
            simp only [List.nil_append] at hp
            exact mem_figEdges_closing (v ++ u) (by rw [hF, ← hp, hs]; simp)
        | cons d w'' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, hp⟩ := hp
            exact mem_figEdges_of_cons₂ (p ++ u) w'' (by rw [hF, hs]; simp)
  · exact mem_figEdges_of_cons₂ w (v ++ s) (by rw [hF, hp]; simp)

/-- **The closing edge of any cyclic rotation is a boundary edge.** -/
theorem mem_figEdges_of_rot_closing {F : Fig P} {a b : P} {w : List P}
    (h : Rot F (b :: (w ++ [a]))) : (a, b) ∈ figEdges F :=
  mem_figEdges_of_rot_cons₂ (u := []) (v := w) (rot_trans h (rot_append (b :: w) [a]))

omit [ElemPlane P] in
/-- A cyclic rotation has the same vertices.

Name note: WS-V7-C's `Elements/I45/SplitEdges.lean` — which sits *above* this module in the
import order — states the same fact as `mem_of_rot`, so this one carries the `_i45` suffix
already used by `mem_figEdgesAux_i45` above.  The two are interchangeable. -/
theorem mem_of_rot_i45 {F H : Fig P} (h : Rot F H) {V : P} (hV : V ∈ H) : V ∈ F := by
  obtain ⟨p, s, hF, hH⟩ := h
  subst hF; subst hH
  rcases List.mem_append.mp hV with h | h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

omit [ElemPlane P] in
/-- A boundary edge exhibits its endpoints as adjacent vertices. -/
theorem vertAdj_of_edge {F : Fig P} {A B : P} (h : (A, B) ∈ figEdges F) : VertAdj F A B :=
  ⟨(A, B), h, Or.inl ⟨rfl, rfl⟩⟩

omit [ElemPlane P] in
/-- Vertex adjacency is symmetric. -/
theorem VertAdj.symm {F : Fig P} {A B : P} (h : VertAdj F A B) : VertAdj F B A := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, Or.symm h⟩

/-! ## §0b  Arc facts -/

omit [ElemPlane P] in
/-- The two cut points of an arc split are distinct. -/
theorem ne_of_arcSplit {F : Fig P} {X Y : P} {α β : List P}
    (harc : ArcSplit F X α Y β) (hd : AllDistinct F) : X ≠ Y :=
  (allDistinct_of_rot harc hd).1 Y (by simp)

omit [ElemPlane P] in
/-- An arc split accounts for every vertex exactly once. -/
theorem length_of_arcSplit {F : Fig P} {X Y : P} {α β : List P}
    (harc : ArcSplit F X α Y β) : F.length = α.length + β.length + 2 := by
  have h := length_of_rot harc
  simp only [List.length_cons, List.length_append] at h
  omega

omit [ElemPlane P] in
/-- The two sides incident to the tip of a consecutive corner are boundary edges. -/
theorem edges_of_earArc {F : Fig P} {X R Y : P} {β : List P}
    (harc : ArcSplit F X [R] Y β) : (X, R) ∈ figEdges F ∧ (R, Y) ∈ figEdges F := by
  exact ⟨mem_figEdges_of_rot_cons₂ (u := []) (v := Y :: β) harc,
         mem_figEdges_of_rot_cons₂ (u := [X]) (v := β) harc⟩

/-- **The ear chord is not itself a boundary edge**, once the figure has at least four
vertices. -/
theorem earChord_nonadj {F : Fig P} {X R Y : P} {β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β) (hlen : 4 ≤ F.length) :
    ¬ VertAdj F X Y := by
  have hd : AllDistinct (X :: R :: Y :: β) := allDistinct_of_rot harc hF.2.1
  have hβ : β ≠ [] := by
    have h := length_of_arcSplit harc
    intro hnil
    rw [hnil] at h
    simp at h
    omega
  obtain ⟨b, β', rfl⟩ : ∃ b β', β = b :: β' := by
    cases β with
    | nil => exact absurd rfl hβ
    | cons b β' => exact ⟨b, β', rfl⟩
  obtain ⟨hXR, _⟩ := edges_of_earArc harc
  have hYb : (Y, b) ∈ figEdges F :=
    mem_figEdges_of_rot_cons₂ (u := [X, R]) (v := β') harc
  rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hxy : (X, Y) ∈ figEdges F := by rw [← h1, ← h2]; exact he
    exact hd.2.1 Y (by simp) (figEdges_succ_unique hF.2.1 hXR hxy)
  · have hyx : (Y, X) ∈ figEdges F := by rw [← h1, ← h2]; exact he
    exact hd.1 b (by simp) (figEdges_succ_unique hF.2.1 hyx hYb)

/-! ## §1  The S3 projecting-cut interface (prerequisite P02)

`BoundaryVisible` and `VisibleVertexChord` are in `Elements/I45/Core.lean`.  What S3 adds is
the R1 corner condition and the two reductions that consume it.
-/

/-- The chord `AB` has **clean corners**: at neither endpoint is it collinear with a boundary
edge issuing from that endpoint.

This is the R1 representation condition.  S3's finding — recorded in
`S3_INTERNAL_CUT_CHECKPOINT.md` and acted on by S6 — is that its failure is a *representation*
matter (a redundant straight vertex of the child), not a failure of geometric visibility;
hence `GeometricInternalDiagonal` below is deliberately independent of it. -/
def ChordCorners (F : Fig P) (A B : P) : Prop :=
  (∀ D : P, VertAdj F A D → ¬ Collinear B A D) ∧
  (∀ D : P, VertAdj F B D → ¬ Collinear A B D)

/-- A vertex-to-vertex chord which misses the boundary and has clean corners. -/
structure SimpleChord (F : Fig P) (A B : P) : Prop where
  memA : A ∈ F
  memB : B ∈ F
  ne : A ≠ B
  nonadj : ¬ VertAdj F A B
  avoid : BoundaryVisible F A B
  corners : ChordCorners F A B

/-- A `SimpleChord` whose open segment lies in the interior of `F`. -/
structure InternalChord (F : Fig P) (A B : P) : Prop extends SimpleChord F A B where
  interior : ChordInside F A B

/-- **S3.**  Adding the R1 corner condition upgrades a boundary-visible vertex chord to a
`SimpleChord`. -/
theorem simpleChord_of_visible_s3 {F : Fig P} {A B : P}
    (h : VisibleVertexChord F A B) (hc : ChordCorners F A B) : SimpleChord F A B :=
  { memA := h.memA, memB := h.memB, ne := h.ne, nonadj := h.nonadj,
    avoid := h.avoid, corners := hc }

/--
**Local aspect constancy along a visible chord** (S3's exact local hinge).

If an open vertex-to-vertex segment is boundary-free and one of its points is `Inside`, then
every point of it is `Inside`.  This is much smaller than a global ray-parity invariance: it
compares no arbitrary rays and no arbitrary points of the plane.  S4 discharges it
(`chordInside_of_visible_transport_s4`), and phase A/B of the V7 programme carries that work.
-/
def VisibleChordInsidePrinciple (P : Type u) [ElemPlane P] : Prop :=
  ∀ (F : Fig P) (A B : P), SimpleRectilinearFig F →
    BoundaryVisible F A B →
    (∃ J : P, Btw A J B ∧ Inside F J) →
    ChordInside F A B

/-- **S3.**  Under local aspect constancy, a visible chord with an interior seed and clean
corners is an `InternalChord`.  No global Jordan or ray-parity principle occurs in this
reduction. -/
theorem internalChord_of_visible_seed_s3
    (hlocal : VisibleChordInsidePrinciple P)
    {F : Fig P} {A B : P} (hF : SimpleRectilinearFig F)
    (h : VisibleVertexChord F A B) (hc : ChordCorners F A B)
    (hseed : ∃ J : P, Btw A J B ∧ Inside F J) : InternalChord F A B :=
  { toSimpleChord := simpleChord_of_visible_s3 h hc
    interior := hlocal F A B hF h.avoid hseed }

/-- **S3, at WS-V7-A's S4 interface.**  `internalChord_of_visible_seed_s3` above uses local
aspect constancy only at a *vertex* chord, so the weaker S4 statement
`VisibleChordInsideAtI45Interface` — which S4 discharges from parity transport — suffices.
This is the form the I.45 completion path actually consumes. -/
theorem internalChord_of_visible_seed_s3_at_interface
    (hlocal : VisibleChordInsideAtI45Interface P)
    {F : Fig P} {A B : P} (hF : SimpleRectilinearFig F)
    (h : VisibleVertexChord F A B) (hc : ChordCorners F A B)
    (hseed : ∃ J : P, Btw A J B ∧ Inside F J) : InternalChord F A B :=
  { toSimpleChord := simpleChord_of_visible_s3 h hc
    interior := hlocal hF h hseed }

/-! ## §2  Spine row 2 — the geometric internal diagonal

The structure `GeometricInternalDiagonal` itself was promoted to `Elements/Axioms.lean` by
WS-V7-F (checkpoint V7-6): `Dissect.triangulated` names `CertifiedTriangulation`, whose split
case stores one, so it has to exist below `Dissect`.  It keeps this namespace and its exact
fields; only its file changed.  Everything derived *from* it stays here. -/

/-- The underlying boundary-visible vertex chord. -/
theorem GeometricInternalDiagonal.toVisibleVertexChord {F : Fig P} {A B : P}
    (h : GeometricInternalDiagonal F A B) : VisibleVertexChord F A B :=
  { memA := h.memA, memB := h.memB, ne := h.ne, nonadj := h.nonadj, avoid := h.visible }

/-- The underlying nonadjacent vertex pair. -/
theorem GeometricInternalDiagonal.toNonAdjacentVertices {F : Fig P} {A B : P}
    (h : GeometricInternalDiagonal F A B) : NonAdjacentVertices F A B :=
  { memA := h.memA, memB := h.memB, ne := h.ne, nonadj := h.nonadj }

/-- **Spine row 2**, second half.  Clean endpoints upgrade the S5 geometric certificate to
R1's `InternalChord`. -/
theorem GeometricInternalDiagonal.toInternalChord {F : Fig P} {A B : P}
    (h : GeometricInternalDiagonal F A B) (hc : ChordCorners F A B) :
    InternalChord F A B :=
  { toSimpleChord := simpleChord_of_visible_s3 h.toVisibleVertexChord hc
    interior := h.inside }

/-! ## §3  Spine rows 3–9 — the S5 corner analysis

`CornerBlocker`, `BaseLayer`, `AboveLayer` and `MaximalCornerBlocker` are prerequisite
**P06**.  The seven named principles are the exact statements of
`i45-research/supporting/s5/I45_S5_InternalDiagonalSpec.lean`, whose mathematics is settled
in `S5_INTERNAL_DIAGONAL_CHECKPOINT.md`; they are written as named `Prop`s, as the research
specification writes them, so that each can be discharged independently and none is hidden
as an axiom.

**Lean repair recorded.**  The research file declares `MaximalCornerBlocker` as
`structure … : Prop where` with *data* fields (`base : Line P`, `layer : BaseLayer base K`).
That does not elaborate — a `Prop` admits no large elimination — which is exactly the kind of
repair `docs/PLAN-V7.md` §3.2 anticipates.  It is repaired here by existentially quantifying
the data inside a genuine `Prop`, with `MaximalCornerBlocker.blocker` supplied so that the
research spelling `hK.blocker` still reads.  The statement `∃ K, MaximalCornerBlocker F X R Y K`
of row 7 is thereby preserved verbatim.
-/

/-- A blocker of the consecutive corner triangle `X R Y`: a further vertex of `F` inside it. -/
def CornerBlocker (F : Fig P) (X R Y K : P) : Prop :=
  K ∈ F ∧ K ≠ X ∧ K ≠ R ∧ K ≠ Y ∧ InTri X R Y K

/-- The consecutive corner triangle `X R Y` contains no further vertex of `F`. -/
def EmptyEar (F : Fig P) (X R Y : P) : Prop :=
  ∀ K : P, K ∈ F → K ≠ X → K ≠ R → K ≠ Y → ¬ InTri X R Y K

/-- `EmptyEar` is exactly the absence of an S5 blocker. -/
theorem emptyEar_iff_no_cornerBlocker {F : Fig P} {X R Y : P} :
    EmptyEar F X R Y ↔ ¬ ∃ K, CornerBlocker F X R Y K := by
  constructor
  · rintro h ⟨K, hKF, hKX, hKR, hKY, hKt⟩
    exact h K hKF hKX hKR hKY hKt
  · intro h K hKF hKX hKR hKY hKt
    exact h ⟨K, hKF, hKX, hKR, hKY, hKt⟩

/-- A base-parallel layer through a blocker.  The base itself is allowed when `K` lies on
it. -/
structure BaseLayer (base : Line P) (K : P) where
  /-- the layer -/
  line : Line P
  /-- the blocker lies on it -/
  K_on : On K line
  /-- it is the base itself, or parallel to the base -/
  eq_or_parallel : line = base ∨ Parallel line base

/-- `W` is strictly closer to the corner tip `R` than the layer through `K`. -/
def AboveLayer {base : Line P} {K : P} (R : P) (k : BaseLayer base K) (W : P) : Prop :=
  SameSide k.line R W

/-- **Spine row 7's certificate.**  A blocker on a parallel layer with no blocker strictly
above it toward the tip. -/
def MaximalCornerBlocker (F : Fig P) (X R Y K : P) : Prop :=
  CornerBlocker F X R Y K ∧
    ∃ base : Line P, On X base ∧ On Y base ∧
      ∃ layer : BaseLayer base K,
        ∀ W : P, CornerBlocker F X R Y W → ¬ AboveLayer R layer W

/-- A maximal-layer certificate is in particular a blocker. -/
theorem MaximalCornerBlocker.blocker {F : Fig P} {X R Y K : P}
    (h : MaximalCornerBlocker F X R Y K) : CornerBlocker F X R Y K := h.1

/-- **Spine row 3.**  S5-L1/L2: the projecting slice through a point of the corner triangle
lies between the two incident-side intersections, and is `Inside` by a one-crossing ray on
the projecting line. -/
def ProjectingSliceSeedPrinciple (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y Z : P} {β : List P} (hlev : ProjectingLevel F R),
    SimpleRectilinearFig F → ArcSplit F X [R] Y β → InTri X R Y Z →
    Sep hlev.line R Z → ∃ J, Btw R J Z ∧ Inside F J

/-- **Spine row 4.**  S5-L3: the endpoint-free form of S4's local parity transport. -/
def LocalSegmentInsideTransport (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {J Z : P}, SimpleRectilinearFig F →
    Inside F J → ¬ OnBoundary F Z →
    (∀ Q, Btw J Q Z → ¬ OnBoundary F Q) → Inside F Z

/-- **Spine row 5.**  S5-L4: an empty corner triangle contains no foreign boundary arc in its
interior — T1 plus the triangle-exit/Pasch argument. -/
def EmptyEarRadialClearance (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y Z J : P} {β : List P}, SimpleRectilinearFig F →
    4 ≤ F.length → ArcSplit F X [R] Y β → EmptyEar F X R Y →
    Btw X Z Y → Btw R J Z → ∀ Q, Btw J Q Z → ¬ OnBoundary F Q

/-- **Spine row 6.**  S5-L5: at a projecting/extreme corner, T1 plus a projecting slice makes
an empty ear geometrically internal. -/
def EmptyExtremeEarInside (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y : P} {β : List P}, SimpleRectilinearFig F → 4 ≤ F.length →
    ArcSplit F X [R] Y β → EmptyEar F X R Y → ProjectingLevel F R →
    ChordInside F X Y

/-- **Spine row 7.**  S5-L6–L8: a nonempty finite blocker family has a member on a parallel
layer with no blocker strictly above it toward `R`. -/
def MaximalLayerExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y : P} {β : List P}, SimpleRectilinearFig F →
    ArcSplit F X [R] Y β → (∃ K, CornerBlocker F X R Y K) →
    ∃ K, MaximalCornerBlocker F X R Y K

/-- **Spine row 8.**  S5-L9/L10: the maximal-layer blocker is boundary-visible from the
tip. -/
def MaximalLayerVisibility (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y K : P} {β : List P}, SimpleRectilinearFig F →
    ArcSplit F X [R] Y β → MaximalCornerBlocker F X R Y K →
    BoundaryVisible F R K

/-- **Spine row 9.**  S5-L11: a visible blocked chord obtains `ChordInside` from the
projecting seed and S4 transport. -/
def BlockedDiagonalInside (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y K : P} {β : List P}, SimpleRectilinearFig F →
    ArcSplit F X [R] Y β → MaximalCornerBlocker F X R Y K → ProjectingLevel F R →
    BoundaryVisible F R K → ChordInside F R K

/-! ## §4  Spine row 10 — the geometric internal diagonal exists -/

/-- **Spine row 10.**  S5's final geometric target, intentionally independent of
`ChordCorners`: every accepted simple figure of at least four vertices has a genuine internal
diagonal. -/
def GeometricInternalDiagonalExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ F : Fig P, SimpleRectilinearFig F → 4 ≤ F.length →
    ∃ A B, GeometricInternalDiagonal F A B

/-- The S2 projecting-vertex package: some cyclic vertex `R` of an accepted simple figure
carries both its consecutive corner data and a projecting cross-section.

This is prerequisite **P04**'s output; it is named so that the row-10 assembly can be stated
and audited independently of the S1/S2 construction.  It is *not* an S5 principle, and it is
DISCHARGED below by WS-V7-A's `exists_projectingVertexData_s2`. -/
def ProjectingVertexDataExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P}, SimpleRectilinearFig F →
    ∃ R X Y : P, ∃ β : List P, ArcSplit F X [R] Y β ∧ Nonempty (ProjectingLevel F R)

/-- T1 of the audited R4f checkpoint (`avoid_of_emptyEar`): the base of an *empty* consecutive
corner triangle misses the whole polygon boundary.

Like `ProjectingVertexDataExists` this is a *base-layer* obligation rather than an S5
principle: the R1/R4f `Triangulate` module that proves it is not shipped with the handoff
package (`CHECKPOINT_AUDIT.md` §A records the proof as `LEAN_PROVED` there, using
`ElemPlane.pasch` once). -/
def EmptyEarChordVisible (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y : P} {β : List P}, SimpleRectilinearFig F →
    ArcSplit F X [R] Y β → 4 ≤ F.length → EmptyEar F X R Y →
    BoundaryVisible F X Y

/-- A foreign blocker at the consecutive corner cannot be adjacent to the tip `R`: the only
predecessor and successor of `R` on the boundary are `X` and `Y`. -/
theorem blocker_not_adjacent_tip_s5 {F : Fig P} {X R Y K : P} {β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β)
    (hK : CornerBlocker F X R Y K) : ¬ VertAdj F R K := by
  obtain ⟨hXR, hRY⟩ := edges_of_earArc harc
  rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hRK : (R, K) ∈ figEdges F := by rw [← h1, ← h2]; exact he
    exact hK.2.2.2.1 (figEdges_succ_unique hF.2.1 hRK hRY)
  · have hKR : (K, R) ∈ figEdges F := by rw [← h1, ← h2]; exact he
    exact hK.2.1 (figEdges_pred_unique hF.2.1 hKR hXR)

/--
**Spine row 10.**  Once the S5 implementation principles are discharged — together with the
two base-layer obligations `ProjectingVertexDataExists` (S2, prerequisite P04) and
`EmptyEarChordVisible` (R4f T1) that the shipped S5 specification silently assumes were
already installed — the geometric internal diagonal exists for every non-triangular accepted
simple figure.

This theorem is pure assembly: it contains no hidden triangulation premise, no `TwoRegion`,
no Jordan data, and no supplied chord.
-/
theorem geometricInternalDiagonalExists_of_s5_principles
    (hData : ProjectingVertexDataExists P)
    (hT1 : EmptyEarChordVisible P)
    (hEmpty : EmptyExtremeEarInside P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P)
    (hBlocked : BlockedDiagonalInside P) : GeometricInternalDiagonalExists P := by
  intro F hF hlen
  obtain ⟨R, X, Y, β, harc, ⟨hlev⟩⟩ := hData hF
  obtain ⟨hXR, hRY⟩ := edges_of_earArc harc
  by_cases hempty : EmptyEar F X R Y
  · refine ⟨X, Y, ?_⟩
    exact
      { memA := (mem_figEdges' hXR).1
        memB := (mem_figEdges' hRY).2
        ne := ne_of_arcSplit harc hF.2.1
        nonadj := earChord_nonadj hF harc hlen
        visible := hT1 hF harc hlen hempty
        inside := hEmpty hF hlen harc hempty hlev }
  · have hblock : ∃ K, CornerBlocker F X R Y K := by
      by_contra hnone
      exact hempty ((emptyEar_iff_no_cornerBlocker (F := F) (X := X) (R := R) (Y := Y)).2 hnone)
    obtain ⟨K, hK⟩ := hMax hF harc hblock
    have hvis : BoundaryVisible F R K := hVis hF harc hK
    have hin : ChordInside F R K := hBlocked hF harc hK hlev hvis
    refine ⟨R, K, ?_⟩
    exact
      { memA := (mem_figEdges' hXR).2
        memB := hK.blocker.1
        ne := fun h => hK.blocker.2.2.1 h.symm
        nonadj := blocker_not_adjacent_tip_s5 hF harc hK.blocker
        visible := hvis
        inside := hin }

/-- **Prerequisite P04 discharged.**  WS-V7-A's S1/S2 substrate supplies the projecting-vertex
package outright, so the first of the two base-layer obligations of the row-10 assembly is
not an obligation at all. -/
theorem projectingVertexDataExists
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    ProjectingVertexDataExists P :=
  fun hF => exists_projectingVertexData_s2 hF

/-- **Spine row 10, with P04 discharged.**  Only the R4f T1 visibility fact and the four S5
principles remain between the frozen tree and the internal-diagonal existence theorem. -/
theorem geometricInternalDiagonalExists_of_s5_principles_of_t1
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hT1 : EmptyEarChordVisible P)
    (hEmpty : EmptyExtremeEarInside P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P)
    (hBlocked : BlockedDiagonalInside P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_s5_principles
    projectingVertexDataExists hT1 hEmpty hMax hVis hBlocked

/-! ## §5  Pure corner geometry, and the R4f **T1** theorem `avoid_of_emptyEar`

The R1/R4f `Triangulate` module which proves T1 (`CHECKPOINT_AUDIT.md` §A: verdict
`LEAN_PROVED`, "uses `ElemPlane.pasch` once and no numbered proposition, parallelism,
coordinates, area, or angle interface") is not shipped with the handoff package.  This section
re-proves it against the real tree, at the same ambient assumption `[ElemPlane P]` — `ElemDim P`
is derived locally from the accepted figure, exactly as the audit records.

`ElemPlane.pasch` enters once, through `Elements.sameSide_trans_noncol`, which every use of
`sameSide_trans` below goes through; no other separation primitive is invoked.
-/

/-! ### §5.1  Elementary facts about the corner triple -/

/-- The three vertices of a consecutive corner are pairwise distinct. -/
theorem ne_of_earArc {F : Fig P} {X R Y : P} {β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β) :
    X ≠ R ∧ R ≠ Y ∧ X ≠ Y := by
  have hd : AllDistinct (X :: R :: Y :: β) := allDistinct_of_rot harc hF.2.1
  exact ⟨hd.1 R (by simp), hd.2.1 Y (by simp), hd.1 Y (by simp)⟩

/-- **The two sides at the tip of a consecutive corner are not collinear.**  This is the third
clause of the frozen `SimpleRectilinearFig` at the edge pair `XR`, `RY`. -/
theorem noncollinear_of_earArc {F : Fig P} {X R Y : P} {β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β) : ¬ Collinear X R Y := by
  obtain ⟨hXR, hRY⟩ := edges_of_earArc harc
  obtain ⟨-, -, hXY⟩ := ne_of_earArc hF harc
  exact hF.2.2.1 _ hXR _ hRY rfl (fun h => hXY h.symm)

/-- A genuine corner supplies the plane-dimension class outright. -/
theorem elemDim_of_not_collinear {A B C : P} (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (h : ¬ Collinear A B C) : ElemDim P :=
  ⟨⟨A, B, C, hAB, hBC, hAC, h⟩⟩

/-- **Points of the open base lie in the closed corner triangle.** -/
theorem inTri_of_btw_base {X R Y Z : P} (hnc : ¬ Collinear X R Y) (hZ : Btw X Z Y) :
    InTri X R Y Z := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hX hR
    exact Or.inr (sameSide_symm
      (sameSide_of_btw_end (ElemPlane.btw_symm hZ) hX (fun hY => hnc ⟨l, hX, hR, hY⟩)))
  · intro l hR hY
    exact Or.inr (sameSide_symm
      (sameSide_of_btw_end hZ hY (fun hX => hnc ⟨l, hX, hR, hY⟩)))
  · intro l hY hX
    exact Or.inl (onMid_of_btw hZ hX hY)

/-! ### §5.2  The strict triangle-exit lemma

The S3/S5 `TriangleExitPrinciple`, in exactly the strict form the visibility arguments need: a
segment from a point of the open base to a point on the tip's side of the base which is *not*
in the closed corner triangle meets one of the two tip-incident closed sides. -/

/-- AUXILIARY.  One half of the triangle-exit lemma: the case in which the far point is cut off
from `Y` by the side line `XR`. -/
theorem exit_of_sep_side [ElemDim P] {X R Y Z A : P} {b p q : Line P}
    (hnc : ¬ Collinear X R Y)
    (hXb : On X b) (hYb : On Y b) (hXp : On X p) (hRp : On R p)
    (hRq : On R q) (hYq : On Y q)
    (hZ : Btw X Z Y) (hAR : SameSide b A R) (hsep : Sep p Y A) :
    ∃ W : P, Btw Z W A ∧ (OnSegment X R W ∨ OnSegment R Y W) := by
  have hAb : ¬ On A b := hAR.1
  have hXY : X ≠ Y := ne₁₃_of_btw hZ
  have hZb : On Z b := onMid_of_btw hZ hXb hYb
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
  have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
  have hXR : X ≠ R := fun h => hRb (h ▸ hXb)
  have hRY : R ≠ Y := fun h => hRb (h ▸ hYb)
  have hpb : p ≠ b := fun h => hYp (h ▸ hYb)
  have hpq : p ≠ q := fun h => hXq (h ▸ hXp)
  have hZY : SameSide p Z Y := sameSide_of_btw_end (ElemPlane.btw_symm hZ) hXp hYp
  have hZp : ¬ On Z p := hZY.1
  have hZX : SameSide q Z X := sameSide_of_btw_end hZ hYq hXq
  have hZq : ¬ On Z q := hZX.1
  have hZA : Sep p Z A :=
    sep_symm (sep_of_sep_of_sameSide (sep_symm hsep) (sameSide_symm hZY))
  obtain ⟨-, -, W, hWp, hZWA⟩ := hZA
  have hWb : ¬ On W b := by
    intro hWb
    have hWX : W = X := by
      by_contra hne
      exact hpb (ElemPlane.line_unique hne hWp hXp hWb hXb)
    exact hAb (on₃_of_btw (hWX ▸ hZWA) hZb hXb)
  have hWA : SameSide b W A :=
    sameSide_of_btw_end (ElemPlane.btw_symm hZWA) hZb hAb
  have hWR : SameSide b W R := sameSide_trans hWA hAR
  by_cases hWReq : W = R
  · exact ⟨W, hZWA, Or.inl (Or.inr (Or.inl hWReq))⟩
  have hWX : W ≠ X := fun h => hWb (h ▸ hXb)
  rcases ElemPlane.btw_total hXp hRp hWp hXR (Ne.symm hWReq) (Ne.symm hWX)
    with hXRW | hRXW | hXWR
  · -- `W` lies beyond the tip on the side line `XR`; the segment then crosses `RY`.
    have hWq : ¬ On W q := fun h => hpq (ElemPlane.line_unique hWReq hWp hRp h hRq)
    have hXW : Sep q X W := sep_of_btw hRq hXq hWq hXRW
    have hZW : Sep q Z W :=
      sep_symm (sep_of_sep_of_sameSide (sep_symm hXW) (sameSide_symm hZX))
    obtain ⟨-, -, V, hVq, hZVW⟩ := hZW
    have hZVA : Btw Z V A := btw_outer hZVW hZWA
    have hVW : SameSide b V W :=
      sameSide_of_btw_end (ElemPlane.btw_symm hZVW) hZb hWb
    have hVb : ¬ On V b := hVW.1
    have hVR : SameSide b V R := sameSide_trans hVW hWR
    by_cases hVReq : V = R
    · exact ⟨V, hZVA, Or.inr (Or.inl hVReq)⟩
    have hVY : V ≠ Y := fun h => hVb (h ▸ hYb)
    rcases ElemPlane.btw_total hYq hRq hVq (Ne.symm hRY) (Ne.symm hVReq) (Ne.symm hVY)
      with hYRV | hRYV | hYVR
    · exfalso
      have hVp : ¬ On V p := fun h => hpq (ElemPlane.line_unique hVReq h hRp hVq hRq)
      have hsepYV : Sep p Y V := sep_of_btw hRp hYp hVp hYRV
      have hVZ : SameSide p V Z := sameSide_of_btw_end hZVW hWp hZp
      exact (sameSide_symm (sameSide_trans hVZ hZY)).2.2 hsepYV.2.2
    · exact absurd hRYV (fun h => (sameSide_symm hVR).2.2 ⟨Y, hYb, h⟩)
    · exact ⟨V, hZVA, Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hYVR)))⟩
  · exact absurd hRXW (fun h => (sameSide_symm hWR).2.2 ⟨X, hXb, h⟩)
  · exact ⟨W, hZWA, Or.inl (Or.inr (Or.inr hXWR))⟩

/-- **Strict triangle exit.**  A point of the open base `XY` and a point `A` strictly on the
tip's side of the base which is not in the closed corner triangle are joined by a segment
meeting one of the two closed tip-incident sides `XR`, `RY`. -/
theorem exit_of_not_inTri [ElemDim P] {X R Y Z A : P} {b : Line P}
    (hnc : ¬ Collinear X R Y) (hXb : On X b) (hYb : On Y b)
    (hZ : Btw X Z Y) (hAR : SameSide b A R) (hA : ¬ InTri X R Y A) :
    ∃ W : P, Btw Z W A ∧ (OnSegment X R W ∨ OnSegment R Y W) := by
  have hXY : X ≠ Y := ne₁₃_of_btw hZ
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hXR : X ≠ R := fun h => hRb (h ▸ hXb)
  have hRY : R ≠ Y := fun h => hRb (h ▸ hYb)
  obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
  obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 hRY
  have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
  have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
  by_cases hsepp : Sep p Y A
  · -- the far point is cut off from `Y` by the side line `XR`
    exact exit_of_sep_side hnc hXb hYb hXp hRp hRq hYq hZ hAR hsepp
  by_cases hsepq : Sep q X A
  · -- the far point is cut off from `X` by the side line `RY`
    obtain ⟨W, hW, hside⟩ :=
      exit_of_sep_side (X := Y) (R := R) (Y := X) (b := b) (p := q) (q := p)
        (fun h => hnc ⟨h.choose, h.choose_spec.2.2, h.choose_spec.2.1, h.choose_spec.1⟩)
        hYb hXb hYq hRq hRp hXp (ElemPlane.btw_symm hZ) hAR hsepq
    refine ⟨W, hW, ?_⟩
    rcases hside with h | h
    · exact Or.inr (onSegment_symm h)
    · exact Or.inl (onSegment_symm h)
  -- neither side line cuts the far point off: it is in the closed corner triangle after all
  refine absurd ⟨?_, ?_, ?_⟩ hA
  · intro l hXl hRl
    have hlp : l = p := ElemPlane.line_unique hXR hXl hRl hXp hRp
    rw [hlp]
    by_cases hAp : On A p
    · exact Or.inl hAp
    · rcases sameSide_or_sep hYp hAp with h | h
      · exact Or.inr h
      · exact absurd h hsepp
  · intro l hRl hYl
    have hlq : l = q := ElemPlane.line_unique hRY hRl hYl hRq hYq
    rw [hlq]
    by_cases hAq : On A q
    · exact Or.inl hAq
    · rcases sameSide_or_sep hXq hAq with h | h
      · exact Or.inr h
      · exact absurd h hsepq
  · intro l hYl hXl
    have hlb : l = b := ElemPlane.line_unique hXY hXl hYl hXb hYb
    rw [hlb]
    exact Or.inr (sameSide_symm hAR)

/-! ### §5.3  The one-dimensional crossing analysis

When the offending boundary edge lies *along* the base line no triangle geometry is available;
the configuration is settled by line order alone. -/

/-- **Two open segments of one line which share an interior point.**  Either an endpoint of one
lies strictly inside the other, or the two segments have the same endpoints. -/
theorem base_crossing_cases [ElemDim P] {g : Line P} {X Y Z A B : P}
    (hXg : On X g) (hYg : On Y g) (hAg : On A g) (_hBg : On B g)
    (hXZY : Btw X Z Y) (hAZB : Btw A Z B) :
    Btw X A Y ∨ Btw X B Y ∨ Btw A X B ∨ Btw A Y B ∨ (A = X ∧ B = Y) ∨ (A = Y ∧ B = X) := by
  have hZg : On Z g := onMid_of_btw hXZY hXg hYg
  have hXZ : X ≠ Z := ne₁₂_of_btw hXZY
  have hZY : Z ≠ Y := ne₂₃_of_btw hXZY
  have hXY : X ≠ Y := ne₁₃_of_btw hXZY
  have hAZ : A ≠ Z := ne₁₂_of_btw hAZB
  have hZB : Z ≠ B := ne₂₃_of_btw hAZB
  by_cases hAX : A = X
  · subst hAX
    by_cases hBY : B = Y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hBY⟩))))
    · rcases onRay_of_btw_of_btw hAZB hXZY with h | h | h | h
      · exact absurd h.symm hZY
      · exact absurd h.symm hBY
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm h)
            (ElemPlane.btw_symm hAZB))))))
      · exact Or.inr (Or.inl (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm h)
          (ElemPlane.btw_symm hXZY))))
  by_cases hAY : A = Y
  · subst hAY
    by_cases hBX : B = X
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hBX⟩))))
    · rcases onRay_of_btw_of_btw hAZB (ElemPlane.btw_symm hXZY) with h | h | h | h
      · exact absurd h hXZ
      · exact absurd h.symm hBX
      · exact Or.inr (Or.inr (Or.inl (ElemPlane.btw_symm (btw_outer
          (ElemPlane.btw_symm h) (ElemPlane.btw_symm hAZB)))))
      · exact Or.inr (Or.inl (btw_outer (ElemPlane.btw_symm h) hXZY))
  by_cases hBX : B = X
  · subst hBX
    rcases onRay_of_btw_of_btw (ElemPlane.btw_symm hAZB) hXZY with h | h | h | h
    · exact absurd h.symm hZY
    · exact absurd h.symm hAY
    · exact Or.inr (Or.inr (Or.inr (Or.inl (btw_outer (ElemPlane.btw_symm h) hAZB))))
    · exact Or.inl (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm h)
        (ElemPlane.btw_symm hXZY)))
  by_cases hBY : B = Y
  · subst hBY
    rcases onRay_of_btw_of_btw (ElemPlane.btw_symm hAZB) (ElemPlane.btw_symm hXZY)
      with h | h | h | h
    · exact absurd h hXZ
    · exact absurd h.symm hAX
    · exact Or.inr (Or.inr (Or.inl (btw_outer (ElemPlane.btw_symm h) hAZB)))
    · exact Or.inl (btw_outer (ElemPlane.btw_symm h) hXZY)
  -- the generic case: neither endpoint of the edge is `X` or `Y`
  rcases ElemPlane.btw_total hAg hZg hXg hAZ (Ne.symm hXZ) hAX with hAZX | hZAX | hAXZ
  · rcases ElemPlane.btw_total hAg hZg hYg hAZ hZY hAY with hAZY | hZAY | hAYZ
    · exfalso
      rcases onRay_of_btw_of_btw hAZY hAZX with h | h | h | h
      · exact hXZ h
      · exact hXY h
      · exact ElemPlane.btw_asymm hXZY h
      · exact ElemPlane.btw_asymm (ElemPlane.btw_symm hXZY) h
    · exact Or.inl (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hZAY)
        (ElemPlane.btw_symm hXZY)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (btw_outer hAYZ hAZB))))
  · exact Or.inl (btw_outer (ElemPlane.btw_symm hZAX) hXZY)
  · exact Or.inr (Or.inr (Or.inl (btw_outer hAXZ hAZB)))

/-! ### §5.4  T1 — `avoid_of_emptyEar` -/

/-- AUXILIARY.  The transversal case of T1: no boundary edge with one endpoint strictly on the
tip's side of the base can cross the open base of an empty consecutive corner. -/
theorem emptyEar_no_side_crossing [ElemDim P] {F : Fig P} (hF : SimpleRectilinearFig F)
    {X R Y : P} {β : List P} (harc : ArcSplit F X [R] Y β) (hempty : EmptyEar F X R Y)
    {b : Line P} (hXb : On X b) (hYb : On Y b) {A B Z : P}
    (hedge : (A, B) ∈ figEdges F ∨ (B, A) ∈ figEdges F)
    (hZ : Btw X Z Y) (hAZB : Btw A Z B) (hAR : SameSide b A R) : False := by
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  have hZb : On Z b := onMid_of_btw hZ hXb hYb
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hAb : ¬ On A b := hAR.1
  have hBb : ¬ On B b := fun h => hAb (on₃_of_btw (ElemPlane.btw_symm hAZB) h hZb)
  have hAF : A ∈ F := by
    rcases hedge with h | h
    · exact (mem_figEdges' h).1
    · exact (mem_figEdges' h).2
  have hAX : A ≠ X := fun h => hAb (h ▸ hXb)
  have hAY : A ≠ Y := fun h => hAb (h ▸ hYb)
  have hBX : B ≠ X := fun h => hBb (h ▸ hXb)
  have hBY : B ≠ Y := fun h => hBb (h ▸ hYb)
  have hAR' : A ≠ R := by
    intro hAReq
    rcases hedge with h | h
    · exact hBY (figEdges_succ_unique hF.2.1 (hAReq ▸ h) hRYe)
    · exact hBX (figEdges_pred_unique hF.2.1 (hAReq ▸ h) hXRe)
  have hBR : B ≠ R := by
    intro hBReq
    rcases hedge with h | h
    · exact hAX (figEdges_pred_unique hF.2.1 (hBReq ▸ h) hXRe)
    · exact hAY (figEdges_succ_unique hF.2.1 (hBReq ▸ h) hRYe)
  have hcl4 : ∀ f : P × P, f ∈ figEdges F →
      A ≠ f.1 → A ≠ f.2 → B ≠ f.1 → B ≠ f.2 →
      ∀ W : P, OnSegment A B W → ¬ OnSegment f.1 f.2 W := by
    intro f hf h1 h2 h3 h4 W hW
    rcases hedge with h | h
    · refine hF.2.2.2 (A, B) h f hf ?_ W hW
      rintro (hx | hx | hx | hx)
      · exact h1 hx
      · exact h2 hx
      · exact h3 hx
      · exact h4 hx
    · refine hF.2.2.2 (B, A) h f hf ?_ W (onSegment_symm hW)
      rintro (hx | hx | hx | hx)
      · exact h3 hx
      · exact h4 hx
      · exact h1 hx
      · exact h2 hx
  by_cases hAtri : InTri X R Y A
  · exact hempty A hAF hAX hAR' hAY hAtri
  obtain ⟨W, hZWA, hside⟩ := exit_of_not_inTri hnc hXb hYb hZ hAR hAtri
  have hWseg : OnSegment A B W :=
    Or.inr (Or.inr (btw_outer (ElemPlane.btw_symm hZWA) hAZB))
  rcases hside with h | h
  · exact hcl4 (X, R) hXRe hAX hAR' hBX hBR W hWseg h
  · exact hcl4 (R, Y) hRYe hAR' hAY hBR hBY W hWseg h

/--
**R4f T1, re-proved: `avoid_of_emptyEar`.**  The base of an *empty* consecutive corner triangle
misses the whole polygon boundary.

This is the theorem recorded `LEAN_PROVED` in
`i45-research/supporting/tracked-provenance/audit-r4f-checkpoint/CHECKPOINT_AUDIT.md` §A, whose
`Triangulate` module is not shipped with the handoff package.  Exactly as the audit records, the
ambient assumption is `[ElemPlane P]` alone; `ElemDim P` is derived locally from the accepted
figure, and no numbered proposition, parallel, coordinate, area or angle interface is reached.
`ElemPlane.pasch` is used once, through `Elements.sameSide_trans_noncol`.
-/
theorem avoid_of_emptyEar {F : Fig P} (hF : SimpleRectilinearFig F) {X R Y : P} {β : List P}
    (harc : ArcSplit F X [R] Y β) (hlen : 4 ≤ F.length) (hempty : EmptyEar F X R Y) :
    ∀ Z : P, Btw X Z Y → ¬ OnBoundary F Z := by
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  obtain ⟨b, hXb, hYb⟩ := ElemPlane.post_1 hXY
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hnadj : ¬ VertAdj F X Y := earChord_nonadj hF harc hlen
  intro Z hZ hbd
  obtain ⟨e, he, hOn⟩ := hbd
  have hZb : On Z b := onMid_of_btw hZ hXb hYb
  have hmem := mem_figEdges' he
  -- a vertex strictly inside the open base would be a blocker of the empty corner
  have hbase : ∀ V : P, V ∈ F → Btw X V Y → False := by
    intro V hVF hV
    refine hempty V hVF (fun h => (ne₁₂_of_btw hV) h.symm) ?_ (ne₂₃_of_btw hV)
      (inTri_of_btw_base hnc hV)
    intro h
    exact hRb (h ▸ onMid_of_btw hV hXb hYb)
  rcases hOn with hZA | hZB | hAZB
  · exact hbase Z (by rw [hZA]; exact hmem.1) hZ
  · exact hbase Z (by rw [hZB]; exact hmem.2) hZ
  by_cases hAb : On e.1 b
  · -- the offending edge lies along the base line: settled by line order alone
    have hBb : On e.2 b := on₃_of_btw hAZB hAb hZb
    have hAR' : e.1 ≠ R := fun h => hRb (h ▸ hAb)
    have hBR : e.2 ≠ R := fun h => hRb (h ▸ hBb)
    rcases base_crossing_cases hXb hYb hAb hBb hZ hAZB with h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hbase e.1 hmem.1 h
    · exact hbase e.2 hmem.2 h
    · refine hF.2.2.2 e he (X, R) hXRe ?_ X (Or.inr (Or.inr h)) (Or.inl rfl)
      rintro (hx | hx | hx | hx)
      · exact ne₁₂_of_btw h hx
      · exact hAR' hx
      · exact (ne₂₃_of_btw h) hx.symm
      · exact hBR hx
    · refine hF.2.2.2 e he (R, Y) hRYe ?_ Y (Or.inr (Or.inr h)) (Or.inr (Or.inl rfl))
      rintro (hx | hx | hx | hx)
      · exact hAR' hx
      · exact ne₁₂_of_btw h hx
      · exact hBR hx
      · exact (ne₂₃_of_btw h) hx.symm
    · exact hnadj ⟨e, he, Or.inl ⟨h1, h2⟩⟩
    · exact hnadj ⟨e, he, Or.inr ⟨h1, h2⟩⟩
  · -- the offending edge is transversal to the base line
    have hBb : ¬ On e.2 b := fun h => hAb (on₃_of_btw (ElemPlane.btw_symm hAZB) h hZb)
    rcases sameSide_or_sep hAb hRb with hs | hsep
    · exact emptyEar_no_side_crossing hF harc hempty hXb hYb (Or.inl he) hZ hAZB hs
    · have hs2 : SameSide b e.2 R :=
        sameSide_symm ⟨hRb, hBb,
          ElemPlane.two_sides hAb hRb hBb hsep.2.2 ⟨Z, hZb, hAZB⟩⟩
      exact emptyEar_no_side_crossing hF harc hempty hXb hYb (Or.inr he) hZ
        (ElemPlane.btw_symm hAZB) hs2

/-- **The R4f T1 obligation of the row-10 assembly, discharged.** -/
theorem emptyEarChordVisible : EmptyEarChordVisible P :=
  fun hF harc hlen hempty => avoid_of_emptyEar hF harc hlen hempty

/-- **Spine row 10, with P04 and R4f T1 both discharged.**  Only the four S5 principles remain
between the frozen tree and the internal-diagonal existence theorem. -/
theorem geometricInternalDiagonalExists_of_s5
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hEmpty : EmptyExtremeEarInside P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P)
    (hBlocked : BlockedDiagonalInside P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_s5_principles
    projectingVertexDataExists emptyEarChordVisible hEmpty hMax hVis hBlocked

/-! ## §6  Rows 6 and 9 reduced to the projecting slice, S4 transport and radial clearance

Spine rows 6 and 9 are the two `ChordInside` producers of the S5 layer.  Both follow the same
two-step recipe of `S5_INTERNAL_DIAGONAL_CHECKPOINT.md` §§3–4.3 — *projecting slice seed, then
transport along a boundary-free segment* — and neither adds geometry of its own.  Discharging
them here therefore removes two named principles from the row-10 assembly at the price of the
three principles they actually consume: row 3 (`ProjectingSliceSeedPrinciple`), row 4
(`LocalSegmentInsideTransport`, which *is* the S4 obligation carried by WS-V7-A) and row 5
(`EmptyEarRadialClearance`).
-/

/-- AUXILIARY.  A point between two interior points of a segment is itself interior to it. -/
theorem btw_of_btw_of_btw [ElemDim P] {R K J Z Q : P}
    (hJ : Btw R J K) (hZ : Btw R Z K) (hQ : Btw J Q Z) : Btw R Q K := by
  rcases btw_or_btw_of_onRay (ne₁₃_of_btw hJ) (onRay_of_btw_mid hJ) (onRay_of_btw_mid hZ)
      (Ne.symm (ne₁₂_of_btw hJ)) (Ne.symm (ne₁₂_of_btw hZ)) (ne₁₃_of_btw hQ) with h | h
  · exact btw_outer (ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hQ)
      (ElemPlane.btw_symm h))) hZ
  · exact btw_outer (ElemPlane.btw_symm (btw_outer hQ (ElemPlane.btw_symm h))) hJ

/-- **Spine row 6, reduced.**  At a projecting corner an empty ear is geometrically internal,
given the projecting slice seed (row 3), S4's endpoint-free transport (row 4) and the
empty-ear radial clearance (row 5).  T1 supplies the boundary avoidance. -/
theorem emptyExtremeEarInside_of_principles
    (hSeed : ProjectingSliceSeedPrinciple P)
    (hTransport : LocalSegmentInsideTransport P)
    (hClear : EmptyEarRadialClearance P) : EmptyExtremeEarInside P := by
  intro F X R Y β hF hlen harc hempty hlev Z hZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  have hXF : X ∈ F := (mem_figEdges' hXRe).1
  have hYF : Y ∈ F := (mem_figEdges' hRYe).2
  have hsepX : Sep hlev.line R X := hlev.separates X hXF hXR
  have hsepY : Sep hlev.line R Y := hlev.separates Y hYF (Ne.symm hRY)
  have hssXY : SameSide hlev.line X Y := sameSide_of_sep_of_sep hsepX hsepY
  have hssXZ : SameSide hlev.line X Z :=
    sameSide_of_btw_of_sameSide (sameSide_refl hsepX.2.1) hssXY hZ
  have hsepZ : Sep hlev.line R Z := sep_of_sep_of_sameSide hsepX hssXZ
  obtain ⟨J, hRJZ, hJin⟩ := hSeed hlev hF harc (inTri_of_btw_base hnc hZ) hsepZ
  exact hTransport hF hJin (avoid_of_emptyEar hF harc hlen hempty Z hZ)
    (hClear hF hlen harc hempty hZ hRJZ)

/-- **Spine row 9, reduced.**  A boundary-visible blocked chord from a projecting tip is
geometrically internal, given the projecting slice seed (row 3) and S4's endpoint-free
transport (row 4).  No maximality is used beyond the blocker data itself. -/
theorem blockedDiagonalInside_of_principles
    (hSeed : ProjectingSliceSeedPrinciple P)
    (hTransport : LocalSegmentInsideTransport P) : BlockedDiagonalInside P := by
  intro F X R Y K β hF harc hK hlev hvis Z hZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  have hsep : Sep hlev.line R K := hlev.separates K hK.blocker.1 hK.blocker.2.2.1
  obtain ⟨J, hRJK, hJin⟩ := hSeed hlev hF harc hK.blocker.2.2.2.2 hsep
  exact hTransport hF hJin (hvis Z hZ)
    (fun Q hQ => hvis Q (btw_of_btw_of_btw hRJK hZ hQ))

/-- **Spine row 10, with P04, T1 and both `ChordInside` principles reduced.**  What is left
between the frozen tree and the internal-diagonal existence theorem is exactly: the projecting
slice seed (row 3), S4's endpoint-free transport (row 4 — WS-V7-A's obligation), the empty-ear
radial clearance (row 5), and the two maximal-layer principles (rows 7, 8). -/
theorem geometricInternalDiagonalExists_of_s5_core
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hSeed : ProjectingSliceSeedPrinciple P)
    (hTransport : LocalSegmentInsideTransport P)
    (hClear : EmptyEarRadialClearance P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_s5
    (emptyExtremeEarInside_of_principles hSeed hTransport hClear)
    hMax hVis (blockedDiagonalInside_of_principles hSeed hTransport)

/-! ## §7  Spine row 5 — the empty corner triangle is boundary-free

T1 says the *base* of an empty consecutive corner misses the boundary; row 5 says its whole
open interior does.  Both are the same triangle-exit/Pasch argument, and §7.1 first upgrades
§5.2's exit lemma from a base point to an arbitrary interior point and to all three sides.
-/

/-! ### §7.1  Triangle exit from an interior point -/

/-- A point strictly inside all three side lines is in the closed corner triangle. -/
theorem inTri_of_interior {X R Y Q : P} {b : Line P} (hXb : On X b) (hYb : On Y b)
    (hQR : SameSide b Q R)
    (hQY : ∀ l : Line P, On X l → On R l → SameSide l Q Y)
    (hQX : ∀ l : Line P, On R l → On Y l → SameSide l Q X)
    (hXY : X ≠ Y) : InTri X R Y Q :=
  ⟨fun l hX hR => Or.inr (sameSide_symm (hQY l hX hR)),
   fun l hR hY => Or.inr (sameSide_symm (hQX l hR hY)),
   fun l hY hX => by
     rw [ElemPlane.line_unique hXY hX hY hXb hYb]
     exact Or.inr (sameSide_symm hQR)⟩

/-- Every point of the closed base is in the closed corner triangle. -/
theorem inTri_of_onSegment_base {X R Y A : P} (hnc : ¬ Collinear X R Y)
    (h : OnSegment X Y A) : InTri X R Y A := by
  rcases h with rfl | rfl | hb
  · exact ⟨fun _ hX _ => Or.inl hX,
           fun l hR hY => Or.inr (sameSide_refl (fun hA => hnc ⟨l, hA, hR, hY⟩)),
           fun _ _ hX => Or.inl hX⟩
  · exact ⟨fun l hX hR => Or.inr (sameSide_refl (fun hA => hnc ⟨l, hX, hR, hA⟩)),
           fun _ _ hY => Or.inl hY,
           fun _ hY _ => Or.inl hY⟩
  · exact inTri_of_btw_base hnc hb

/-- AUXILIARY.  **From a crossing of the side line `XR` to a crossing of a closed side.**  If
the open segment from an interior point `Q` to `A` meets the *line* `XR` at a point still on
the tip's side of the base, then it meets one of the two closed tip-incident sides. -/
theorem exit_from_side_point [ElemDim P] {X R Y Q T A : P} {b p q : Line P}
    (hnc : ¬ Collinear X R Y)
    (hXb : On X b) (hYb : On Y b) (hXp : On X p) (hRp : On R p)
    (hRq : On R q) (hYq : On Y q)
    (hQR : SameSide b Q R) (hQY : SameSide p Q Y) (hQX : SameSide q Q X)
    (hTp : On T p) (hTR : SameSide b T R) (hQTA : Btw Q T A) :
    ∃ W : P, Btw Q W A ∧ (OnSegment X R W ∨ OnSegment R Y W) := by
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
  have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
  have hXR : X ≠ R := fun h => hRb (h ▸ hXb)
  have hRY : R ≠ Y := fun h => hRb (h ▸ hYb)
  have hpq : p ≠ q := fun h => hXq (h ▸ hXp)
  by_cases hTReq : T = R
  · exact ⟨T, hQTA, Or.inl (Or.inr (Or.inl hTReq))⟩
  have hTb : ¬ On T b := hTR.1
  have hTX : T ≠ X := fun h => hTb (h ▸ hXb)
  rcases ElemPlane.btw_total hXp hRp hTp hXR (Ne.symm hTReq) (Ne.symm hTX)
    with hXRT | hRXT | hXTR
  · have hTq : ¬ On T q := fun h => hpq (ElemPlane.line_unique hTReq hTp hRp h hRq)
    have hXT : Sep q X T := sep_of_btw hRq hXq hTq hXRT
    have hQT : Sep q Q T :=
      sep_symm (sep_of_sep_of_sameSide (sep_symm hXT) (sameSide_symm hQX))
    obtain ⟨-, -, V, hVq, hQVT⟩ := hQT
    have hQVA : Btw Q V A := btw_outer hQVT hQTA
    have hVR : SameSide b V R :=
      sameSide_symm (sameSide_of_btw_of_sameSide (sameSide_symm hQR)
        (sameSide_symm hTR) hQVT)
    by_cases hVReq : V = R
    · exact ⟨V, hQVA, Or.inr (Or.inl hVReq)⟩
    have hVY : V ≠ Y := fun h => hVR.1 (h ▸ hYb)
    rcases ElemPlane.btw_total hYq hRq hVq (Ne.symm hRY) (Ne.symm hVReq) (Ne.symm hVY)
      with hYRV | hRYV | hYVR
    · exfalso
      have hVp : ¬ On V p := fun h => hpq (ElemPlane.line_unique hVReq h hRp hVq hRq)
      have hVZ : SameSide p V Q := sameSide_of_btw_end hQVT hTp hQY.1
      exact (sameSide_symm (sameSide_trans hVZ hQY)).2.2 (sep_of_btw hRp hYp hVp hYRV).2.2
    · exact absurd hRYV (fun h => (sameSide_symm hVR).2.2 ⟨Y, hYb, h⟩)
    · exact ⟨V, hQVA, Or.inr (Or.inr (Or.inr (ElemPlane.btw_symm hYVR)))⟩
  · exact absurd hRXT (fun h => (sameSide_symm hTR).2.2 ⟨X, hXb, h⟩)
  · exact ⟨T, hQTA, Or.inl (Or.inr (Or.inr hXTR))⟩

/-- The mirror image of `exit_from_side_point` at the other tip-incident side. -/
theorem exit_from_side_point' [ElemDim P] {X R Y Q T A : P} {b p q : Line P}
    (hnc : ¬ Collinear X R Y)
    (hXb : On X b) (hYb : On Y b) (hXp : On X p) (hRp : On R p)
    (hRq : On R q) (hYq : On Y q)
    (hQR : SameSide b Q R) (hQY : SameSide p Q Y) (hQX : SameSide q Q X)
    (hTq : On T q) (hTR : SameSide b T R) (hQTA : Btw Q T A) :
    ∃ W : P, Btw Q W A ∧ (OnSegment X R W ∨ OnSegment R Y W) := by
  obtain ⟨W, hW, hside⟩ :=
    exit_from_side_point (X := Y) (R := R) (Y := X) (b := b) (p := q) (q := p)
      (fun h => hnc ⟨h.choose, h.choose_spec.2.2, h.choose_spec.2.1, h.choose_spec.1⟩)
      hYb hXb hYq hRq hRp hXp hQR hQX hQY hTq hTR hQTA
  refine ⟨W, hW, ?_⟩
  rcases hside with h | h
  · exact Or.inr (onSegment_symm h)
  · exact Or.inl (onSegment_symm h)

/-- **Triangle exit from an interior point, all three sides.**  A segment from a point strictly
inside the corner triangle to a point outside it meets one of the three closed sides. -/
theorem exit_of_not_inTri_interior [ElemDim P] {X R Y Q A : P} {b : Line P}
    (hnc : ¬ Collinear X R Y) (hXb : On X b) (hYb : On Y b)
    (hQR : SameSide b Q R)
    (hQY : ∀ l : Line P, On X l → On R l → SameSide l Q Y)
    (hQX : ∀ l : Line P, On R l → On Y l → SameSide l Q X)
    (hA : ¬ InTri X R Y A) :
    ∃ W : P, Btw Q W A ∧
      (OnSegment X R W ∨ OnSegment R Y W ∨ OnSegment X Y W) := by
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hXR : X ≠ R := fun h => hRb (h ▸ hXb)
  have hRY : R ≠ Y := fun h => hRb (h ▸ hYb)
  have hXY : X ≠ Y := by
    intro h
    obtain ⟨l, hXl, hRl⟩ := ElemPlane.post_1 hXR
    exact hnc ⟨l, hXl, hRl, h ▸ hXl⟩
  obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
  obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 hRY
  have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
  have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
  have hpb : p ≠ b := fun h => hYp (h ▸ hYb)
  have hqb : q ≠ b := fun h => hXq (h ▸ hXb)
  have hQYp : SameSide p Q Y := hQY p hXp hRp
  have hQXq : SameSide q Q X := hQX q hRq hYq
  have hQb : ¬ On Q b := hQR.1
  -- the two ways of turning a crossing into a closed-side point
  have viaP : ∀ T : P, On T p → SameSide b T R → ∀ A' : P, Btw Q T A' →
      ∃ W : P, Btw Q W A' ∧ (OnSegment X R W ∨ OnSegment R Y W ∨ OnSegment X Y W) := by
    intro T hTp hTR A' hQTA
    obtain ⟨W, hW, hs⟩ :=
      exit_from_side_point hnc hXb hYb hXp hRp hRq hYq hQR hQYp hQXq hTp hTR hQTA
    rcases hs with h | h
    · exact ⟨W, hW, Or.inl h⟩
    · exact ⟨W, hW, Or.inr (Or.inl h)⟩
  have viaQ : ∀ T : P, On T q → SameSide b T R → ∀ A' : P, Btw Q T A' →
      ∃ W : P, Btw Q W A' ∧ (OnSegment X R W ∨ OnSegment R Y W ∨ OnSegment X Y W) := by
    intro T hTq hTR A' hQTA
    obtain ⟨W, hW, hs⟩ :=
      exit_from_side_point' hnc hXb hYb hXp hRp hRq hYq hQR hQYp hQXq hTq hTR hQTA
    rcases hs with h | h
    · exact ⟨W, hW, Or.inl h⟩
    · exact ⟨W, hW, Or.inr (Or.inl h)⟩
  -- a base-line point beyond `X` (resp. `Y`) forces a crossing of `XR` (resp. `RY`)
  have beyondX : ∀ V : P, On V b → Btw V X Y → ∀ A' : P, Btw Q V A' ∨ V = A' →
      ∃ W : P, Btw Q W A' ∧ (OnSegment X R W ∨ OnSegment R Y W ∨ OnSegment X Y W) := by
    intro V hVb hVXY A' hVA
    have hVX : V ≠ X := fun h => ne₁₂_of_btw hVXY h
    have hVp : ¬ On V p := fun h => hpb (ElemPlane.line_unique hVX h hXp hVb hXb)
    have hsep : Sep p Q V :=
      sep_symm (sep_of_sep_of_sameSide (sep_of_btw hXp hVp hYp hVXY) (sameSide_symm hQYp))
    obtain ⟨-, -, T, hTp, hQTV⟩ := hsep
    have hTR : SameSide b T R :=
      sameSide_trans (sameSide_of_btw_end hQTV hVb hQb) hQR
    rcases hVA with h | h
    · exact viaP T hTp hTR A' (btw_outer hQTV h)
    · exact viaP T hTp hTR A' (h ▸ hQTV)
  have beyondY : ∀ V : P, On V b → Btw X Y V → ∀ A' : P, Btw Q V A' ∨ V = A' →
      ∃ W : P, Btw Q W A' ∧ (OnSegment X R W ∨ OnSegment R Y W ∨ OnSegment X Y W) := by
    intro V hVb hXYV A' hVA
    have hVY : V ≠ Y := fun h => (ne₂₃_of_btw hXYV) h.symm
    have hVq : ¬ On V q := fun h => hqb (ElemPlane.line_unique hVY h hYq hVb hYb)
    have hsep : Sep q Q V :=
      sep_symm (sep_of_sep_of_sameSide (sep_of_btw hYq hVq hXq (ElemPlane.btw_symm hXYV))
        (sameSide_symm hQXq))
    obtain ⟨-, -, T, hTq, hQTV⟩ := hsep
    have hTR : SameSide b T R :=
      sameSide_trans (sameSide_of_btw_end hQTV hVb hQb) hQR
    rcases hVA with h | h
    · exact viaQ T hTq hTR A' (btw_outer hQTV h)
    · exact viaQ T hTq hTR A' (h ▸ hQTV)
  by_cases hAb : On A b
  · -- the far point is on the base line, hence outside the closed base segment
    have hAX : A ≠ X :=
      fun h => hA (by rw [h]; exact inTri_of_onSegment_base hnc (Or.inl rfl))
    have hAY : A ≠ Y :=
      fun h => hA (by rw [h]; exact inTri_of_onSegment_base hnc (Or.inr (Or.inl rfl)))
    rcases ElemPlane.btw_total hXb hAb hYb (Ne.symm hAX) hAY hXY with h | h | h
    · exact absurd (inTri_of_onSegment_base hnc (Or.inr (Or.inr h))) hA
    · exact beyondX A hAb h A (Or.inr rfl)
    · exact beyondY A hAb h A (Or.inr rfl)
  by_cases hAR : SameSide b A R
  · -- the far point is on the tip's side of the base
    by_cases hsepp : Sep p Y A
    · have hsep : Sep p Q A :=
        sep_symm (sep_of_sep_of_sameSide (sep_symm hsepp) (sameSide_symm hQYp))
      obtain ⟨-, -, T, hTp, hQTA⟩ := hsep
      exact viaP T hTp
        (sameSide_symm (sameSide_of_btw_of_sameSide (sameSide_symm hQR)
          (sameSide_symm hAR) hQTA)) A hQTA
    by_cases hsepq : Sep q X A
    · have hsep : Sep q Q A :=
        sep_symm (sep_of_sep_of_sameSide (sep_symm hsepq) (sameSide_symm hQXq))
      obtain ⟨-, -, T, hTq, hQTA⟩ := hsep
      exact viaQ T hTq
        (sameSide_symm (sameSide_of_btw_of_sameSide (sameSide_symm hQR)
          (sameSide_symm hAR) hQTA)) A hQTA
    refine absurd ⟨?_, ?_, ?_⟩ hA
    · intro l hXl hRl
      rw [ElemPlane.line_unique hXR hXl hRl hXp hRp]
      by_cases hAp : On A p
      · exact Or.inl hAp
      · rcases sameSide_or_sep hYp hAp with h | h
        · exact Or.inr h
        · exact absurd h hsepp
    · intro l hRl hYl
      rw [ElemPlane.line_unique hRY hRl hYl hRq hYq]
      by_cases hAq : On A q
      · exact Or.inl hAq
      · rcases sameSide_or_sep hXq hAq with h | h
        · exact Or.inr h
        · exact absurd h hsepq
    · intro l hYl hXl
      rw [ElemPlane.line_unique hXY hXl hYl hXb hYb]
      exact Or.inr (sameSide_symm hAR)
  -- the far point is strictly beyond the base line
  have hsepbA : Sep b Q A := by
    rcases sameSide_or_sep hQb hAb with h | h
    · exact absurd (sameSide_trans (sameSide_symm h) hQR) hAR
    · exact h
  obtain ⟨-, -, V, hVb, hQVA⟩ := hsepbA
  by_cases hVX : V = X
  · exact ⟨V, hQVA, Or.inl (Or.inl hVX)⟩
  by_cases hVY : V = Y
  · exact ⟨V, hQVA, Or.inr (Or.inr (Or.inr (Or.inl hVY)))⟩
  rcases ElemPlane.btw_total hXb hVb hYb (Ne.symm hVX) hVY hXY with h | h | h
  · exact ⟨V, hQVA, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact beyondX V hVb h A (Or.inl hQVA)
  · exact beyondY V hVb h A (Or.inl hQVA)

/-! ### §7.2  The interior of an empty corner triangle is boundary-free -/

/-- A point of a closed segment lies on any line through its endpoints. -/
theorem on_of_onSegment {U V W : P} {g : Line P} (hU : On U g) (hV : On V g)
    (h : OnSegment U V W) : On W g := by
  rcases h with rfl | rfl | hb
  · exact hU
  · exact hV
  · exact onMid_of_btw hb hU hV

/--
**The open corner triangle of an *empty* consecutive corner contains no boundary point.**

This is T1's interior counterpart, and the exact geometric content of spine row 5: exit
through the two tip-incident sides is blocked by simple-polygon edge disjointness, exit
through the base is blocked by T1, and stopping inside is blocked by `EmptyEar`.
-/
theorem emptyEar_interior_boundaryFree [ElemDim P] {F : Fig P}
    (hF : SimpleRectilinearFig F) {X R Y : P} {β : List P} (harc : ArcSplit F X [R] Y β)
    (hlen : 4 ≤ F.length) (hempty : EmptyEar F X R Y) {b : Line P}
    (hXb : On X b) (hYb : On Y b) {Q : P} (hQR : SameSide b Q R)
    (hQY : ∀ l : Line P, On X l → On R l → SameSide l Q Y)
    (hQX : ∀ l : Line P, On R l → On Y l → SameSide l Q X) :
    ¬ OnBoundary F Q := by
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  have hnadj : ¬ VertAdj F X Y := earChord_nonadj hF harc hlen
  obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
  obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 (Ne.symm hRY.symm)
  have hQb : ¬ On Q b := hQR.1
  have hQp : ¬ On Q p := (hQY p hXp hRp).1
  have hQq : ¬ On Q q := (hQX q hRq hYq).1
  have hQXv : Q ≠ X := fun h => hQb (h ▸ hXb)
  have hQYv : Q ≠ Y := fun h => hQb (h ▸ hYb)
  have hQRv : Q ≠ R := fun h => hQp (h ▸ hRp)
  have hQtri : InTri X R Y Q := inTri_of_interior hXb hYb hQR hQY hQX hXY
  rintro ⟨e, he, hOn⟩
  have hmem := mem_figEdges' he
  rcases hOn with hQA | hQB | hAQB
  · exact hempty Q (by rw [hQA]; exact hmem.1) hQXv hQRv hQYv hQtri
  · exact hempty Q (by rw [hQB]; exact hmem.2) hQXv hQRv hQYv hQtri
  -- the offending edge crosses the interior at `Q`
  have hee : e.1 ≠ e.2 := ne₁₃_of_btw hAQB
  obtain ⟨m, hem₁, hem₂⟩ := ElemPlane.post_1 hee
  have hQm : On Q m := onMid_of_btw hAQB hem₁ hem₂
  have hA_ne_R : e.1 ≠ R := by
    intro h
    have : e.2 = Y := figEdges_succ_unique hF.2.1 (h ▸ he) hRYe
    exact hQq (onMid_of_btw (by rw [← h, ← this]; exact hAQB) hRq hYq)
  have hB_ne_R : e.2 ≠ R := by
    intro h
    have : e.1 = X := figEdges_pred_unique hF.2.1 (h ▸ he) hXRe
    exact hQp (onMid_of_btw (by rw [← h, ← this]; exact hAQB) hXp hRp)
  have hA_ne_X : e.1 ≠ X := fun h => hB_ne_R (figEdges_succ_unique hF.2.1 (h ▸ he) hXRe)
  have hB_ne_Y : e.2 ≠ Y := fun h => hA_ne_R (figEdges_pred_unique hF.2.1 (h ▸ he) hRYe)
  -- a shared corner vertex would force the whole edge into a side line
  have trap : ∀ (g : Line P) (V W : P), On V g → ¬ On Q g → On W g → W ≠ V →
      (V = e.1 ∨ V = e.2) → OnSegment e.1 e.2 W → False := by
    intro g V W hVg hQg hWg hWV hV hWs
    have hWm : On W m := on_of_onSegment hem₁ hem₂ hWs
    have hVm : On V m := by rcases hV with h | h <;> rw [h] <;> assumption
    exact hQg ((ElemPlane.line_unique hWV hWg hVg hWm hVm) ▸ hQm)
  -- the exit analysis, run from whichever endpoint is a foreign point
  have key : ∀ A B : P, Btw A Q B → A ∈ F → (B = e.1 ∨ B = e.2) →
      (∀ W : P, OnSegment A B W → OnSegment e.1 e.2 W) →
      A ≠ X → A ≠ R → A ≠ Y → B ≠ R →
      (B ≠ X → ¬ EdgeAdjacent e (X, R)) →
      (B ≠ Y → ¬ EdgeAdjacent e (R, Y)) → False := by
    intro A B hAQB' hAF hB hcov hAX hAR' hAY hBR hXadj hYadj
    have hseg : ∀ W : P, Btw Q W A → OnSegment e.1 e.2 W := fun W hQW =>
      hcov W (Or.inr (Or.inr (btw_outer (ElemPlane.btw_symm hQW) hAQB')))
    have sideX : ∀ W : P, Btw Q W A → OnSegment X R W → False := by
      intro W hQW hWs
      by_cases hBX : B = X
      · have hAQX : Btw A Q X := by rw [← hBX]; exact hAQB'
        have hWX : W ≠ X := by
          intro h
          rw [h] at hQW
          exact ElemPlane.btw_asymm (ElemPlane.btw_symm hAQX) hQW
        exact trap p X W hXp hQp (on_of_onSegment hXp hRp hWs) hWX (by rw [← hBX]; exact hB)
          (hseg W hQW)
      · exact hF.2.2.2 e he (X, R) hXRe (hXadj hBX) W (hseg W hQW) hWs
    have sideY : ∀ W : P, Btw Q W A → OnSegment R Y W → False := by
      intro W hQW hWs
      by_cases hBY : B = Y
      · have hAQY : Btw A Q Y := by rw [← hBY]; exact hAQB'
        have hWY : W ≠ Y := by
          intro h
          rw [h] at hQW
          exact ElemPlane.btw_asymm (ElemPlane.btw_symm hAQY) hQW
        exact trap q Y W hYq hQq (on_of_onSegment hRq hYq hWs) hWY (by rw [← hBY]; exact hB)
          (hseg W hQW)
      · exact hF.2.2.2 e he (R, Y) hRYe (hYadj hBY) W (hseg W hQW) hWs
    by_cases hAtri : InTri X R Y A
    · exact hempty A hAF hAX hAR' hAY hAtri
    obtain ⟨W, hQWA, hs⟩ := exit_of_not_inTri_interior hnc hXb hYb hQR hQY hQX hAtri
    rcases hs with h | h | h
    · exact sideX W hQWA h
    · exact sideY W hQWA h
    · rcases h with h | h | h
      · exact sideX W hQWA (Or.inl h)
      · exact sideY W hQWA (Or.inr (Or.inl h))
      · exact avoid_of_emptyEar hF harc hlen hempty W h ⟨e, he, hseg W hQWA⟩
  by_cases hA_ne_Y : e.1 = Y
  · -- the offending edge issues from `Y`; exit toward its other endpoint
    have hB_ne_X : e.2 ≠ X := by
      intro h
      exact hnadj ⟨e, he, Or.inr ⟨hA_ne_Y, h⟩⟩
    refine key e.2 e.1 (ElemPlane.btw_symm hAQB) hmem.2 (Or.inl rfl)
      (fun W h => onSegment_symm h) hB_ne_X hB_ne_R hB_ne_Y hA_ne_R (fun _ => ?_) (fun h => ?_)
    · rintro (hx | hx | hx | hx)
      · exact hA_ne_X hx
      · exact hA_ne_R hx
      · exact hB_ne_X hx
      · exact hB_ne_R hx
    · exact absurd hA_ne_Y h
  · -- the offending edge's first endpoint is a foreign point
    refine key e.1 e.2 hAQB hmem.1 (Or.inr rfl) (fun _ h => h)
      hA_ne_X hA_ne_R hA_ne_Y hB_ne_R (fun h => ?_) (fun _ => ?_)
    · rintro (hx | hx | hx | hx)
      · exact hA_ne_X hx
      · exact hA_ne_R hx
      · exact h hx
      · exact hB_ne_R hx
    · rintro (hx | hx | hx | hx)
      · exact hA_ne_R hx
      · exact hA_ne_Y hx
      · exact hB_ne_R hx
      · exact hB_ne_Y hx

/-- **Spine row 5, proved.**  Under `EmptyEar`, a segment from a point of the cevian `RZ` to an
open point `Z` of the base has no boundary point in its open part. -/
theorem emptyEarRadialClearance : EmptyEarRadialClearance P := by
  intro F X R Y Z J β hF hlen harc hempty hXZY hRJZ Q hJQZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  obtain ⟨b, hXb, hYb⟩ := ElemPlane.post_1 hXY
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  have hZb : On Z b := onMid_of_btw hXZY hXb hYb
  -- `Q` lies strictly between the tip and the base point
  have hRQZ : Btw R Q Z :=
    ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm hJQZ) (ElemPlane.btw_symm hRJZ))
  refine emptyEar_interior_boundaryFree hF harc hlen hempty hXb hYb
    (sameSide_of_btw_end hRQZ hZb hRb) ?_ ?_
  · intro l hXl hRl
    have hYl : ¬ On Y l := fun h => hnc ⟨l, hXl, hRl, h⟩
    have hZl : SameSide l Z Y :=
      sameSide_of_btw_end (ElemPlane.btw_symm hXZY) hXl hYl
    exact sameSide_trans
      (sameSide_of_btw_end (ElemPlane.btw_symm hRQZ) hRl hZl.1) hZl
  · intro l hRl hYl
    have hXl : ¬ On X l := fun h => hnc ⟨l, h, hRl, hYl⟩
    have hZl : SameSide l Z X := sameSide_of_btw_end hXZY hYl hXl
    exact sameSide_trans
      (sameSide_of_btw_end (ElemPlane.btw_symm hRQZ) hRl hZl.1) hZl

/-- **Spine row 10, with P04, T1, rows 5, 6 and 9 all discharged.**  The residue is exactly the
projecting slice seed (row 3), S4's endpoint-free transport (row 4 — WS-V7-A's obligation), and
the two maximal-layer principles (rows 7, 8). -/
theorem geometricInternalDiagonalExists_of_seed_transport_layers
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hSeed : ProjectingSliceSeedPrinciple P)
    (hTransport : LocalSegmentInsideTransport P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_s5_core hSeed hTransport emptyEarRadialClearance hMax hVis

/-! ## §8  Spine row 3 is **false as ported**, and its repair

`ProjectingSliceSeedPrinciple` (row 3, S5-L1/L2) quantifies its slice point `Z` over the whole
*closed* corner triangle `InTri X R Y`.  That is too generous: `InTri X R Y X` holds, and
`Sep hlev.line R X` holds because `X` is a polygon vertex other than the tip, so the principle
would assert an `Inside` point strictly between `R` and `X` — every such point lies on the
boundary edge `XR`.  `not_projectingSliceSeedPrinciple` below proves this outright, from the
existence of *any* accepted simple figure.

This is the same species of defect as the `MaximalCornerBlocker` elaboration failure recorded
in §3, and is repaired the same way: `ProjectingSliceSeedPrincipleStrict` adds the two side-line
provisos that the S5 checkpoint's own argument uses (`S5_INTERNAL_DIAGONAL_CHECKPOINT.md` §2,
"if `K ∈ InTri X R Y` is a polygon vertex distinct from `R,X,Y`" — and §3, "an arbitrary point
`Z` of the *open* base `XY`").  Both call sites in the row-10 chain satisfy them:
`emptyExtremeEarInside` uses an open base point, and `blockedDiagonalInside` uses a
`CornerBlocker`, which `cornerBlocker_off_sideLines` shows is off both side lines.

Nothing above is weakened: the original row-3 statement is left exactly as ported.
-/

/-- **No vertex lies strictly inside a boundary edge.**  Both incident edges of the vertex meet
that edge, so the frozen simplicity clause forces them to share an endpoint with it; the four
resulting configurations are excluded by cyclic distinctness and by the nondegenerate-corner
clause. -/
theorem not_btw_vertex_of_edge {F : Fig P} (hF : SimpleRectilinearFig F) {e : P × P}
    (he : e ∈ figEdges F) {K : P} (hK : K ∈ F) : ¬ Btw e.1 K e.2 := by
  intro hb
  obtain ⟨Q, S, γ, harcK⟩ := exists_earArc_at_vertex_s2 hF.1 hK
  obtain ⟨hQK, hKS⟩ := edges_of_earArc harcK
  obtain ⟨-, -, hQS⟩ := ne_of_earArc hF harcK
  have hKe₁ : e.1 ≠ K := ne₁₂_of_btw hb
  have hKe₂ : e.2 ≠ K := fun h => (ne₂₃_of_btw hb) h.symm
  have hncQKS : ¬ Collinear Q K S := hF.2.2.1 _ hQK _ hKS rfl (fun h => hQS h.symm)
  have hadjS : e.1 = S ∨ e.2 = S := by
    by_cases h₁ : e.1 = S
    · exact Or.inl h₁
    by_cases h₂ : e.2 = S
    · exact Or.inr h₂
    exact absurd (hF.2.2.2 e he (K, S) hKS
      (by rintro (hx | hx | hx | hx)
          · exact hKe₁ hx
          · exact h₁ hx
          · exact hKe₂ hx
          · exact h₂ hx) K (Or.inr (Or.inr hb)) (Or.inl rfl)) (fun h => h)
  have hadjQ : e.1 = Q ∨ e.2 = Q := by
    by_cases h₁ : e.1 = Q
    · exact Or.inl h₁
    by_cases h₂ : e.2 = Q
    · exact Or.inr h₂
    exact absurd (hF.2.2.2 e he (Q, K) hQK
      (by rintro (hx | hx | hx | hx)
          · exact h₁ hx
          · exact hKe₁ hx
          · exact h₂ hx
          · exact hKe₂ hx) K (Or.inr (Or.inr hb)) (Or.inr (Or.inl rfl))) (fun h => h)
  rcases hadjS with hS | hS <;> rcases hadjQ with hQ | hQ
  · exact hQS (hQ ▸ hS)
  · refine hncQKS (collinear_perm₁₃ ?_)
    rw [← hS, ← hQ]
    exact ElemPlane.btw_collinear hb
  · refine hncQKS ?_
    rw [← hQ, ← hS]
    exact ElemPlane.btw_collinear hb
  · exact hQS (hQ ▸ hS)

/-- A corner blocker lies strictly off both tip-incident side lines: on such a line it would be
a vertex strictly inside the corresponding boundary edge. -/
theorem cornerBlocker_off_sideLines {F : Fig P} {X R Y K : P} {β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β)
    (hK : CornerBlocker F X R Y K) :
    (∀ l : Line P, On X l → On R l → ¬ On K l) ∧
    (∀ l : Line P, On R l → On Y l → ¬ On K l) := by
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  obtain ⟨b, hXb, hYb⟩ := ElemPlane.post_1 hXY
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  obtain ⟨hKF, hKX, hKR, hKY, hKtri⟩ := hK
  constructor
  · intro p hXp hRp hKp
    obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 (Ne.symm hRY.symm)
    have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
    have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
    have hpb : p ≠ b := fun h => hYp (by rw [h]; exact hYb)
    have hpq : p ≠ q := fun h => hXq (by rw [← h]; exact hXp)
    have hKb : ¬ On K b := fun h => hpb (ElemPlane.line_unique hKX hKp hXp h hXb)
    have hKq : ¬ On K q := fun h => hpq (ElemPlane.line_unique hKR hKp hRp h hRq)
    have hbRK : SameSide b R K := by
      rcases hKtri.2.2 b hYb hXb with h | h
      · exact absurd h hKb
      · exact h
    have hqXK : SameSide q X K := by
      rcases hKtri.2.1 q hRq hYq with h | h
      · exact absurd h hKq
      · exact h
    rcases ElemPlane.btw_total hXp hRp hKp hXR (Ne.symm hKR) (Ne.symm hKX)
      with hXRK | hRXK | hXKR
    · exact hqXK.2.2 ⟨R, hRq, hXRK⟩
    · exact hbRK.2.2 ⟨X, hXb, hRXK⟩
    · exact not_btw_vertex_of_edge hF hXRe hKF hXKR
  · intro q hRq hYq hKq
    obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
    have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
    have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
    have hqb : q ≠ b := fun h => hXq (by rw [h]; exact hXb)
    have hpq : p ≠ q := fun h => hXq (by rw [← h]; exact hXp)
    have hKb : ¬ On K b := fun h => hqb (ElemPlane.line_unique hKY hKq hYq h hYb)
    have hKp : ¬ On K p := fun h => hpq (ElemPlane.line_unique hKR h hRp hKq hRq)
    have hbRK : SameSide b R K := by
      rcases hKtri.2.2 b hYb hXb with h | h
      · exact absurd h hKb
      · exact h
    have hpYK : SameSide p Y K := by
      rcases hKtri.1 p hXp hRp with h | h
      · exact absurd h hKp
      · exact h
    rcases ElemPlane.btw_total hYq hRq hKq (Ne.symm hRY) (Ne.symm hKR) (Ne.symm hKY)
      with hYRK | hRYK | hYKR
    · exact hpYK.2.2 ⟨R, hRp, hYRK⟩
    · exact hbRK.2.2 ⟨Y, hYb, hRYK⟩
    · exact not_btw_vertex_of_edge hF hRYe hKF (ElemPlane.btw_symm hYKR)

/-- **Spine row 3 as ported is refutable.**  The existence of a single accepted simple figure
already contradicts `ProjectingSliceSeedPrinciple`: take the slice point to be the corner
neighbour `X` itself. -/
theorem not_projectingSliceSeedPrinciple
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (hF : SimpleRectilinearFig F) : ¬ ProjectingSliceSeedPrinciple P := by
  intro hSeed
  obtain ⟨R, X, Y, β, harc, ⟨hlev⟩⟩ := exists_projectingVertexData_s2 hF
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXRe, -⟩ := edges_of_earArc harc
  have hXF : X ∈ F := (mem_figEdges' hXRe).1
  have hXtri : InTri X R Y X :=
    ⟨fun _ hX _ => Or.inl hX,
     fun l hR hY => Or.inr (sameSide_refl (fun hA => hnc ⟨l, hA, hR, hY⟩)),
     fun _ _ hX => Or.inl hX⟩
  obtain ⟨J, hRJX, hJin⟩ := hSeed hlev hF harc hXtri (hlev.separates X hXF hXR)
  exact hJin.1 ⟨(X, R), hXRe, Or.inr (Or.inr (ElemPlane.btw_symm hRJX))⟩

/-- **Spine row 3, repaired.**  The slice point is additionally required to be off the two
tip-incident side lines — which is what the S5 checkpoint's own two applications supply, and
what makes the conclusion consistent. -/
def ProjectingSliceSeedPrincipleStrict (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {X R Y Z : P} {β : List P} (hlev : ProjectingLevel F R),
    SimpleRectilinearFig F → ArcSplit F X [R] Y β → InTri X R Y Z →
    (∀ l : Line P, On X l → On R l → ¬ On Z l) →
    (∀ l : Line P, On R l → On Y l → ¬ On Z l) →
    Sep hlev.line R Z → ∃ J, Btw R J Z ∧ Inside F J

/-- **Spine row 6, from the repaired seed principle.** -/
theorem emptyExtremeEarInside_of_strict_principles
    (hSeed : ProjectingSliceSeedPrincipleStrict P)
    (hTransport : LocalSegmentInsideTransport P)
    (hClear : EmptyEarRadialClearance P) : EmptyExtremeEarInside P := by
  intro F X R Y β hF hlen harc hempty hlev Z hZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  have hXF : X ∈ F := (mem_figEdges' hXRe).1
  have hYF : Y ∈ F := (mem_figEdges' hRYe).2
  have hsepX : Sep hlev.line R X := hlev.separates X hXF hXR
  have hsepY : Sep hlev.line R Y := hlev.separates Y hYF (Ne.symm hRY)
  have hssXZ : SameSide hlev.line X Z :=
    sameSide_of_btw_of_sameSide (sameSide_refl hsepX.2.1)
      (sameSide_of_sep_of_sep hsepX hsepY) hZ
  obtain ⟨J, hRJZ, hJin⟩ :=
    hSeed hlev hF harc (inTri_of_btw_base hnc hZ)
      (fun l hXl hRl =>
        (sameSide_of_btw_end (ElemPlane.btw_symm hZ) hXl
          (fun h => hnc ⟨l, hXl, hRl, h⟩)).1)
      (fun l hRl hYl =>
        (sameSide_of_btw_end hZ hYl (fun h => hnc ⟨l, h, hRl, hYl⟩)).1)
      (sep_of_sep_of_sameSide hsepX hssXZ)
  exact hTransport hF hJin (avoid_of_emptyEar hF harc hlen hempty Z hZ)
    (hClear hF hlen harc hempty hZ hRJZ)

/-- **Spine row 9, from the repaired seed principle.** -/
theorem blockedDiagonalInside_of_strict_principles
    (hSeed : ProjectingSliceSeedPrincipleStrict P)
    (hTransport : LocalSegmentInsideTransport P) : BlockedDiagonalInside P := by
  intro F X R Y K β hF harc hK hlev hvis Z hZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  haveI : ElemDim P := elemDim_of_not_collinear hXR hRY hXY hnc
  obtain ⟨hoffP, hoffQ⟩ := cornerBlocker_off_sideLines hF harc hK.blocker
  obtain ⟨J, hRJK, hJin⟩ :=
    hSeed hlev hF harc hK.blocker.2.2.2.2 hoffP hoffQ
      (hlev.separates K hK.blocker.1 hK.blocker.2.2.1)
  exact hTransport hF hJin (hvis Z hZ)
    (fun Q hQ => hvis Q (btw_of_btw_of_btw hRJK hZ hQ))

/-- **Spine row 10, at the repaired S5 interface.**  With P04, T1 and rows 5, 6, 9 discharged,
the internal-diagonal existence theorem rests on exactly three principles: the *repaired*
projecting slice seed (row 3), S4's endpoint-free transport (row 4 — WS-V7-A's obligation), and
the two maximal-layer principles (rows 7, 8). -/
theorem geometricInternalDiagonalExists_of_strict_seed_transport_layers
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hSeed : ProjectingSliceSeedPrincipleStrict P)
    (hTransport : LocalSegmentInsideTransport P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_s5
    (emptyExtremeEarInside_of_strict_principles hSeed hTransport emptyEarRadialClearance)
    hMax hVis (blockedDiagonalInside_of_strict_principles hSeed hTransport)

/-! ## §9  Spine row 4 is WS-V7-B's spine row 31

Row 4 `LocalSegmentInsideTransport` is the endpoint-free form of S4 parity transport.  WS-V7-B
has since proved exactly that statement at spine row 31 (`SegmentParityTransportS8B`,
`Elements/I45/WayTransport.lean`) from the single local obligation
`SegmentTriangleCrossingParity` (P05's residue, `Elements/I45/TriangleParity.lean`).  Row 4 is
therefore not an independent obligation of the S5 layer at all.
-/

/-- **Spine row 4 discharged from spine row 31.**  A boundary-free segment preserves
generic-ray parity, and generic rays exist everywhere, so `Inside` transports along it. -/
theorem localSegmentInsideTransport_of_segmentParityTransport
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    (hpar : SegmentParityTransportS8B P) : LocalSegmentInsideTransport P := by
  intro F J Z hF hJ hZbd hclear
  obtain ⟨hJbd, W, hJW, hgenJ, hodd⟩ := hJ
  obtain ⟨S, hZS, hgenZ⟩ := exists_genericRay F Z
  refine ⟨hZbd, S, hZS, hgenZ, ?_⟩
  have hfree : ∀ Q : P, OnSegment J Z Q → ¬ OnBoundary F Q := by
    rintro Q (rfl | rfl | hb)
    · exact hJbd
    · exact hZbd
    · exact hclear Q hb
  rw [← hpar hF hfree hJW hZS hgenJ hgenZ]
  exact hodd

/-- **Spine row 4 from the single remaining S8A/S8B local obligation.** -/
theorem localSegmentInsideTransport_of_local
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P) : LocalSegmentInsideTransport P :=
  localSegmentInsideTransport_of_segmentParityTransport
    (segmentParityTransportS8B_of_local hloc)

/--
**Spine row 10, at the current frontier.**  Combining everything above, the geometric internal
diagonal exists as soon as three things are supplied:

* `SegmentTriangleCrossingParity` — WS-V7-B's single local obligation (five points and one
  triangle; no polygon, no ray, no parity infrastructure);
* `ProjectingSliceSeedPrincipleStrict` — the repaired spine row 3;
* `MaximalLayerExists` and `MaximalLayerVisibility` — spine rows 7 and 8.

P04, R4f T1, and spine rows 5, 6 and 9 are proved outright above.
-/
theorem geometricInternalDiagonalExists_of_frontier
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hSeed : ProjectingSliceSeedPrincipleStrict P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_strict_seed_transport_layers hSeed
    (localSegmentInsideTransport_of_local hloc) hMax hVis

/-! ## §10  Spine row 3 (repaired) proved

The S5 checkpoint's own argument (`S5_INTERNAL_DIAGONAL_CHECKPOINT.md` §2, "slice lemma" and
"odd crossing at the slice") is carried out here verbatim, in two steps.

* **S5-L1, the order argument.**  With `U = n ∩ RX` and `V = n ∩ RY` the two intersections
  supplied by `ProjectingLevel.separates`, the slice point `J = n ∩ RZ` satisfies `Btw U J V`:
  the side line `XR` carries `U` and puts `J`, `V` strictly on the `Y`-side, so `U` is not
  between them, and symmetrically for `V` on the side line `RY`.  This is where the two
  provisos of the *repaired* row 3 are consumed — they are exactly what makes `J` miss the two
  side lines.
* **S5-L2, the crossing count.**  The forward ray `J → U` lies on `n`.  Every boundary edge
  with neither endpoint at the tip misses `n` outright
  (`projectingLevel_nonincident_edge_avoids_s2`); the opposite incident edge `RY` meets `n`
  only at `V`, which `Btw U J V` puts on the *other* ray from `J`; and the incident edge `XR`
  is met exactly at `U`.  So `crossings F J U = 1`, and no vertex is on `n` at all, so the ray
  is `RayGeneric`.  Hence `Inside F J`.

Both steps are finite and self-contained: no Jordan curve theorem, no ray-parity invariance and
no S4 transport occur.
-/

/-! ### §10.1  The edge list of a figure is duplicate-free -/

omit [ElemPlane P] in
/-- AUXILIARY.  `figEdgesAux` emits no edge twice. -/
theorem figEdgesAux_nodup {first : P} :
    ∀ {l : List P}, AllDistinct l → (figEdgesAux first l).Nodup
  | [], _ => by simp [figEdgesAux]
  | [_], _ => by simp [figEdgesAux]
  | x :: y :: t, hd => by
      simp only [figEdgesAux, List.nodup_cons]
      exact ⟨fun hmem => hd.1 x (mem_figEdgesAux_i45 hmem).1 rfl, figEdgesAux_nodup hd.2⟩

omit [ElemPlane P] in
/-- **The boundary edge list of a figure with pairwise distinct vertices is duplicate-free.**
This is what turns "exactly one edge is met" into "the crossing count is one". -/
theorem figEdges_nodup {F : Fig P} (hd : AllDistinct F) : (figEdges F).Nodup := by
  cases F with
  | nil => simp [figEdges]
  | cons x t => exact figEdgesAux_nodup (l := x :: t) hd

/-! ### §10.2  Counting a unique satisfier -/

/-- AUXILIARY.  A predicate satisfied by no entry is counted zero times. -/
theorem countP_eq_zero_of_none {α : Type v} {p : α → Bool} :
    ∀ {l : List α}, (∀ b ∈ l, p b = false) → l.countP p = 0
  | [], _ => by simp
  | x :: t, h => by
      rw [List.countP_cons, h x (by simp)]
      simpa using countP_eq_zero_of_none (fun b hb => h b (by simp [hb]))

/-- **A predicate satisfied by exactly one entry of a duplicate-free list is counted once.** -/
theorem countP_eq_one_of_unique {α : Type v} {p : α → Bool} :
    ∀ {l : List α}, l.Nodup → ∀ {a : α}, a ∈ l → p a = true →
      (∀ b ∈ l, p b = true → b = a) → l.countP p = 1
  | [], _, _, ha, _, _ => by simp at ha
  | x :: t, hnd, a, ha, hpa, huniq => by
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons]
      by_cases hax : a = x
      · subst hax
        have hzero : t.countP p = 0 := by
          refine countP_eq_zero_of_none ?_
          intro b hb
          cases hpb : p b with
          | false => rfl
          | true => exact absurd (huniq b (by simp [hb]) hpb ▸ hb) hnd.1
        simp [hzero, hpa]
      · have hat : a ∈ t := by
          rcases List.mem_cons.1 ha with h | h
          · exact absurd h hax
          · exact h
        have hpx : p x = false := by
          cases hpx' : p x with
          | false => rfl
          | true => exact absurd (huniq x (by simp) hpx').symm hax
        rw [hpx]
        simpa using
          countP_eq_one_of_unique hnd.2 hat hpa (fun b hb => huniq b (by simp [hb]))

/-! ### §10.3  The projecting slice is inside -/

/--
**Spine row 3, repaired — proved.**

The slice point of a projecting cross-section through a point of the corner triangle which is
off the two tip-incident side lines is `Inside F`.  This is S5-L1 (the order argument placing
the slice strictly between the level's two incident-side intersections) followed by S5-L2 (the
one-crossing generic ray along the projecting line).
-/
theorem projectingSliceSeedPrincipleStrict : ProjectingSliceSeedPrincipleStrict P := by
  classical
  intro F X R Y Z β hlev hF harc hZtri hoffP hoffQ hsepZ
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  have hXF : X ∈ F := (mem_figEdges' hXRe).1
  have hYF : Y ∈ F := (mem_figEdges' hRYe).2
  -- the two tip-incident side lines
  obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
  obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 hRY
  have hYp : ¬ On Y p := fun h => hnc ⟨p, hXp, hRp, h⟩
  have hXq : ¬ On X q := fun h => hnc ⟨q, h, hRq, hYq⟩
  have hZp : ¬ On Z p := hoffP p hXp hRp
  have hZq : ¬ On Z q := hoffQ q hRq hYq
  -- the slice point and the two incident-side intersections of the level
  obtain ⟨hRn, -, J, hJn, hRJZ⟩ := hsepZ
  obtain ⟨U, hUn, hRUX⟩ := (hlev.separates X hXF hXR).2.2
  obtain ⟨V, hVn, hRVY⟩ := (hlev.separates Y hYF (Ne.symm hRY)).2.2
  have hUp : On U p := onMid_of_btw hRUX hRp hXp
  have hVq : On V q := onMid_of_btw hRVY hRq hYq
  -- S5-L1: `J` and `V` are on the `Y`-side of `XR`; `J` and `U` on the `X`-side of `RY`
  have hVY_p : SameSide p V Y := sameSide_of_btw_end (ElemPlane.btw_symm hRVY) hRp hYp
  have hZY_p : SameSide p Z Y := by
    rcases hZtri.1 p hXp hRp with h | h
    · exact absurd h hZp
    · exact sameSide_symm h
  have hJZ_p : SameSide p J Z := sameSide_of_btw_end (ElemPlane.btw_symm hRJZ) hRp hZp
  have hJV_p : SameSide p J V :=
    sameSide_trans (sameSide_trans hJZ_p hZY_p) (sameSide_symm hVY_p)
  have hUX_q : SameSide q U X := sameSide_of_btw_end (ElemPlane.btw_symm hRUX) hRq hXq
  have hZX_q : SameSide q Z X := by
    rcases hZtri.2.1 q hRq hYq with h | h
    · exact absurd h hZq
    · exact sameSide_symm h
  have hJZ_q : SameSide q J Z := sameSide_of_btw_end (ElemPlane.btw_symm hRJZ) hRq hZq
  have hJU_q : SameSide q J U :=
    sameSide_trans (sameSide_trans hJZ_q hZX_q) (sameSide_symm hUX_q)
  have hJp : ¬ On J p := hJV_p.1
  have hJq : ¬ On J q := hJU_q.1
  have hVp : ¬ On V p := hJV_p.2.1
  have hJU : J ≠ U := fun h => hJp (by rw [h]; exact hUp)
  have hJV : J ≠ V := fun h => hJq (by rw [h]; exact hVq)
  have hUV : U ≠ V := fun h => hVp (by rw [← h]; exact hUp)
  have horder : Btw U J V := by
    rcases ElemPlane.btw_total hUn hJn hVn (Ne.symm hJU) hJV hUV with h | h | h
    · exact h
    · exact absurd ⟨U, hUp, h⟩ hJV_p.2.2
    · exact absurd ⟨V, hVq, h⟩ (sameSide_symm hJU_q).2.2
  -- every point of the forward ray `J → U` lies on the projecting level
  have honray : ∀ T : P, OnRayFwd J U T → On T hlev.line :=
    fun T hT => on_of_onRay hT.2 hJU hJn hUn
  -- the slice point is off the boundary
  have hJbd : ¬ OnBoundary F J := by
    rintro ⟨e, he, hOn⟩
    by_cases h1 : e.1 = R
    · have h2 : e.2 = Y := figEdges_succ_unique hF.2.1 (h1 ▸ he) hRYe
      exact hJq (on_of_onSegment (g := q) (by rw [h1]; exact hRq) (by rw [h2]; exact hYq) hOn)
    by_cases h2 : e.2 = R
    · have h1' : e.1 = X := figEdges_pred_unique hF.2.1 (h2 ▸ he) hXRe
      exact hJp (on_of_onSegment (g := p) (by rw [h1']; exact hXp) (by rw [h2]; exact hRp) hOn)
    exact projectingLevel_nonincident_edge_avoids_s2 hlev he h1 h2 J hOn hJn
  -- `V` is on the ray from `J` opposite to `U`
  have hnotV : ¬ OnRayFwd J U V := by
    rintro ⟨-, (h | h | h | h)⟩
    · exact hJV h.symm
    · exact hUV h.symm
    · exact ElemPlane.btw_asymm (ElemPlane.btw_symm horder) h
    · exact ElemPlane.btw_asymm horder h
  refine ⟨J, hRJZ, hJbd, U, hJU, ?_, ?_⟩
  · -- no polygon vertex lies on the projecting level, hence none on the ray
    intro W hWF hfwd
    by_cases hWR : W = R
    · refine hRn ?_
      have hW := honray W hfwd
      rw [hWR] at hW
      exact hW
    · exact (hlev.separates W hWF hWR).2.1 (honray W hfwd)
  · -- S5-L2: exactly one boundary edge is met, namely `XR`, at `U`
    have hcount : crossings F J U = 1 := by
      refine countP_eq_one_of_unique (figEdges_nodup hF.2.1) hXRe ?_ ?_
      · simp only [decide_eq_true_eq]
        exact ⟨U, onRayFwd_self (Ne.symm hJU), ElemPlane.btw_symm hRUX⟩
      · intro f hf hmeet
        simp only [decide_eq_true_eq] at hmeet
        obtain ⟨T, hTfwd, hTbtw⟩ := hmeet
        have hTn : On T hlev.line := honray T hTfwd
        by_cases h1 : f.1 = R
        · exfalso
          have h2 : f.2 = Y := figEdges_succ_unique hF.2.1 (h1 ▸ hf) hRYe
          have hTq : On T q :=
            onMid_of_btw hTbtw (by rw [h1]; exact hRq) (by rw [h2]; exact hYq)
          have hnq : hlev.line ≠ q := fun h => hJq (by rw [← h]; exact hJn)
          have hTV : T = V := by
            by_contra hne
            exact hnq (ElemPlane.line_unique hne hTn hVn hTq hVq)
          exact hnotV (hTV ▸ hTfwd)
        by_cases h2 : f.2 = R
        · have h1' : f.1 = X := figEdges_pred_unique hF.2.1 (h2 ▸ hf) hXRe
          exact Prod.ext h1' h2
        · exact absurd hTn
            (projectingLevel_nonincident_edge_avoids_s2 hlev hf h1 h2 T
              (Or.inr (Or.inr hTbtw)))
    rw [hcount]

/-- **Spine row 6, proved outright** from the repaired seed principle, S4's transport and the
empty-ear radial clearance. -/
theorem emptyExtremeEarInside_of_transport (hTransport : LocalSegmentInsideTransport P) :
    EmptyExtremeEarInside P :=
  emptyExtremeEarInside_of_strict_principles projectingSliceSeedPrincipleStrict hTransport
    emptyEarRadialClearance

/-- **Spine row 9, proved outright** from the repaired seed principle and S4's transport. -/
theorem blockedDiagonalInside_of_transport (hTransport : LocalSegmentInsideTransport P) :
    BlockedDiagonalInside P :=
  blockedDiagonalInside_of_strict_principles projectingSliceSeedPrincipleStrict hTransport

/--
**Spine row 10, at the new frontier.**  Row 3 is now proved, so the geometric internal diagonal
exists as soon as two things are supplied:

* `SegmentTriangleCrossingParity` — WS-V7-B's single local obligation (five points and one
  triangle; no polygon, no ray, no parity infrastructure), which yields spine row 4;
* `MaximalLayerExists` and `MaximalLayerVisibility` — spine rows 7 and 8.

P04, R4f T1, and spine rows 3, 5, 6 and 9 are proved outright above.
-/
theorem geometricInternalDiagonalExists_of_layers
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hloc : SegmentTriangleCrossingParity P)
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_frontier hloc projectingSliceSeedPrincipleStrict hMax hVis

/--
**Spine row 10, at the current frontier — the parity obligation discharged.**

WS-V7-A has since *proved* `SegmentTriangleCrossingParity`
(`Elements/I45/TriangleParityProof.lean`), so spine row 4 costs nothing at all.  Combining that
with everything above, the geometric internal diagonal exists as soon as the two maximal-layer
principles — spine rows 7 and 8 — are supplied.

P04, R4f T1 and spine rows 3, 4, 5, 6 and 9 are all proved outright.
-/
theorem geometricInternalDiagonalExists_of_maximalLayer
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_layers segmentTriangleCrossingParity hMax hVis

/-! ## §11  Spine row 7 — the maximal-layer blocker exists

`S5_INTERNAL_DIAGONAL_CHECKPOINT.md` §4.1.  Three things are needed and are supplied here:

* **the layer construction** (S5-L6) — through every point there is a line equal or parallel
  to the base, by Prop. 1.31;
* **the layer order** (S5-L7) — "strictly above `K`'s layer toward `R`" is irreflexive and
  transitive.  Irreflexivity is free (`K` lies *on* its own layer).  Transitivity is the
  substantive step: it needs the parallel layers of the corner triangle to be **nested
  between the base and the apex**, which is where the crossbar postulate enters.  A blocker
  `K` off the base sends the ray `RK` across the base at a point `T` with `Btw R K T`, so
  `K`'s layer strictly separates `R` from the whole base line; Prop. 1.30 then puts any two
  distinct layers in the parallel pencil, and the order argument of §4.1 goes through;
* **the finite descent** (S5-L8) — a strict order on a subset of a finite list has a maximal
  element, by counting.
-/

/-! ### §11.1  The finite descent -/

/-- AUXILIARY.  A pointwise-implied `countP` is no larger. -/
theorem countP_le_of_imp {α : Type v} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | x :: t, h => by
      have ht := countP_le_of_imp (l := t) (fun a ha => h a (List.mem_cons_of_mem _ ha))
      by_cases hpx : p x = true
      · rw [List.countP_cons_of_pos hpx, List.countP_cons_of_pos (h x (by simp) hpx)]
        omega
      · rw [List.countP_cons_of_neg hpx]
        by_cases hqx : q x = true
        · rw [List.countP_cons_of_pos hqx]; omega
        · rw [List.countP_cons_of_neg hqx]; omega

/-- AUXILIARY.  A pointwise-implied `countP` which misses one witness is strictly smaller. -/
theorem countP_lt_of_imp {α : Type v} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → ∀ {w : α}, w ∈ l →
      q w = true → p w = false → l.countP p < l.countP q
  | [], _, _, hw, _, _ => by simp at hw
  | x :: t, h, w, hw, hq, hp => by
      by_cases hwx : w = x
      · subst hwx
        rw [List.countP_cons_of_neg (by simp [hp]), List.countP_cons_of_pos hq]
        have := countP_le_of_imp (l := t) (fun a ha => h a (List.mem_cons_of_mem _ ha))
        omega
      · have hwt : w ∈ t := by
          rcases List.mem_cons.mp hw with h' | h'
          · exact absurd h' hwx
          · exact h'
        have ht := countP_lt_of_imp (l := t)
          (fun a ha => h a (List.mem_cons_of_mem _ ha)) hwt hq hp
        by_cases hpx : p x = true
        · rw [List.countP_cons_of_pos hpx, List.countP_cons_of_pos (h x (by simp) hpx)]
          omega
        · rw [List.countP_cons_of_neg hpx]
          by_cases hqx : q x = true
          · rw [List.countP_cons_of_pos hqx]; omega
          · rw [List.countP_cons_of_neg hqx]; omega

open Classical in
/--
**S5-L8, in the abstract.**  A strict order (irreflexive and transitive) on a subfamily `S` of
a finite list has a maximal element.  This is the "bounded count descent" of audited R4f
(`blockers_lt` / `exists_unblocked_apex`), stated once so that the S5 layer order need only
supply the two order facts.
-/
theorem exists_maximal_of_descent {α : Type v} (l : List α) (S : α → Prop)
    (Above : α → α → Prop)
    (hmem : ∀ a, S a → a ∈ l)
    (hirr : ∀ a, S a → ¬ Above a a)
    (htr : ∀ a b c, S a → S b → Above a b → Above b c → Above a c)
    {a₀ : α} (ha₀ : S a₀) : ∃ a, S a ∧ ∀ b, S b → ¬ Above a b := by
  have hlt : ∀ a b, S a → S b → Above a b →
      l.countP (fun x => decide (S x ∧ Above b x)) <
        l.countP (fun x => decide (S x ∧ Above a x)) := by
    intro a b ha hb hab
    refine countP_lt_of_imp ?_ (hmem b hb) ?_ ?_
    · intro c _ hc
      simp only [decide_eq_true_eq] at hc ⊢
      exact ⟨hc.1, htr a b c ha hb hab hc.2⟩
    · simp only [decide_eq_true_eq]
      exact ⟨hb, hab⟩
    · simp only [decide_eq_false_iff_not, not_and]
      exact fun _ => hirr b hb
  have hmain : ∀ n : Nat, ∀ a, S a →
      l.countP (fun x => decide (S x ∧ Above a x)) ≤ n →
      ∃ a', S a' ∧ ∀ b, S b → ¬ Above a' b := by
    intro n
    induction n with
    | zero =>
        intro a ha hle
        by_cases hex : ∃ b, S b ∧ Above a b
        · obtain ⟨b, hb, hab⟩ := hex
          have hd := hlt a b ha hb hab
          exfalso
          omega
        · exact ⟨a, ha, fun b hb hab => hex ⟨b, hb, hab⟩⟩
    | succ n ih =>
        intro a ha hle
        by_cases hex : ∃ b, S b ∧ Above a b
        · obtain ⟨b, hb, hab⟩ := hex
          have hd := hlt a b ha hb hab
          exact ih b hb (by omega)
        · exact ⟨a, ha, fun b hb hab => hex ⟨b, hb, hab⟩⟩
  exact hmain _ a₀ ha₀ (Nat.le_refl _)

/-! ### §11.2  The layer order of the corner triangle -/

/-- **S5-L6/L7's geometric core: the blocker layers are nested between the base and the tip.**

A blocker off the base line sends the ray from the tip through it across the base
(`ElemAngles.crossbar`), meeting it *beyond* the blocker; so the blocker's base-parallel layer
strictly separates the tip from every point of the base.  The tip is in particular never *on*
a blocker's layer. -/
theorem cornerBlocker_layer_separates
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {F : Fig P} {X R Y K : P} {β : List P} {b : Line P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β)
    (hXb : On X b) (hYb : On Y b) (hK : CornerBlocker F X R Y K)
    (layer : BaseLayer b K) :
    ¬ On R layer.line ∧ ∀ Z : P, On Z b → On Z layer.line ∨ Sep layer.line R Z := by
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  rcases layer.eq_or_parallel with heq | hpar
  · exact ⟨by rw [heq]; exact hRb, fun Z hZ => Or.inl (by rw [heq]; exact hZ)⟩
  · obtain ⟨hoffP, hoffQ⟩ := cornerBlocker_off_sideLines hF harc hK
    have hKb : ¬ On K b := fun h => hpar.2 ⟨K, layer.K_on, h⟩
    -- the crossbar point of the ray `RK`
    obtain ⟨T, hXTY, hray⟩ : ∃ T : P, Btw X T Y ∧ OnRay R K T := by
      refine ElemAngles.crossbar (A := X) (C := R) (B := Y) (D := K) ⟨?_, ?_⟩
      · intro l hRl hXl
        rcases hK.2.2.2.2.1 l hXl hRl with h | h
        · exact absurd h (hoffP l hXl hRl)
        · exact sameSide_symm h
      · intro m hRm hYm
        rcases hK.2.2.2.2.2.1 m hRm hYm with h | h
        · exact absurd h (hoffQ m hRm hYm)
        · exact sameSide_symm h
    have hTb : On T b := onMid_of_btw hXTY hXb hYb
    have hTl : ¬ On T layer.line := fun h => hpar.2 ⟨T, h, hTb⟩
    have hRKT : Btw R K T := by
      rcases hray with h | h | h | h
      · exact absurd (h ▸ hTb) hRb
      · exact absurd (h ▸ hTb) hKb
      · exfalso
        have hssRK : SameSide b R K := by
          rcases hK.2.2.2.2.2.2 b hYb hXb with hh | hh
          · exact absurd hh hKb
          · exact hh
        exact hssRK.2.2 ⟨T, hTb, h⟩
      · exact h
    have hRl : ¬ On R layer.line := fun h => hTl (on₃_of_btw hRKT h layer.K_on)
    refine ⟨hRl, fun Z hZ => Or.inr ?_⟩
    exact sep_of_sep_of_sameSide ⟨hRl, hTl, K, layer.K_on, hRKT⟩
      (sameSide_of_parallel hpar hTb hZ)

/-- **S5-L7: "strictly above the layer, toward the tip" is transitive.** -/
theorem aboveLayer_trans
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} {X R Y : P} {β : List P} {b : Line P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F X [R] Y β)
    (hXb : On X b) (hYb : On Y b)
    {K W V : P} (hK : CornerBlocker F X R Y K) (hW : CornerBlocker F X R Y W)
    (lK : BaseLayer b K) (lW : BaseLayer b W)
    (hKW : SameSide lK.line R W) (hWV : SameSide lW.line R V) :
    SameSide lK.line R V := by
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  have hRb : ¬ On R b := fun h => hnc ⟨b, hXb, h, hYb⟩
  obtain ⟨hRK, hbK⟩ := cornerBlocker_layer_separates hF harc hXb hYb hK lK
  obtain ⟨hRW, hbW⟩ := cornerBlocker_layer_separates hF harc hXb hYb hW lW
  by_cases heq : lK.line = lW.line
  · rw [heq]; exact hWV
  -- the two layers are distinct, hence parallel, and `lW` is the nearer one to `R`
  have hWnotb : lW.line ≠ b := by
    intro hb
    rcases hbK W (by rw [← hb]; exact lW.K_on) with h | h
    · exact hKW.2.1 h
    · exact hKW.2.2 h.2.2
  have hWpar : Parallel lW.line b := by
    rcases lW.eq_or_parallel with h | h
    · exact absurd h hWnotb
    · exact h
  have hpar : Parallel lW.line lK.line := by
    rcases lK.eq_or_parallel with hKb' | hKpar
    · rw [hKb']; exact hWpar
    · exact prop_I_30' hWpar hKpar (Ne.symm heq)
  -- every point of `lK` is cut off from `R` by `lW`
  have hsepW : ∀ Z : P, On Z lK.line → Sep lW.line R Z := by
    have hbase : ∃ Q : P, On Q lK.line ∧ Sep lW.line R Q := by
      rcases lK.eq_or_parallel with hKb' | hKpar
      · -- the lower layer is the base itself
        refine ⟨X, by rw [hKb']; exact hXb, ?_⟩
        rcases hbW X hXb with h | h
        · exact absurd h (fun hh => hWpar.2 ⟨X, hh, hXb⟩)
        · exact h
      · -- both layers are strictly parallel to the base
        have hXK : ¬ On X lK.line := fun h => hKpar.2 ⟨X, h, hXb⟩
        have hXW : ¬ On X lW.line := fun h => hWpar.2 ⟨X, h, hXb⟩
        obtain ⟨-, -, QK, hQK, hRQKX⟩ : Sep lK.line R X := by
          rcases hbK X hXb with h | h
          · exact absurd h hXK
          · exact h
        obtain ⟨-, -, QW, hQW, hRQWX⟩ : Sep lW.line R X := by
          rcases hbW X hXb with h | h
          · exact absurd h hXW
          · exact h
        have hQWK : SameSide lK.line R QW :=
          sameSide_trans hKW (sameSide_of_parallel (parallel_symm hpar) lW.K_on hQW)
        have hRX : R ≠ X := fun h => hRb (by rw [h]; exact hXb)
        have hQKR : QK ≠ R := fun h => hRK (by rw [← h]; exact hQK)
        have hQWR : QW ≠ R := fun h => hRW (by rw [← h]; exact hQW)
        have hQKQW : QK ≠ QW := fun h => hQWK.2.1 (by rw [← h]; exact hQK)
        have hbtw : Btw R QW QK := by
          rcases btw_or_btw_of_onRay hRX (onRay_of_btw_mid hRQKX) (onRay_of_btw_mid hRQWX)
            hQKR hQWR hQKQW with h | h
          · exact absurd ⟨QK, hQK, h⟩ hQWK.2.2
          · exact h
        exact ⟨QK, hQK, hRW, fun h => hpar.2 ⟨QK, h, hQK⟩, QW, hQW, hbtw⟩
    obtain ⟨Q, hQK, hQsep⟩ := hbase
    exact fun Z hZ => sep_of_sep_of_sameSide hQsep (sameSide_of_parallel hpar hQK hZ)
  by_cases hVK : On V lK.line
  · exact absurd (hsepW V hVK) (fun hs => hWV.2.2 hs.2.2)
  rcases sameSide_or_sep hRK hVK with h | h
  · exact h
  · exfalso
    obtain ⟨-, -, Z, hZK, hRZV⟩ := h
    obtain ⟨-, -, Q, hQW, hRQZ⟩ := hsepW Z hZK
    exact hWV.2.2 ⟨Q, hQW, btw_outer hRQZ hRZV⟩

/-! ### §11.3  Spine row 7 -/

/-- **Spine row 7, proved.**  A nonempty blocker family of a consecutive corner has a member
whose base-parallel layer carries no blocker strictly above it toward the tip. -/
theorem maximalLayerExists
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    MaximalLayerExists P := by
  classical
  intro F X R Y β hF harc hblock
  obtain ⟨K₀, hK₀⟩ := hblock
  obtain ⟨-, -, hXY⟩ := ne_of_earArc hF harc
  obtain ⟨b, hXb, hYb⟩ := ElemPlane.post_1 hXY
  -- the base-parallel layer through an arbitrary point  [Prop. 1.31]
  have hlayer : ∀ K : P, BaseLayer b K := fun K =>
    if h : On K b then ⟨b, h, Or.inl rfl⟩
    else ⟨(prop_I_31 h).choose, (prop_I_31 h).choose_spec.1,
      Or.inr (prop_I_31 h).choose_spec.2⟩
  obtain ⟨K, hK, hmax⟩ :=
    exists_maximal_of_descent F (CornerBlocker F X R Y)
      (fun A W => SameSide (hlayer A).line R W)
      (fun _ ha => ha.1)
      (fun a _ h => h.2.1 (hlayer a).K_on)
      (fun a c e ha hc hac hce =>
        aboveLayer_trans hF harc hXb hYb ha hc (hlayer a) (hlayer c) hac hce)
      hK₀
  exact ⟨K, hK, b, hXb, hYb, hlayer K, hmax⟩

/-! ## §12  Spine row 8 — the maximal-layer blocker is visible from the tip

`S5_INTERNAL_DIAGONAL_CHECKPOINT.md` §4.2.  Suppose a boundary edge meets the open segment
`RK` at `Z`.  Then

* `Z` lies strictly inside the corner triangle — on the tip's side of the base and strictly
  inside both tip-incident side lines, because `K` is;
* if `Z` is itself a polygon vertex it is a blocker, and `Btw R Z K` puts it strictly above
  `K`'s layer, contradicting maximality;
* otherwise `Z` is strictly interior to the offending edge, and at least one endpoint `U` of
  that edge is strictly above `K`'s layer — a segment with both endpoints weakly below the
  layer cannot reach a point strictly above it;
* `U` lies in the corner triangle: the strict triangle-exit lemma of §7.1 would otherwise give
  a crossing `W` of a closed side, and all three are impossible.  The base is weakly below the
  layer while the whole segment `ZU` is strictly above it; and a crossing of a tip-incident
  side would make the offending edge meet that side at a point interior to it.  The
  edge-adjacency proviso of the frozen simplicity clause is *discharged*, not assumed: `Z` is
  off both side lines, so the offending edge's line is not a side line, and a shared endpoint
  together with the crossing point would force the two lines to coincide;
* so `U` is a further blocker strictly above `K`'s layer — again contradicting maximality.
-/

/-- AUXILIARY.  In an accepted simple figure, an edge whose interior contains a point off the
line `g` cannot meet a closed edge lying on `g` at a point interior to itself.  The two edges
cannot share an endpoint, because a shared endpoint together with the crossing point would put
the whole offending edge on `g`. -/
theorem no_side_crossing_of_off_line {F : Fig P} (hF : SimpleRectilinearFig F)
    {e f : P × P} (he : e ∈ figEdges F) (hf : f ∈ figEdges F)
    {g : Line P} (hf₁ : On f.1 g) (hf₂ : On f.2 g)
    {Z W : P} (hZ : Btw e.1 Z e.2) (hZg : ¬ On Z g)
    (hW : Btw e.1 W e.2) (hWf : OnSegment f.1 f.2 W) : False := by
  have hee : e.1 ≠ e.2 := ne₁₃_of_btw hZ
  obtain ⟨m, hem₁, hem₂⟩ := ElemPlane.post_1 hee
  have hZm : On Z m := onMid_of_btw hZ hem₁ hem₂
  have hWm : On W m := onMid_of_btw hW hem₁ hem₂
  have hWg : On W g := on_of_onSegment hf₁ hf₂ hWf
  have hmg : m ≠ g := fun h => hZg (by rw [← h]; exact hZm)
  have hshared : ∀ V : P, (V = e.1 ∨ V = e.2) → On V g → False := by
    rintro V (rfl | rfl) hVg
    · exact hmg (ElemPlane.line_unique (fun h => (ne₁₂_of_btw hW) h.symm) hWm hem₁ hWg hVg)
    · exact hmg (ElemPlane.line_unique (ne₂₃_of_btw hW) hWm hem₂ hWg hVg)
  refine hF.2.2.2 e he f hf ?_ W (Or.inr (Or.inr hW)) hWf
  rintro (h | h | h | h)
  · exact hshared e.1 (Or.inl rfl) (by rw [h]; exact hf₁)
  · exact hshared e.1 (Or.inl rfl) (by rw [h]; exact hf₂)
  · exact hshared e.2 (Or.inr rfl) (by rw [h]; exact hf₁)
  · exact hshared e.2 (Or.inr rfl) (by rw [h]; exact hf₂)

/-- **Spine row 8, proved.**  The maximal-layer blocker is boundary-visible from the corner
tip. -/
theorem maximalLayerVisibility
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] :
    MaximalLayerVisibility P := by
  intro F X R Y K β hF harc hKmax Z hRZK
  obtain ⟨hblk, base, hXb, hYb, layer, hmaxi⟩ := hKmax
  have hnc : ¬ Collinear X R Y := noncollinear_of_earArc hF harc
  obtain ⟨hXR, hRY, hXY⟩ := ne_of_earArc hF harc
  obtain ⟨hXRe, hRYe⟩ := edges_of_earArc harc
  obtain ⟨hoffP, hoffQ⟩ := cornerBlocker_off_sideLines hF harc hblk
  obtain ⟨hRlay, hbl⟩ := cornerBlocker_layer_separates hF harc hXb hYb hblk layer
  have hRb : ¬ On R base := fun h => hnc ⟨base, hXb, h, hYb⟩
  obtain ⟨p, hXp, hRp⟩ := ElemPlane.post_1 hXR
  obtain ⟨q, hRq, hYq⟩ := ElemPlane.post_1 hRY
  have hKp : ¬ On K p := hoffP p hXp hRp
  have hKq : ¬ On K q := hoffQ q hRq hYq
  -- `Z` is strictly interior to the corner triangle
  have hZR_b : SameSide base Z R := by
    rcases hblk.2.2.2.2.2.2 base hYb hXb with h | h
    · exact sameSide_of_btw_end hRZK h hRb
    · exact sameSide_symm (sameSide_of_btw_of_sameSide (sameSide_refl hRb) h hRZK)
  have hZY_p : ∀ l : Line P, On X l → On R l → SameSide l Z Y := by
    intro l hXl hRl
    rw [ElemPlane.line_unique hXR hXl hRl hXp hRp]
    have hKY : SameSide p K Y := by
      rcases hblk.2.2.2.2.1 p hXp hRp with h | h
      · exact absurd h hKp
      · exact sameSide_symm h
    exact sameSide_trans (sameSide_of_btw_end (ElemPlane.btw_symm hRZK) hRp hKp) hKY
  have hZX_q : ∀ l : Line P, On R l → On Y l → SameSide l Z X := by
    intro l hRl hYl
    rw [ElemPlane.line_unique hRY hRl hYl hRq hYq]
    have hKX : SameSide q K X := by
      rcases hblk.2.2.2.2.2.1 q hRq hYq with h | h
      · exact absurd h hKq
      · exact sameSide_symm h
    exact sameSide_trans (sameSide_of_btw_end (ElemPlane.btw_symm hRZK) hRq hKq) hKX
  have hZp : ¬ On Z p := (hZY_p p hXp hRp).1
  have hZq : ¬ On Z q := (hZX_q q hRq hYq).1
  have hZX : Z ≠ X := fun h => hZp (by rw [h]; exact hXp)
  have hZRv : Z ≠ R := fun h => hZp (by rw [h]; exact hRp)
  have hZY : Z ≠ Y := fun h => hZq (by rw [h]; exact hYq)
  have hZtri : InTri X R Y Z := inTri_of_interior hXb hYb hZR_b hZY_p hZX_q hXY
  -- `Z` is strictly above `K`'s layer
  have hZab : SameSide layer.line R Z :=
    sameSide_symm (sameSide_of_btw_end hRZK layer.K_on hRlay)
  rintro ⟨e, he, hOn⟩
  have hmem := mem_figEdges' he
  rcases hOn with hZe | hZe | hAZB
  · exact hmaxi Z ⟨by rw [hZe]; exact hmem.1, hZX, hZRv, hZY, hZtri⟩ hZab
  · exact hmaxi Z ⟨by rw [hZe]; exact hmem.2, hZX, hZRv, hZY, hZtri⟩ hZab
  -- neither endpoint of the offending edge is the tip
  have he1R : e.1 ≠ R := by
    intro h
    have h2 : e.2 = Y := figEdges_succ_unique hF.2.1 (h ▸ he) hRYe
    exact hZq (onMid_of_btw (show Btw R Z Y by rw [← h, ← h2]; exact hAZB) hRq hYq)
  have he2R : e.2 ≠ R := by
    intro h
    have h1 : e.1 = X := figEdges_pred_unique hF.2.1 (h ▸ he) hXRe
    exact hZp (onMid_of_btw (show Btw X Z R by rw [← h, ← h1]; exact hAZB) hXp hRp)
  -- `Z` is strictly interior to that edge: one endpoint is strictly above the layer
  obtain ⟨U, V, hUZV, hUab, hUF, hUe, hcov⟩ :
      ∃ U V : P, Btw U Z V ∧ SameSide layer.line R U ∧ U ∈ F ∧
        (U = e.1 ∨ U = e.2) ∧ (∀ W : P, Btw U W V → Btw e.1 W e.2) := by
    by_cases h1 : SameSide layer.line R e.1
    · exact ⟨e.1, e.2, hAZB, h1, hmem.1, Or.inl rfl, fun _ h => h⟩
    · refine ⟨e.2, e.1, ElemPlane.btw_symm hAZB, ?_, hmem.2, Or.inr rfl,
        fun _ h => ElemPlane.btw_symm h⟩
      by_cases h1' : On e.1 layer.line
      · have h2' : ¬ On e.2 layer.line := fun h => hZab.2.1 (onMid_of_btw hAZB h1' h)
        exact sameSide_trans hZab
          (sameSide_of_btw_end (ElemPlane.btw_symm hAZB) h1' h2')
      · have hsep1 : Sep layer.line R e.1 := by
          rcases sameSide_or_sep hRlay h1' with h | h
          · exact absurd h h1
          · exact h
        by_cases h2' : On e.2 layer.line
        · exact absurd (sameSide_trans hZab (sameSide_of_btw_end hAZB h2' h1')) h1
        · rcases sameSide_or_sep hRlay h2' with h | h
          · exact h
          · exact absurd
              (sep_of_sep_of_sameSide hsep1
                (sameSide_of_btw_of_sameSide (sameSide_refl h1')
                  (sameSide_of_sep_of_sep hsep1 h) hAZB)).2.2 hZab.2.2
  -- `U` lies in the corner triangle: no exit is possible
  have hUtri : InTri X R Y U := by
    by_contra hU
    obtain ⟨W, hZWU, hside⟩ :=
      exit_of_not_inTri_interior hnc hXb hYb hZR_b hZY_p hZX_q hU
    have hWe : Btw e.1 W e.2 := hcov W (btw_outer (ElemPlane.btw_symm hZWU) hUZV)
    rcases hside with h | h | h
    · exact no_side_crossing_of_off_line hF he hXRe hXp hRp hAZB hZp hWe h
    · exact no_side_crossing_of_off_line hF he hRYe hRq hYq hAZB hZq hWe h
    · have hWab : SameSide layer.line R W :=
        sameSide_of_btw_of_sameSide hZab hUab hZWU
      rcases hbl W (on_of_onSegment hXb hYb h) with hh | hh
      · exact hWab.2.1 hh
      · exact hWab.2.2 hh.2.2
  -- so `U` is a further blocker strictly above `K`'s layer
  refine hmaxi U ⟨hUF, ?_, ?_, ?_, hUtri⟩ hUab
  · intro h
    rcases hbl X hXb with hh | hh
    · exact hUab.2.1 (by rw [h]; exact hh)
    · exact hUab.2.2 (by rw [h]; exact hh.2.2)
  · rcases hUe with h | h
    · rw [h]; exact he1R
    · rw [h]; exact he2R
  · intro h
    rcases hbl Y hYb with hh | hh
    · exact hUab.2.1 (by rw [h]; exact hh)
    · exact hUab.2.2 (by rw [h]; exact hh.2.2)

/--
**Spine row 10, with spine row 7 proved.**  The whole residue of the S5 corner analysis is now
the single maximal-layer visibility principle of spine row 8.
-/
theorem geometricInternalDiagonalExists_of_visibility
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hVis : MaximalLayerVisibility P) : GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_maximalLayer maximalLayerExists hVis

/--
**Spine row 10, UNCONDITIONAL.**

Every accepted simple rectilinear figure with at least four vertices has a genuine internal
diagonal: two distinct non-adjacent vertices whose open chord misses the polygon boundary and
all of whose points are `Inside` in the odd-crossing sense.

This is S5's target statement, with every principle of the S5 layer discharged: prerequisites
P02 and P04 (WS-V7-A's S1/S2 substrate), P05 (WS-V7-A's triangle-parity proof), R4f T1
(`avoid_of_emptyEar`, §5), and spine rows 3–9 (§§6–12).  No `ChordCorners` representation
condition, no Jordan curve theorem, no ray-parity invariance, no supplied triangulation.
-/
theorem geometricInternalDiagonalExists
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    GeometricInternalDiagonalExists P :=
  geometricInternalDiagonalExists_of_visibility maximalLayerVisibility

/-! ## Audit -/

/-- info: 'Elements.I45Research.avoid_of_emptyEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoid_of_emptyEar

/-- info: 'Elements.I45Research.exit_of_not_inTri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exit_of_not_inTri

/-- info: 'Elements.I45Research.exit_of_not_inTri_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exit_of_not_inTri_interior

/-- info: 'Elements.I45Research.emptyEarRadialClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptyEarRadialClearance

/-- info: 'Elements.I45Research.emptyExtremeEarInside_of_principles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptyExtremeEarInside_of_principles

/-- info: 'Elements.I45Research.blockedDiagonalInside_of_principles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockedDiagonalInside_of_principles

/-- info: 'Elements.I45Research.not_btw_vertex_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_btw_vertex_of_edge

/-- info: 'Elements.I45Research.cornerBlocker_off_sideLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cornerBlocker_off_sideLines

/-- info: 'Elements.I45Research.not_projectingSliceSeedPrinciple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_projectingSliceSeedPrinciple

/-- info: 'Elements.I45Research.localSegmentInsideTransport_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localSegmentInsideTransport_of_local

/-- info: 'Elements.I45Research.figEdges_nodup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms figEdges_nodup

/-- info: 'Elements.I45Research.countP_eq_one_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countP_eq_one_of_unique

/-- info: 'Elements.I45Research.projectingSliceSeedPrincipleStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projectingSliceSeedPrincipleStrict

/-- info: 'Elements.I45Research.emptyExtremeEarInside_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emptyExtremeEarInside_of_transport

/-- info: 'Elements.I45Research.blockedDiagonalInside_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockedDiagonalInside_of_transport

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_layers

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_maximalLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_maximalLayer

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_frontier

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_strict_seed_transport_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_strict_seed_transport_layers

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_seed_transport_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_seed_transport_layers

/-- info: 'Elements.I45Research.countP_lt_of_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countP_lt_of_imp

/-- info: 'Elements.I45Research.exists_maximal_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_maximal_of_descent

/-- info: 'Elements.I45Research.cornerBlocker_layer_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cornerBlocker_layer_separates

/-- info: 'Elements.I45Research.aboveLayer_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aboveLayer_trans

/-- info: 'Elements.I45Research.maximalLayerExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximalLayerExists

/--
info: 'Elements.I45Research.geometricInternalDiagonalExists_of_visibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometricInternalDiagonalExists_of_visibility

/-- info: 'Elements.I45Research.no_side_crossing_of_off_line' does not depend on any axioms -/
#guard_msgs in
#print axioms no_side_crossing_of_off_line

/-- info: 'Elements.I45Research.maximalLayerVisibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximalLayerVisibility

/-- info: 'Elements.I45Research.geometricInternalDiagonalExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms geometricInternalDiagonalExists

end I45Research
end Elements
