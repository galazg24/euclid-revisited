module

public import Elements.I45.InternalDiagonal

@[expose] public section


/-!
# I.45 repair — S6 endpoint normalisation and normalised recursive children

Workstream **WS-V7-D**, checkpoint **V7-4** (`docs/PLAN-V7.md` §4): rows **11–17** of
`I45_REPAIR_THEOREM_SPINE.md`, ported from the research artefact
`i45-research/supporting/s6/I45_S6_NormalizedTriangulationSpec.lean` (mathematics in
`S6_NORMALIZED_TRIANGULATION_CHECKPOINT.md`).

The definitional layer of rows 11–15 — `BoundaryEq`, `ArcEndpointNormalize`,
`NormalizedArcChild`, `VertexArcSplitExists`, `NormalizedArcChildrenExists` — is also
consumed by **WS-V7-C** (S8B L11–L18, spine rows 34–42), which is why it is landed first and
separately from the S5 existence work.

Design point carried over verbatim from the research checkpoint: when a genuine internal
diagonal is tangent to a boundary edge at one of its ends, the corresponding raw arc child
has one redundant *straight* boundary vertex.  It is deleted **in that child only**, and at
most the two chord endpoints can ever require deletion.  This removes the R1 `ChordCorners`
representation obstruction without weakening the parent figure class and without introducing
a Steiner point.

No axiom, no `sorry`, no `partial`, no `unsafe`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Spine row 11 — boundary equivalence

**WS-V7-F (V7-6) placement note.**  Four definitions of this module — `BoundaryEq` (§1),
`ArcEndpointNormalize` (§2), `NormalizedArcChild` (§3) and `triFig` (§5) — were promoted to
`Elements/Axioms.lean`, into the sub-section "The I.45 certificate core" immediately above
`Dissect`, because the certificate that `Dissect.triangulated` consumes stores them.  They keep
this namespace and their exact statements; only their file changed.  Every theorem about them
stays here. -/

theorem BoundaryEq.refl (F : Fig P) : BoundaryEq F F := fun _ => Iff.rfl

theorem BoundaryEq.symm {F G : Fig P} (h : BoundaryEq F G) : BoundaryEq G F :=
  fun Z => (h Z).symm

theorem BoundaryEq.trans {F G H : Fig P} (h₁ : BoundaryEq F G) (h₂ : BoundaryEq G H) :
    BoundaryEq F H := fun Z => (h₁ Z).trans (h₂ Z)

/-! ## §2  Spine row 12 — the four exact endpoint geometries -/

/-! ## §3  Spine row 13 — the accepted normalised child -/

/-! ## §4  Spine rows 14 and 15 — the two finite implementation principles

Both are mathematical theorems of the S6 report.  They are named `Prop`s so that each can be
discharged independently rather than hidden as an axiom; row 14 is discharged outright
below (`vertexArcSplitExists`), being pure finite list combinatorics (prerequisite **P07**).
-/

/-- **Spine row 14.**  Every pair of distinct vertices of an all-distinct cyclic list
determines its two arcs. -/
def VertexArcSplitExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ (F : Fig P) (A B : P), AllDistinct F → A ∈ F → B ∈ F → A ≠ B →
    ∃ α β : List P, ArcSplit F A α B β

/--
**Spine row 15.**  A genuine S5 diagonal has two raw arc children; deleting whichever chord
endpoints are straight in the corresponding child produces two boundary-equivalent accepted
simple children, both strictly shorter than the parent.
-/
def NormalizedArcChildrenExists (P : Type u) [ElemPlane P] : Prop :=
  ∀ {F : Fig P} {A B : P} {α β : List P},
    SimpleRectilinearFig F → ArcSplit F A α B β →
    GeometricInternalDiagonal F A B →
    ∃ G₁ G₂ : Fig P,
      NormalizedArcChild F A α B G₁ ∧
      NormalizedArcChild F B β A G₂

/-! ### Row 15, reduced to its irreducible geometric core

Three of the five `NormalizedArcChild` fields — `normalize`, `shorter` and `vertices` — are
finite list facts about the four `ArcEndpointNormalize` shapes and are proved outright here.
What remains of spine row 15 is therefore exactly the two *geometric* fields: that the
normalised child is again in the frozen accepted class (`simple`), and that erasing a
redundant straight vertex does not move the boundary (`boundary`).
-/

/-- The far arc of a genuine internal diagonal is nonempty: were it empty, the chord would be
the closing boundary edge, contradicting nonadjacency. -/
theorem arc_ne_nil_of_nonadj {F : Fig P} {A B : P} {α β : List P}
    (harc : ArcSplit F A α B β) (hnadj : ¬ VertAdj F A B) : β ≠ [] := by
  intro hnil
  subst hnil
  exact hnadj (vertAdj_of_edge (mem_figEdges_of_rot_closing (w := α) harc)).symm

/-- **Row 15, `shorter`.**  Every endpoint-normalised child of a genuine internal diagonal is
strictly shorter than the parent. -/
theorem shorter_of_arcEndpointNormalize {F : Fig P} {A B : P} {α β : List P} {G : Fig P}
    (harc : ArcSplit F A α B β) (hβ : β ≠ [])
    (hn : ArcEndpointNormalize A B α G) : G.length < F.length := by
  have hF : F.length = α.length + β.length + 2 := length_of_arcSplit harc
  have hβ1 : 1 ≤ β.length := by
    cases β with
    | nil => exact absurd rfl hβ
    | cons _ _ => simp
  cases hn with
  | keep => simp only [arcFig, List.length_append, List.length_cons, List.length_nil]; omega
  | @dropStart C γ hα _ =>
      subst hα
      simp only [List.length_append, List.length_cons, List.length_nil] at hF ⊢
      omega
  | @dropEnd γ D hα _ =>
      subst hα
      simp only [List.length_append, List.length_cons, List.length_nil] at hF ⊢
      omega
  | dropBoth => omega

/-- **Row 15, `vertices`.**  Endpoint normalisation introduces no Steiner point. -/
theorem vertices_of_arcEndpointNormalize {F : Fig P} {A B : P} {α β : List P} {G : Fig P}
    (harc : ArcSplit F A α B β) (hn : ArcEndpointNormalize A B α G) :
    ∀ V : P, V ∈ G → V ∈ F := by
  have hmem : ∀ V : P, (V = A ∨ V ∈ α ∨ V = B) → V ∈ F := by
    intro V hV
    refine mem_of_rot_i45 harc ?_
    rcases hV with rfl | h | rfl
    · simp
    · simp [h]
    · simp
  intro V hV
  cases hn with
  | keep =>
      simp only [arcFig] at hV
      rcases List.mem_append.mp hV with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hmem _ (Or.inl rfl)
        · exact hmem _ (Or.inr (Or.inl h))
      · exact hmem _ (Or.inr (Or.inr (List.mem_singleton.mp h)))
  | @dropStart C γ hα _ =>
      subst hα
      rcases List.mem_append.mp hV with h | h
      · exact hmem _ (Or.inr (Or.inl h))
      · exact hmem _ (Or.inr (Or.inr (List.mem_singleton.mp h)))
  | @dropEnd γ D hα _ =>
      subst hα
      rcases List.mem_append.mp hV with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hmem _ (Or.inl rfl)
        · exact hmem _ (Or.inr (Or.inl (List.mem_append_left _ h)))
      · refine hmem _ (Or.inr (Or.inl ?_))
        rw [List.mem_singleton.mp h]
        exact List.mem_append_right _ (by simp)
  | dropBoth => exact hmem _ (Or.inr (Or.inl hV))

/-- **Row 15, packaged.**  Given the two geometric facts about a normalised child, the whole
`NormalizedArcChild` record follows. -/
theorem normalizedArcChild_of_simple_of_boundaryEq {F : Fig P} {A B : P} {α β : List P}
    {G : Fig P}
    (harc : ArcSplit F A α B β) (hnadj : ¬ VertAdj F A B)
    (hn : ArcEndpointNormalize A B α G)
    (hsimple : SimpleRectilinearFig G)
    (hbd : BoundaryEq (arcFig A α B) G) :
    NormalizedArcChild F A α B G :=
  { normalize := hn
    simple := hsimple
    boundary := hbd
    shorter := shorter_of_arcEndpointNormalize harc (arc_ne_nil_of_nonadj harc hnadj) hn
    vertices := vertices_of_arcEndpointNormalize harc hn }

/-! ### Spine row 14 is discharged outright

Row 14 is pure finite list combinatorics over the frozen `Rot`, so it is proved here rather
than left as an obligation.
-/

omit [ElemPlane P] in
/-- Split a list at a specified member. -/
theorem exists_append_cons_of_mem {X : P} : ∀ {L : List P}, X ∈ L →
    ∃ p s : List P, L = p ++ X :: s
  | [], h => by simp at h
  | a :: t, h => by
      rcases List.mem_cons.1 h with h | ht
      · exact ⟨[], t, by simp [h]⟩
      · obtain ⟨p, s, hs⟩ := exists_append_cons_of_mem ht
        exact ⟨a :: p, s, by simp [hs]⟩

/-- **Spine row 14, proved.**  Two distinct vertices of a figure determine its two cyclic
arcs. -/
theorem vertexArcSplitExists : VertexArcSplitExists P := by
  intro F A B _ hA hB hAB
  obtain ⟨p, s, hF⟩ := exists_append_cons_of_mem hA
  rw [hF] at hB
  have hBmem : B ∈ s ++ p := by
    rcases List.mem_append.mp hB with h | h
    · exact List.mem_append_right _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hAB
      · exact List.mem_append_left _ h
  obtain ⟨α, β, hsplit⟩ := exists_append_cons_of_mem hBmem
  refine ⟨α, β, p, A :: s, hF, ?_⟩
  simp only [List.cons_append]
  rw [hsplit]

/-! ## §4b  The edge list of a block-shaped child

Every child produced by `ArcEndpointNormalize` is a **contiguous block** `a :: m ++ [z]` of a
cyclic rotation of the parent.  Its boundary edges are therefore the consecutive pairs of that
block — all of which are parent edges — together with the single *closing* edge `(z, a)`, which
is the only edge that is not inherited.  `chainEdges` names the consecutive pairs, and the
lemmas of this section are the whole combinatorial content of spine row 15.
-/

section Blocks

variable {Q : Type u}

/-- The consecutive pairs of a vertex list: the boundary edges of a figure other than its
cyclic closing edge. -/
def chainEdges : List Q → List (Q × Q)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: chainEdges (b :: t)

@[simp] theorem chainEdges_nil : chainEdges ([] : List Q) = [] := rfl

@[simp] theorem chainEdges_singleton (a : Q) : chainEdges [a] = [] := rfl

@[simp] theorem chainEdges_cons₂ (a b : Q) (t : List Q) :
    chainEdges (a :: b :: t) = (a, b) :: chainEdges (b :: t) := rfl

/-- Both endpoints of a consecutive pair are entries of the list. -/
theorem mem_of_mem_chainEdges : ∀ {l : List Q} {e : Q × Q}, e ∈ chainEdges l →
    e.1 ∈ l ∧ e.2 ∈ l
  | [], _, he => by simp at he
  | [_], _, he => by simp at he
  | _ :: b :: t, e, he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h₁, h₂⟩ := mem_of_mem_chainEdges (l := b :: t) he
        exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

/-- **The edges of a figure are its consecutive pairs together with the closing edge.** -/
theorem figEdgesAux_append_singleton (first z : Q) :
    ∀ l : List Q, figEdgesAux first (l ++ [z]) = chainEdges (l ++ [z]) ++ [(z, first)]
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
      show figEdgesAux first (a :: b :: (t ++ [z])) =
        chainEdges (a :: b :: (t ++ [z])) ++ [(z, first)]
      rw [chainEdges_cons₂]
      show (a, b) :: figEdgesAux first (b :: (t ++ [z])) = _
      simp only [List.cons_append]
      exact congrArg _ (figEdgesAux_append_singleton first z (b :: t))

/-- The boundary edges of a block-shaped vertex list. -/
theorem figEdges_block (a z : Q) (m : List Q) :
    figEdges (a :: m ++ [z]) = chainEdges (a :: m ++ [z]) ++ [(z, a)] :=
  figEdgesAux_append_singleton a z (a :: m)

/-- Appending one vertex to a nonempty list appends exactly one consecutive pair. -/
theorem chainEdges_append_singleton (y : Q) :
    ∀ (L : List Q) (x : Q), chainEdges (L ++ [x, y]) = chainEdges (L ++ [x]) ++ [(x, y)]
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, x => by
      show chainEdges (a :: b :: (t ++ [x, y])) = chainEdges (a :: b :: (t ++ [x])) ++ [(x, y)]
      rw [chainEdges_cons₂, chainEdges_cons₂]
      simp only [List.cons_append]
      exact congrArg _ (chainEdges_append_singleton y (b :: t) x)

/-- The last entry of a list determines itself. -/
theorem eq_of_append_singleton {w w' : List Q} {x y : Q} (h : w ++ [x] = w' ++ [y]) : x = y := by
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at h'
  exact h'.1

end Blocks

omit [ElemPlane P] in
/-- **Every consecutive pair of a contiguous block of a cyclic rotation is a parent edge.** -/
theorem mem_figEdges_of_mem_chainEdges {F : Fig P} :
    ∀ {L u v : List P}, Rot F (u ++ L ++ v) → ∀ {e : P × P}, e ∈ chainEdges L →
      e ∈ figEdges F
  | [], _, _, _, _, he => by simp at he
  | [_], _, _, _, _, he => by simp at he
  | a :: b :: t, u, v, hrot, e, he => by
      rcases List.mem_cons.mp he with rfl | he
      · refine mem_figEdges_of_rot_cons₂ (u := u) (v := t ++ v) ?_
        have : u ++ (a :: b :: t) ++ v = u ++ a :: b :: (t ++ v) := by simp
        exact this ▸ hrot
      · refine mem_figEdges_of_mem_chainEdges (L := b :: t) (u := u ++ [a]) (v := v) ?_ he
        have : u ++ (a :: b :: t) ++ v = (u ++ [a]) ++ (b :: t) ++ v := by simp
        exact this ▸ hrot

/-! ## §4c  The two geometric fields of a normalised child, in general form

Both remaining fields of `NormalizedArcChild` are established once for an abstract *block*
child `a :: m ++ [z]`, from three inputs:

* the block is a contiguous piece of a cyclic rotation of the parent, so all its consecutive
  pairs are parent edges;
* the **closing** segment `za` is covered exactly by the chord `BA` together with a list
  `dropped` of parent edges — empty for `keep`, one edge for `dropStart`/`dropEnd`, two for
  `dropBoth`.  This equation *is* the statement "the deleted vertex is a redundant straight
  point of the child's boundary";
* the two corner conditions at the ends of the closing edge.
-/

omit [ElemPlane P] in
theorem allDistinct_of_append_left : ∀ {L M : List P}, AllDistinct (L ++ M) → AllDistinct L
  | [], _, _ => trivial
  | _ :: _, M, h => ⟨fun x hx => h.1 x (List.mem_append_left M hx), allDistinct_of_append_left h.2⟩

omit [ElemPlane P] in
theorem allDistinct_of_append_right : ∀ {L M : List P}, AllDistinct (L ++ M) → AllDistinct M
  | [], _, h => h
  | _ :: _, _, h => allDistinct_of_append_right h.2

omit [ElemPlane P] in
/-- Edge adjacency is symmetric. -/
theorem edgeAdjacent_symm {e f : P × P} (h : EdgeAdjacent e f) : EdgeAdjacent f e := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- An accepted simple figure exhibits a genuine corner, hence the plane-dimension class. -/
theorem elemDim_of_simpleRectilinearFig {F : Fig P} (hF : SimpleRectilinearFig F) :
    ElemDim P := by
  match F, hF.1 with
  | a :: b :: c :: t, _ =>
      have hab : ((a, b) : P × P) ∈ figEdges (a :: b :: c :: t) :=
        mem_figEdges_of_cons₂ [] (c :: t) rfl
      have hbc : ((b, c) : P × P) ∈ figEdges (a :: b :: c :: t) :=
        mem_figEdges_of_cons₂ [a] t rfl
      have hd := hF.2.1
      exact elemDim_of_not_collinear (hd.1 b (by simp)) (hd.2.1 c (by simp)) (hd.1 c (by simp))
        (hF.2.2.1 _ hab _ hbc rfl (fun h => hd.1 c (by simp) h.symm))

/-- **Splicing a segment at an interior point.**  If `A` is strictly between `B` and `C`, the
closed segment `BC` is exactly the union of the closed segments `BA` and `AC`.  This is the
one-dimensional fact behind every redundant-straight-vertex deletion. -/
theorem onSegment_splice [ElemDim P] {B A C W : P} (h : Btw B A C) :
    OnSegment B C W ↔ (OnSegment B A W ∨ OnSegment A C W) := by
  constructor
  · rintro (rfl | rfl | hb)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hWA : W = A
      · exact Or.inl (Or.inr (Or.inl hWA))
      rcases btw_or_btw_of_onRay (ne₁₃_of_btw hb) (onRay_of_btw_mid hb) (onRay_of_btw_mid h)
        (Ne.symm (ne₁₂_of_btw hb)) (Ne.symm (ne₁₂_of_btw h)) hWA with hc | hc
      · exact Or.inl (Or.inr (Or.inr hc))
      · exact Or.inr (Or.inr (Or.inr (btw_inner hc hb)))
  · rintro ((rfl | rfl | hb) | (rfl | rfl | hb))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (btw_outer hb h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ElemPlane.btw_symm
        (btw_outer (ElemPlane.btw_symm hb) (ElemPlane.btw_symm h))))

/-- **The `simple` field of a normalised child, in general form.** -/
theorem simpleRectilinearFig_block {F : Fig P} {A B a z : P} {m u v : List P}
    {dropped : List (P × P)}
    (hF : SimpleRectilinearFig F)
    (hrot : Rot F (u ++ (a :: m ++ [z]) ++ v))
    (hm : m ≠ [])
    (hAF : A ∈ F) (hBF : B ∈ F) (hvis : BoundaryVisible F A B)
    (hdF : ∀ d ∈ dropped, d ∈ figEdges F)
    (hcov : ∀ W : P, OnSegment z a W →
        OnSegment B A W ∨ ∃ d ∈ dropped, OnSegment d.1 d.2 W)
    (hout : ∀ w ∈ m, (A ≠ w ∧ B ≠ w) ∧ ∀ d ∈ dropped, d.1 ≠ w ∧ d.2 ≠ w)
    (hcz : ∀ y : P, (y, z) ∈ figEdges F → ¬ Collinear y z a)
    (hca : ∀ c : P, (a, c) ∈ figEdges F → ¬ Collinear z a c) :
    SimpleRectilinearFig (a :: m ++ [z]) := by
  have hd : AllDistinct (a :: m ++ [z]) :=
    allDistinct_of_append_right (allDistinct_of_append_left (allDistinct_of_rot hrot hF.2.1))
  have haz : a ≠ z := hd.1 z (by simp)
  have hchainF : ∀ e : P × P, e ∈ chainEdges (a :: m ++ [z]) → e ∈ figEdges F :=
    fun _ he => mem_figEdges_of_mem_chainEdges hrot he
  have hEmem : ∀ e : P × P, e ∈ figEdges (a :: m ++ [z]) ↔
      (e ∈ chainEdges (a :: m ++ [z]) ∨ e = (z, a)) := by
    intro e
    rw [figEdges_block]
    simp
  have hinm : ∀ w : P, w ∈ a :: m ++ [z] → w ≠ a → w ≠ z → w ∈ m := by
    intro w hw h1 h2
    rcases List.mem_cons.mp hw with rfl | hw
    · exact absurd rfl h1
    · rcases List.mem_append.mp hw with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) h2
  -- the closing edge meets no non-adjacent inherited edge
  have key : ∀ f : P × P, f ∈ chainEdges (a :: m ++ [z]) → ¬ EdgeAdjacent ((z, a) : P × P) f →
      ∀ X : P, OnSegment z a X → ¬ OnSegment f.1 f.2 X := by
    intro f hf hadj X hXe hXf
    have hfF : f ∈ figEdges F := hchainF f hf
    have hmem := mem_of_mem_chainEdges hf
    have hf1 : f.1 ∈ m :=
      hinm f.1 hmem.1 (fun h => hadj (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => hadj (Or.inl h.symm))
    have hf2 : f.2 ∈ m :=
      hinm f.2 hmem.2 (fun h => hadj (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => hadj (Or.inr (Or.inl h.symm)))
    rcases hcov X hXe with hchord | ⟨d, hd', hXd⟩
    · rcases hchord with rfl | rfl | hb
      · rcases hXf with h | h | h
        · exact (hout f.1 hf1).1.2 h
        · exact (hout f.2 hf2).1.2 h
        · exact not_btw_vertex_of_edge hF hfF hBF h
      · rcases hXf with h | h | h
        · exact (hout f.1 hf1).1.1 h
        · exact (hout f.2 hf2).1.1 h
        · exact not_btw_vertex_of_edge hF hfF hAF h
      · exact hvis X (ElemPlane.btw_symm hb) ⟨f, hfF, hXf⟩
    · refine hF.2.2.2 d (hdF d hd') f hfF ?_ X hXd hXf
      rintro (h | h | h | h)
      · exact ((hout f.1 hf1).2 d hd').1 h
      · exact ((hout f.2 hf2).2 d hd').1 h
      · exact ((hout f.1 hf1).2 d hd').2 h
      · exact ((hout f.2 hf2).2 d hd').2 h
  refine ⟨?_, hd, ?_, ?_⟩
  · cases m with
    | nil => exact absurd rfl hm
    | cons _ t => simp only [List.length_cons, List.length_append]; omega
  · -- nondegenerate consecutive edges
    intro e he f hf hef hfe
    rcases (hEmem e).1 he with he' | rfl
    · rcases (hEmem f).1 hf with hf' | rfl
      · exact hF.2.2.1 e (hchainF e he') f (hchainF f hf') hef hfe
      · have hz : (e.1, e.2) ∈ figEdges F := hchainF e he'
        rw [hef] at hz
        rw [hef]
        exact hcz e.1 hz
    · rcases (hEmem f).1 hf with hf' | rfl
      · have hz : (f.1, f.2) ∈ figEdges F := hchainF f hf'
        rw [← hef] at hz
        exact hca f.2 hz
      · exact absurd hef haz
  · -- pairwise-disjoint nonadjacent closed edges
    intro e he f hf hadj X hXe
    rcases (hEmem e).1 he with he' | rfl
    · rcases (hEmem f).1 hf with hf' | rfl
      · exact hF.2.2.2 e (hchainF e he') f (hchainF f hf') hadj X hXe
      · intro hXf
        exact key e he' (fun h => hadj (edgeAdjacent_symm h)) X hXf hXe
    · rcases (hEmem f).1 hf with hf' | rfl
      · exact key f hf' hadj X hXe
      · exact absurd (Or.inl rfl) hadj

/-- **The `boundary` field of a normalised child, in general form.** -/
theorem boundaryEq_block {A B a z : P} {α m : List P} {dropped : List (P × P)}
    (hchain : ∀ e : P × P, e ∈ chainEdges (A :: α ++ [B]) ↔
        (e ∈ chainEdges (a :: m ++ [z]) ∨ e ∈ dropped))
    (hcov : ∀ W : P, OnSegment z a W ↔
        (OnSegment B A W ∨ ∃ d ∈ dropped, OnSegment d.1 d.2 W)) :
    BoundaryEq (arcFig A α B) (a :: m ++ [z]) := by
  have hclose : ((z, a) : P × P) ∈ figEdges (a :: m ++ [z]) := by
    rw [figEdges_block]; exact List.mem_append_right _ (by simp)
  have hchord : ((B, A) : P × P) ∈ figEdges (arcFig A α B) := by
    rw [arcFig, figEdges_block]; exact List.mem_append_right _ (by simp)
  intro W
  constructor
  · rintro ⟨e, he, hW⟩
    rw [arcFig, figEdges_block] at he
    rcases List.mem_append.mp he with h | h
    · rcases (hchain e).1 h with h' | h'
      · exact ⟨e, by rw [figEdges_block]; exact List.mem_append_left _ h', hW⟩
      · exact ⟨(z, a), hclose, (hcov W).2 (Or.inr ⟨e, h', hW⟩)⟩
    · have hh : e = (B, A) := by simpa using h
      subst hh
      exact ⟨(z, a), hclose, (hcov W).2 (Or.inl hW)⟩
  · rintro ⟨e, he, hW⟩
    rw [figEdges_block] at he
    rcases List.mem_append.mp he with h | h
    · refine ⟨e, ?_, hW⟩
      rw [arcFig, figEdges_block]
      exact List.mem_append_left _ ((hchain e).2 (Or.inl h))
    · have hh : e = (z, a) := by simpa using h
      subst hh
      rcases (hcov W).1 hW with h' | ⟨d, hd', hWd⟩
      · exact ⟨(B, A), hchord, h'⟩
      · refine ⟨d, ?_, hWd⟩
        rw [arcFig, figEdges_block]
        exact List.mem_append_left _ ((hchain d).2 (Or.inr hd'))

/-! ## §4d  Spine row 15, proved

The endpoint dichotomy below is the exact content of the S6 checkpoint's design point: at an
endpoint of a genuine internal diagonal the incident boundary edge is *either* not collinear
with the chord — R1's clean corner — *or* the endpoint is a redundant straight point of the
child's boundary, and then it is deleted.  The two remaining collinear orders are impossible:
one would put a polygon vertex strictly inside a boundary edge, the other strictly inside the
open chord.
-/

omit [ElemPlane P] in
/-- Entries of the two halves of an all-distinct concatenation are distinct. -/
theorem ne_of_allDistinct_append : ∀ {L M : List P}, AllDistinct (L ++ M) →
    ∀ x ∈ L, ∀ y ∈ M, x ≠ y
  | [], _, _, x, hx, _, _ => by simp at hx
  | a :: L, M, h, x, hx, y, hy => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1 y (List.mem_append_right _ hy)
      · exact ne_of_allDistinct_append h.2 x hx y hy

/-- AUXILIARY.  **Outer transitivity, second form.**  `Btw C A B` and `Btw A B D` give
`Btw C B D`. -/
theorem btw_outer₂ [ElemDim P] {C A B D : P} (h₁ : Btw C A B) (h₂ : Btw A B D) :
    Btw C B D := by
  have hBAC : Btw B A C := ElemPlane.btw_symm h₁
  have hCB : C ≠ B := ne₁₃_of_btw h₁
  have hBD : B ≠ D := ne₂₃_of_btw h₂
  have hCD : C ≠ D := by
    intro hcd
    exact ElemPlane.btw_asymm hBAC (hcd ▸ h₂)
  obtain ⟨l, hCl, hAl, hBl⟩ := ElemPlane.btw_collinear h₁
  have hDl : On D l := on₃_of_btw h₂ hAl hBl
  rcases ElemPlane.btw_total hCl hBl hDl hCB hBD hCD with h | h | h
  · exact h
  · exact absurd h₂ (ElemPlane.btw_asymm (btw_outer hBAC h))
  · exfalso
    rcases btw_or_btw_of_onRay (Ne.symm hCB) (onRay_of_btw_mid (ElemPlane.btw_symm h))
        (onRay_of_btw_mid hBAC) (Ne.symm hBD) (Ne.symm (ne₁₂_of_btw hBAC))
        (Ne.symm (ne₁₃_of_btw h₂)) with hc | hc
    · exact ElemPlane.btw_asymm hc (ElemPlane.btw_symm h₂)
    · exact ElemPlane.btw_asymm hc h₂

/-- **The endpoint dichotomy of the S6 checkpoint.** -/
theorem chord_endpoint_dichotomy {F : Fig P} {A B C : P}
    (hF : SimpleRectilinearFig F) (hvis : BoundaryVisible F A B)
    (hBF : B ∈ F) (hAB : A ≠ B) (hCB : C ≠ B) (hAC : A ≠ C)
    (he : ((A, C) : P × P) ∈ figEdges F ∨ ((C, A) : P × P) ∈ figEdges F) :
    ¬ Collinear B A C ∨ Btw B A C := by
  by_cases hcol : Collinear B A C
  · refine Or.inr ?_
    obtain ⟨l, hBl, hAl, hCl⟩ := hcol
    rcases ElemPlane.btw_total hBl hAl hCl (Ne.symm hAB) hAC (Ne.symm hCB) with h | h | h
    · exact h
    · exfalso
      rcases he with h' | h'
      · exact not_btw_vertex_of_edge hF h' hBF h
      · exact not_btw_vertex_of_edge hF h' hBF (ElemPlane.btw_symm h)
    · exfalso
      refine hvis C (ElemPlane.btw_symm h) ?_
      rcases he with h' | h'
      · exact ⟨(A, C), h', Or.inr (Or.inl rfl)⟩
      · exact ⟨(C, A), h', Or.inl rfl⟩
  · exact Or.inl hcol

/--
**Spine row 15, one arc.**  A genuine internal diagonal's raw arc child has an
endpoint-normalised representative which is again an accepted simple figure, has the same
boundary point set, is strictly shorter than the parent, and introduces no new vertex.
-/
theorem exists_normalizedArcChild {F : Fig P} {A B : P} {α β : List P}
    (hF : SimpleRectilinearFig F) (harc : ArcSplit F A α B β)
    (hdiag : GeometricInternalDiagonal F A B) :
    ∃ G : Fig P, NormalizedArcChild F A α B G := by
  haveI : ElemDim P := elemDim_of_simpleRectilinearFig hF
  have hd : AllDistinct (A :: α ++ B :: β) := allDistinct_of_rot harc hF.2.1
  have hvis : BoundaryVisible F A B := hdiag.visible
  have hAF : A ∈ F := hdiag.memA
  have hBF : B ∈ F := hdiag.memB
  have hAB : A ≠ B := hdiag.ne
  have hnadj : ¬ VertAdj F A B := hdiag.nonadj
  have hα : α ≠ [] :=
    arc_ne_nil_of_nonadj (arcSplit_symm harc) (fun h => hnadj h.symm)
  have hdα : AllDistinct α := allDistinct_of_append_left hd.2
  have hAne : ∀ w, w ∈ α → A ≠ w := fun w hw => hd.1 w (List.mem_append_left _ hw)
  have hBne : ∀ w, w ∈ α → B ≠ w := fun w hw =>
    (ne_of_allDistinct_append hd.2 w hw B (by simp)).symm
  obtain ⟨C, γ, hαC⟩ : ∃ C γ, α = C :: γ := by
    cases α with
    | nil => exact absurd rfl hα
    | cons C γ => exact ⟨C, γ, rfl⟩
  obtain ⟨δ, D, hαD⟩ : ∃ δ D, α = δ ++ [D] := exists_init_last_of_ne_nil_s2 α hα
  have hCα : C ∈ α := by rw [hαC]; simp
  have hDα : D ∈ α := by rw [hαD]; simp
  -- the two chord-incident parent edges
  have hAC : ((A, C) : P × P) ∈ figEdges F := by
    refine mem_figEdges_of_rot_cons₂ (u := []) (v := γ ++ B :: β) ?_
    have h : A :: α ++ B :: β = [] ++ A :: C :: (γ ++ B :: β) := by rw [hαC]; simp
    exact h ▸ harc
  have hDB : ((D, B) : P × P) ∈ figEdges F := by
    refine mem_figEdges_of_rot_cons₂ (u := A :: δ) (v := β) ?_
    have h : A :: α ++ B :: β = (A :: δ) ++ D :: B :: β := by rw [hαD]; simp
    exact h ▸ harc
  -- the two dichotomies
  have hdichA : ¬ Collinear B A C ∨ Btw B A C :=
    chord_endpoint_dichotomy hF hvis hBF hAB
      (Ne.symm (hBne C hCα)) (hAne C hCα) (Or.inl hAC)
  have hdichB : ¬ Collinear A B D ∨ Btw A B D :=
    chord_endpoint_dichotomy hF (fun Z h => hvis Z (ElemPlane.btw_symm h)) hAF
      (Ne.symm hAB) (Ne.symm (hAne D hDα)) (hBne D hDα) (Or.inr hDB)
  -- a straight corner at `A` forces the near arc to have at least two vertices
  have hγ_ne : Btw B A C → γ ≠ [] := by
    intro hbac hnil
    have hCB' : ((C, B) : P × P) ∈ figEdges F := by
      refine mem_figEdges_of_rot_cons₂ (u := [A]) (v := β) ?_
      have h : A :: α ++ B :: β = [A] ++ C :: B :: β := by rw [hαC, hnil]; simp
      exact h ▸ harc
    obtain ⟨l, hBl, hAl, hCl⟩ := ElemPlane.btw_collinear hbac
    exact hF.2.2.1 _ hAC _ hCB' rfl (fun h => hAB h.symm) ⟨l, hAl, hCl, hBl⟩
  -- and symmetrically at `B`
  have hδ_ne : Btw A B D → δ ≠ [] := by
    intro hbd hnil
    have hAD' : ((A, D) : P × P) ∈ figEdges F := by
      refine mem_figEdges_of_rot_cons₂ (u := []) (v := B :: β) ?_
      have h : A :: α ++ B :: β = [] ++ A :: D :: (B :: β) := by rw [hαD, hnil]; simp
      exact h ▸ harc
    obtain ⟨l, hAl, hBl, hDl⟩ := ElemPlane.btw_collinear hbd
    exact hF.2.2.1 _ hAD' _ hDB rfl (fun h => hAB h.symm) ⟨l, hAl, hDl, hBl⟩
  rcases hdichA with hncA | hbac
  · rcases hdichB with hncB | hbd
    · -- **keep**: both corners are clean
      refine ⟨A :: α ++ [B], normalizedArcChild_of_simple_of_boundaryEq harc hnadj
        ArcEndpointNormalize.keep ?_ ?_⟩
      · refine simpleRectilinearFig_block (A := A) (B := B) (u := []) (v := β)
          (dropped := []) hF ?_ hα hAF hBF hvis (by simp) (fun _ h => Or.inl h) ?_ ?_ ?_
        · have h : A :: α ++ B :: β = [] ++ (A :: α ++ [B]) ++ β := by simp
          exact h ▸ harc
        · exact fun w hw => ⟨⟨hAne w hw, hBne w hw⟩, by simp⟩
        · intro y hy
          rw [figEdges_pred_unique hF.2.1 hy hDB]
          exact fun h => hncB (collinear_perm₁₃ h)
        · intro c hc
          rw [figEdges_succ_unique hF.2.1 hc hAC]
          exact hncA
      · exact boundaryEq_block (dropped := []) (by simp) (by simp)
    · -- **dropEnd**: the corner at `B` is straight
      have hδ : δ ≠ [] := hδ_ne hbd
      obtain ⟨δ₀, D', hδD⟩ : ∃ δ₀ D', δ = δ₀ ++ [D'] := exists_init_last_of_ne_nil_s2 δ hδ
      have hδα : ∀ w, w ∈ δ → w ∈ α := fun w hw => by
        rw [hαD]; exact List.mem_append_left _ hw
      have hD'α : D' ∈ α := hδα D' (by rw [hδD]; simp)
      have hD'D : ((D', D) : P × P) ∈ figEdges F := by
        refine mem_figEdges_of_rot_cons₂ (u := A :: δ₀) (v := B :: β) ?_
        have h : A :: α ++ B :: β = (A :: δ₀) ++ D' :: D :: (B :: β) := by
          rw [hαD, hδD]; simp
        exact h ▸ harc
      have hncD'DB : ¬ Collinear D' D B :=
        hF.2.2.1 _ hD'D _ hDB rfl (hBne D' hD'α)
      have hDne : ∀ w, w ∈ δ → D ≠ w := fun w hw =>
        (ne_of_allDistinct_append (hαD ▸ hdα) w hw D (by simp)).symm
      refine ⟨A :: δ ++ [D], normalizedArcChild_of_simple_of_boundaryEq harc hnadj
        (ArcEndpointNormalize.dropEnd hαD hbd) ?_ ?_⟩
      · refine simpleRectilinearFig_block (A := A) (B := B) (u := []) (v := B :: β)
          (dropped := [(D, B)]) hF ?_ hδ hAF hBF hvis (by simpa using hDB) ?_ ?_ ?_ ?_
        · have h : A :: α ++ B :: β = [] ++ (A :: δ ++ [D]) ++ (B :: β) := by rw [hαD]; simp
          exact h ▸ harc
        · intro W hW
          rcases (onSegment_splice (ElemPlane.btw_symm hbd)).1 hW with h | h
          · exact Or.inr ⟨(D, B), by simp, h⟩
          · exact Or.inl h
        · intro w hw
          refine ⟨⟨hAne w (hδα w hw), hBne w (hδα w hw)⟩, ?_⟩
          simp only [List.mem_singleton]
          rintro d rfl
          exact ⟨hDne w hw, hBne w (hδα w hw)⟩
        · intro y hy
          rw [figEdges_pred_unique hF.2.1 hy hD'D]
          rintro ⟨l, hD'l, hDl, hAl⟩
          exact hncD'DB ⟨l, hD'l, hDl, onMid_of_btw hbd hAl hDl⟩
        · intro c hc
          rw [figEdges_succ_unique hF.2.1 hc hAC]
          rintro ⟨l, hDl, hAl, hCl⟩
          exact hncA ⟨l, onMid_of_btw hbd hAl hDl, hAl, hCl⟩
      · refine boundaryEq_block (dropped := [(D, B)]) ?_ ?_
        · intro e
          have h : A :: α ++ [B] = (A :: δ) ++ [D, B] := by rw [hαD]; simp
          rw [h, chainEdges_append_singleton]
          simp
        · intro W
          rw [onSegment_splice (ElemPlane.btw_symm hbd)]
          simp only [List.mem_singleton]
          constructor
          · rintro (h | h)
            · exact Or.inr ⟨(D, B), rfl, h⟩
            · exact Or.inl h
          · rintro (h | ⟨d, rfl, h⟩)
            · exact Or.inr h
            · exact Or.inl h
  · have hγ : γ ≠ [] := hγ_ne hbac
    have hγα : ∀ w, w ∈ γ → w ∈ α := fun w hw => by
      rw [hαC]; exact List.mem_cons_of_mem _ hw
    have hCne : ∀ w, w ∈ γ → C ≠ w := fun w hw => (hαC ▸ hdα).1 w hw
    obtain ⟨C', γ₀, hγC⟩ : ∃ C' γ₀, γ = C' :: γ₀ := by
      cases γ with
      | nil => exact absurd rfl hγ
      | cons C' γ₀ => exact ⟨C', γ₀, rfl⟩
    have hC'α : C' ∈ α := hγα C' (by rw [hγC]; simp)
    have hCC' : ((C, C') : P × P) ∈ figEdges F := by
      refine mem_figEdges_of_rot_cons₂ (u := [A]) (v := γ₀ ++ B :: β) ?_
      have h : A :: α ++ B :: β = [A] ++ C :: C' :: (γ₀ ++ B :: β) := by rw [hαC, hγC]; simp
      exact h ▸ harc
    have hncACC' : ¬ Collinear A C C' :=
      hF.2.2.1 _ hAC _ hCC' rfl (fun h => hAne C' hC'α h.symm)
    rcases hdichB with hncB | hbd
    · -- **dropStart**: the corner at `A` is straight
      refine ⟨C :: γ ++ [B], normalizedArcChild_of_simple_of_boundaryEq harc hnadj
        (ArcEndpointNormalize.dropStart hαC hbac) ?_ ?_⟩
      · refine simpleRectilinearFig_block (A := A) (B := B) (u := [A]) (v := β)
          (dropped := [(A, C)]) hF ?_ hγ hAF hBF hvis (by simpa using hAC) ?_ ?_ ?_ ?_
        · have h : A :: α ++ B :: β = [A] ++ (C :: γ ++ [B]) ++ β := by rw [hαC]; simp
          exact h ▸ harc
        · intro W hW
          rcases (onSegment_splice hbac).1 hW with h | h
          · exact Or.inl h
          · exact Or.inr ⟨(A, C), by simp, h⟩
        · intro w hw
          refine ⟨⟨hAne w (hγα w hw), hBne w (hγα w hw)⟩, ?_⟩
          simp only [List.mem_singleton]
          rintro d rfl
          exact ⟨hAne w (hγα w hw), hCne w hw⟩
        · intro y hy
          rw [figEdges_pred_unique hF.2.1 hy hDB]
          rintro ⟨l, hDl, hBl, hCl⟩
          exact hncB ⟨l, onMid_of_btw hbac hBl hCl, hBl, hDl⟩
        · intro c hc
          rw [figEdges_succ_unique hF.2.1 hc hCC']
          rintro ⟨l, hBl, hCl, hC'l⟩
          exact hncACC' ⟨l, onMid_of_btw hbac hBl hCl, hCl, hC'l⟩
      · refine boundaryEq_block (dropped := [(A, C)]) ?_ ?_
        · intro e
          have h : A :: α ++ [B] = A :: C :: (γ ++ [B]) := by rw [hαC]; simp
          have h2 : C :: γ ++ [B] = C :: (γ ++ [B]) := by simp
          rw [h, chainEdges_cons₂, h2]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.comm
        · intro W
          rw [onSegment_splice hbac]
          simp only [List.mem_singleton]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨(A, C), rfl, h⟩
          · rintro (h | ⟨d, rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr h
    · -- **dropBoth**: both corners are straight
      have hCBD : Btw C B D := btw_outer₂ (ElemPlane.btw_symm hbac) hbd
      obtain ⟨μ, D₀, hγμ⟩ : ∃ μ D₀, γ = μ ++ [D₀] :=
        exists_init_last_of_ne_nil_s2 γ hγ
      have hD₀ : D₀ = D := by
        refine eq_of_append_singleton (w := C :: μ) (w' := δ) ?_
        rw [← hαD, hαC, hγμ]; simp
      rw [hD₀] at hγμ
      have hα2 : α = C :: μ ++ [D] := by rw [hαC, hγμ]; simp
      have hμγ : ∀ w, w ∈ μ → w ∈ γ := fun w hw => by
        rw [hγμ]; exact List.mem_append_left _ hw
      have hμ : μ ≠ [] := by
        intro hnil
        have hCD : ((C, D) : P × P) ∈ figEdges F := by
          refine mem_figEdges_of_rot_cons₂ (u := [A]) (v := B :: β) ?_
          have h : A :: α ++ B :: β = [A] ++ C :: D :: (B :: β) := by
            rw [hα2, hnil]; simp
          exact h ▸ harc
        obtain ⟨l, hCl, hBl, hDl⟩ := ElemPlane.btw_collinear hCBD
        exact hF.2.2.1 _ hAC _ hCD rfl (fun h => hAne D hDα h.symm)
          ⟨l, onMid_of_btw hbac hBl hCl, hCl, hDl⟩
      obtain ⟨μ₀, D', hμD⟩ : ∃ μ₀ D', μ = μ₀ ++ [D'] := exists_init_last_of_ne_nil_s2 μ hμ
      have hμα : ∀ w, w ∈ μ → w ∈ α := fun w hw => hγα w (hμγ w hw)
      have hD'α : D' ∈ α := hμα D' (by rw [hμD]; simp)
      have hD'D : ((D', D) : P × P) ∈ figEdges F := by
        refine mem_figEdges_of_rot_cons₂ (u := A :: C :: μ₀) (v := B :: β) ?_
        have h : A :: α ++ B :: β = (A :: C :: μ₀) ++ D' :: D :: (B :: β) := by
          rw [hα2, hμD]; simp
        exact h ▸ harc
      have hncD'DB : ¬ Collinear D' D B :=
        hF.2.2.1 _ hD'D _ hDB rfl (hBne D' hD'α)
      have hCneμ : ∀ w, w ∈ μ → C ≠ w := fun w hw => hCne w (hμγ w hw)
      have hDneμ : ∀ w, w ∈ μ → D ≠ w := fun w hw =>
        (ne_of_allDistinct_append (hγμ ▸ (hαC ▸ hdα).2) w hw D (by simp)).symm
      refine ⟨C :: μ ++ [D], normalizedArcChild_of_simple_of_boundaryEq harc hnadj ?_ ?_ ?_⟩
      · rw [← hα2]
        exact ArcEndpointNormalize.dropBoth hαC hαD hbac hbd
      · refine simpleRectilinearFig_block (A := A) (B := B) (u := [A]) (v := B :: β)
          (dropped := [(A, C), (D, B)]) hF ?_ hμ hAF hBF hvis ?_ ?_ ?_ ?_ ?_
        · have h : A :: α ++ B :: β = [A] ++ (C :: μ ++ [D]) ++ (B :: β) := by rw [hα2]; simp
          exact h ▸ harc
        · intro d hdm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
          rcases hdm with rfl | rfl
          · exact hAC
          · exact hDB
        · intro W hW
          rcases (onSegment_splice (ElemPlane.btw_symm hCBD)).1 hW with h | h
          · exact Or.inr ⟨(D, B), by simp, h⟩
          · rcases (onSegment_splice hbac).1 h with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨(A, C), by simp, h'⟩
        · intro w hw
          refine ⟨⟨hAne w (hμα w hw), hBne w (hμα w hw)⟩, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro d (rfl | rfl)
          · exact ⟨hAne w (hμα w hw), hCneμ w hw⟩
          · exact ⟨hDneμ w hw, hBne w (hμα w hw)⟩
        · intro y hy
          rw [figEdges_pred_unique hF.2.1 hy hD'D]
          rintro ⟨l, hD'l, hDl, hCl⟩
          exact hncD'DB ⟨l, hD'l, hDl, onMid_of_btw hCBD hCl hDl⟩
        · intro c hc
          rw [figEdges_succ_unique hF.2.1 hc hCC']
          rintro ⟨l, hDl, hCl, hC'l⟩
          exact hncACC'
            ⟨l, onMid_of_btw hbac (onMid_of_btw hCBD hCl hDl) hCl, hCl, hC'l⟩
      · refine boundaryEq_block (dropped := [(A, C), (D, B)]) ?_ ?_
        · intro e
          have h : A :: α ++ [B] = (A :: C :: μ) ++ [D, B] := by rw [hα2]; simp
          have h3 : (A :: C :: μ) ++ [D] = A :: C :: (μ ++ [D]) := by simp
          have h4 : C :: μ ++ [D] = C :: (μ ++ [D]) := by simp
          rw [h, chainEdges_append_singleton, h3, chainEdges_cons₂, h4]
          simp only [List.cons_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false]
          constructor
          · rintro (h' | h' | h') <;> simp [h']
          · rintro (h' | h' | h') <;> simp [h']
        · intro W
          rw [onSegment_splice (ElemPlane.btw_symm hCBD), onSegment_splice hbac]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | h | h)
            · exact Or.inr ⟨(D, B), Or.inr rfl, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨(A, C), Or.inl rfl, h⟩
          · rintro (h | ⟨d, (rfl | rfl), h⟩)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h

/-- The reverse chord of a genuine internal diagonal is one too. -/
theorem GeometricInternalDiagonal.symm {F : Fig P} {A B : P}
    (h : GeometricInternalDiagonal F A B) : GeometricInternalDiagonal F B A :=
  { memA := h.memB
    memB := h.memA
    ne := Ne.symm h.ne
    nonadj := fun hv => h.nonadj hv.symm
    visible := fun Z hZ => h.visible Z (ElemPlane.btw_symm hZ)
    inside := fun Z hZ => h.inside Z (ElemPlane.btw_symm hZ) }

/-- **Spine row 15, proved.** -/
theorem normalizedArcChildrenExists : NormalizedArcChildrenExists P := by
  intro F A B α β hF harc hdiag
  obtain ⟨G₁, h₁⟩ := exists_normalizedArcChild hF harc hdiag
  obtain ⟨G₂, h₂⟩ := exists_normalizedArcChild hF (arcSplit_symm harc) hdiag.symm
  exact ⟨G₁, G₂, h₁, h₂⟩

/-! ## §5  The recursive dissection relation and its triangle leaves -/

omit [ElemPlane P] in
@[simp] theorem triFig_mk (A B C : P) : triFig (A, B, C) = ([A, B, C] : Fig P) := rfl

/-- A figure of exactly three vertices in the accepted class has noncollinear vertices: this
is the third clause of the frozen `SimpleRectilinearFig` at the edge pair `AB`, `BC`. -/
theorem noncollinear_of_length_three {F : Fig P} (hF : SimpleRectilinearFig F) {A B C : P}
    (h : F = [A, B, C]) : ¬ Collinear A B C := by
  subst h
  have hAC : A ≠ C := hF.2.1.1 C (by simp)
  have he : ((A, B) : P × P) ∈ figEdges ([A, B, C] : Fig P) := by
    simp [figEdges, figEdgesAux]
  have hf : ((B, C) : P × P) ∈ figEdges ([A, B, C] : Fig P) := by
    simp [figEdges, figEdgesAux]
  exact hF.2.2.1 _ he _ hf rfl (fun hc => hAC hc.symm)

/--
A triangulation/dissection relation whose recursive split is a *genuine internal diagonal*
and whose recursive children are the boundary-equivalent endpoint-normalised representatives
of §3.

This is the S6 research relation.  It does **not** modify the frozen `Dissect`; the Design T+
root integration (`Dissect.refine` / `Dissect.triangulated`, spine rows 44–45) is phase F.
-/
inductive NDissect {P : Type u} [ElemPlane P] : Fig P → List (Fig P) → Prop where
  | triangle {A B C : P} : ¬ Collinear A B C →
      NDissect ([A, B, C] : Fig P) [[A, B, C]]
  | split {F G₁ G₂ : Fig P} {A B : P} {α β : List P} {ps qs : List (Fig P)} :
      SimpleRectilinearFig F →
      GeometricInternalDiagonal F A B →
      ArcSplit F A α B β →
      NormalizedArcChild F A α B G₁ →
      NormalizedArcChild F B β A G₂ →
      NDissect G₁ ps → NDissect G₂ qs →
      NDissect F (ps ++ qs)

/-- The exact S6 output: a nonempty list of noncollinear triangles, every vertex of every
triangle an original vertex of `F` (no Steiner point), dissecting `F`. -/
def NormalizedTriangulation (F : Fig P) (ts : List (P × P × P)) : Prop :=
  SimpleRectilinearFig F ∧ ts ≠ [] ∧
  (∀ t ∈ ts, ¬ Collinear t.1 t.2.1 t.2.2) ∧
  (∀ t ∈ ts, t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
  NDissect F (ts.map triFig)

/-! ## §6  Spine rows 16 and 17 — the strong-induction assembly

Unlike the ear-only R4 theorem there is no `ProperEarExists` hypothesis.  Unlike the classical
simplicial `n-2` count no triangle-count assertion is made: endpoint normalisation permits a
T-junction at an erased redundant child vertex, which the project's own `CutChain` language
already permits through edge-interior chord endpoints.  Euclid I.45 needs a dissection into
triangles, not a conforming simplicial complex using every boundary vertex.

The termination measure is the *proved* strict shortening `NormalizedArcChild.shorter`, not
an assumed one.
-/

/-- **Spine row 16.**  Strong induction on the vertex count. -/
theorem exists_normalizedTriangulation_aux
    (hD : GeometricInternalDiagonalExists P)
    (hArc : VertexArcSplitExists P)
    (hNorm : NormalizedArcChildrenExists P) :
    ∀ (n : Nat) (F : Fig P), F.length ≤ n → SimpleRectilinearFig F →
      ∃ ts : List (P × P × P), NormalizedTriangulation F ts := by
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
        refine ⟨[(A, B, C)], hF, by simp, ?_, ?_, ?_⟩
        · intro t ht
          rw [List.mem_singleton.mp ht]
          exact hnc
        · intro t ht
          rw [List.mem_singleton.mp ht]
          simp
        · simpa using NDissect.triangle hnc
      · have hlen4 : 4 ≤ F.length := by
          have := hF.1
          omega
        obtain ⟨A, B, hdiag⟩ := hD F hF hlen4
        obtain ⟨α, β, harc⟩ := hArc F A B hF.2.1 hdiag.memA hdiag.memB hdiag.ne
        obtain ⟨G₁, G₂, hn₁, hn₂⟩ := hNorm hF harc hdiag
        have hs₁ : G₁.length < F.length := hn₁.shorter
        have hs₂ : G₂.length < F.length := hn₂.shorter
        obtain ⟨ts₁, htri₁⟩ := ih G₁ (by omega) hn₁.simple
        obtain ⟨ts₂, htri₂⟩ := ih G₂ (by omega) hn₂.simple
        obtain ⟨_, hne₁, hnc₁, hverts₁, hd₁⟩ := htri₁
        obtain ⟨_, hne₂, hnc₂, hverts₂, hd₂⟩ := htri₂
        refine ⟨ts₁ ++ ts₂, hF, ?_, ?_, ?_, ?_⟩
        · intro he
          refine hne₁ ?_
          cases ts₁ with
          | nil => rfl
          | cons a t => simp at he
        · intro t ht
          rcases List.mem_append.mp ht with h | h
          · exact hnc₁ t h
          · exact hnc₂ t h
        · intro t ht
          rcases List.mem_append.mp ht with h | h
          · obtain ⟨h1, h2, h3⟩ := hverts₁ t h
            exact ⟨hn₁.vertices _ h1, hn₁.vertices _ h2, hn₁.vertices _ h3⟩
          · obtain ⟨h1, h2, h3⟩ := hverts₂ t h
            exact ⟨hn₂.vertices _ h1, hn₂.vertices _ h2, hn₂.vertices _ h3⟩
        · rw [List.map_append]
          exact NDissect.split hF hdiag harc hn₁ hn₂ hd₁ hd₂

/-- **Spine row 17.**  Every accepted simple rectilinear figure has a normalised
triangulation — no supplied decomposition, no proper-ear hypothesis, no triangle-count
claim. -/
theorem exists_normalizedTriangulation
    (hD : GeometricInternalDiagonalExists P)
    (hArc : VertexArcSplitExists P)
    (hNorm : NormalizedArcChildrenExists P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation_aux hD hArc hNorm F.length F (Nat.le_refl _) hF

/-- **Spine row 17**, with row 14 already discharged: only the S5 diagonal-existence target
and the S6 normalisation principle remain as inputs. -/
theorem exists_normalizedTriangulation_of_diagonal_and_normalization
    (hD : GeometricInternalDiagonalExists P)
    (hNorm : NormalizedArcChildrenExists P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation hD vertexArcSplitExists hNorm hF

/-- **Spine row 17, with rows 14 and 15 both discharged.**  The S6 layer is now complete: the
*only* input to the normalised triangulation theorem is the S5 geometric internal-diagonal
target of spine row 10. -/
theorem exists_normalizedTriangulation_of_diagonal
    (hD : GeometricInternalDiagonalExists P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation_of_diagonal_and_normalization hD
    normalizedArcChildrenExists hF

/--
**Spine rows 10 and 17 combined, at the current frontier.**  Every accepted simple rectilinear
figure has a normalised triangulation as soon as the two maximal-layer principles of the S5
corner analysis — spine rows 7 and 8 — are supplied.  Nothing else remains: prerequisites P02,
P04, P05 and P07, R4f T1, and spine rows 3, 4, 5, 6, 9, 11–16 are all proved outright.
-/
theorem exists_normalizedTriangulation_of_maximalLayer
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hMax : MaximalLayerExists P)
    (hVis : MaximalLayerVisibility P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation_of_diagonal
    (geometricInternalDiagonalExists_of_maximalLayer hMax hVis) hF

/--
**Spine rows 10 and 17 combined, with spine row 7 proved.**  Every accepted simple rectilinear
figure has a normalised triangulation as soon as the *single* remaining S5 principle — the
maximal-layer visibility of spine row 8 — is supplied.
-/
theorem exists_normalizedTriangulation_of_visibility
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    (hVis : MaximalLayerVisibility P)
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation_of_diagonal
    (geometricInternalDiagonalExists_of_visibility hVis) hF

/--
**Spine row 17, UNCONDITIONAL.**

Every accepted simple rectilinear figure has a normalised triangulation: a nonempty list of
noncollinear triangles, every vertex of every triangle an original vertex of the figure, whose
`NDissect` recursion splits at genuine internal diagonals and whose children are the
boundary-equivalent endpoint-normalised representatives of §3.

No supplied decomposition, no proper-ear hypothesis, no Steiner point, no triangle-count claim,
and — with `geometricInternalDiagonalExists` — no remaining hypothesis of any kind beyond the
frozen `SimpleRectilinearFig` and the Book I interfaces.
-/
theorem exists_normalizedTriangulation_of_simple
    [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {F : Fig P} (hF : SimpleRectilinearFig F) :
    ∃ ts : List (P × P × P), NormalizedTriangulation F ts :=
  exists_normalizedTriangulation_of_diagonal geometricInternalDiagonalExists hF

/-! ## Audit -/

/-- info: 'Elements.I45Research.vertexArcSplitExists' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vertexArcSplitExists

/-- info: 'Elements.I45Research.figEdges_block' does not depend on any axioms -/
#guard_msgs in
#print axioms figEdges_block

/-- info: 'Elements.I45Research.onSegment_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onSegment_splice

/-- info: 'Elements.I45Research.btw_outer₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms btw_outer₂

/-- info: 'Elements.I45Research.simpleRectilinearFig_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simpleRectilinearFig_block

/-- info: 'Elements.I45Research.boundaryEq_block' depends on axioms: [propext] -/
#guard_msgs in
#print axioms boundaryEq_block

/-- info: 'Elements.I45Research.chord_endpoint_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chord_endpoint_dichotomy

/-- info: 'Elements.I45Research.exists_normalizedArcChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_normalizedArcChild

/-- info: 'Elements.I45Research.normalizedArcChildrenExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalizedArcChildrenExists

/--
info: 'Elements.I45Research.exists_normalizedTriangulation_of_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_normalizedTriangulation_of_diagonal

/--
info: 'Elements.I45Research.exists_normalizedTriangulation_of_maximalLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_normalizedTriangulation_of_maximalLayer

/--
info: 'Elements.I45Research.exists_normalizedTriangulation_of_visibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_normalizedTriangulation_of_visibility

/--
info: 'Elements.I45Research.exists_normalizedTriangulation_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_normalizedTriangulation_of_simple

end I45Research
end Elements
