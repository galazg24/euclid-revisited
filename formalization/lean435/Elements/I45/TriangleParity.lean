module

public import Elements.I45.FarCap

@[expose] public section


/-!
# I.45 repair — reduction of P05 to a local triangle statement  (WS-V7-A)

After `Elements/I45/FarCap.lean`, the S8A layer (spine rows 18–23) rests on the single
packaged obligation P05 `TriangleBoundaryParityPrinciple` (S4-L5): *a closed polygonal cycle
meets the boundary of a generic nondegenerate triangle an even number of times.*

This module performs the combinatorial half of the S4 argument and thereby reduces P05 to a
**purely local, polygon-free** statement about one segment and one triangle,
`SegmentTriangleCrossingParity`:

> for a nondegenerate triangle `ABC` and a segment `UV` in general position with it, the
> number of triangle sides properly crossed by the open segment `UV` has the same parity as
> the number of endpoints of `UV` lying in the closed triangle.

The step performed here is exactly the "telescoping around the cyclic vertex list" of the S4
checkpoint: each vertex of `F` is the first endpoint of exactly one boundary edge and the
second endpoint of exactly one, so the endpoint labels cancel in pairs.

No axiom, no `sorry`.
-/

namespace Elements
namespace I45Research

universe u

/-! ## 1. Indicators and finite sums -/

open Classical in
/-- The `{0,1}` indicator of a proposition. -/
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by
  classical
  simp [ind, h]

theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by
  classical
  simp [ind, h]

open Classical in
theorem countP_eq_sum_ind {α : Type _} (p : α → Prop) :
    ∀ l : List α, l.countP (fun x => decide (p x)) = (l.map (fun x => ind (p x))).sum := by
  classical
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
      by_cases h : p a
      · simp [ind, List.countP_cons, ih, h, Nat.add_comm]
      · simp [ind, List.countP_cons, ih, h]

theorem sum_map_add {α : Type _} (g h : α → Nat) :
    ∀ l : List α, (l.map (fun x => g x + h x)).sum = (l.map g).sum + (l.map h).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mod_two_congr {α : Type _} {g h : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, g x % 2 = h x % 2) →
      (l.map g).sum % 2 = (l.map h).sum % 2 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
      intro hall
      have h₁ := hall a (List.mem_cons_self ..)
      have h₂ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ## 2. Telescoping around the cyclic edge list -/

variable {P : Type u} [ElemPlane P]

theorem figEdgesAux_sum_pair (f : P → Nat) (first : P) :
    ∀ (t : List P) (a : P),
      ((figEdgesAux first (a :: t)).map (fun e => f e.1 + f e.2)).sum + f a
        = 2 * ((a :: t).map f).sum + f first := by
  intro t
  induction t with
  | nil =>
      intro a
      simp only [figEdgesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | cons b t' ih =>
      intro a
      have hIH := ih b
      simp only [figEdgesAux, List.map_cons, List.sum_cons] at hIH ⊢
      omega

/-- **The telescoping identity.**  Summing any vertex weight over both endpoints of every
boundary edge counts each vertex exactly twice. -/
theorem figEdges_sum_pair (f : P → Nat) {F : Fig P} (hF : F ≠ []) :
    ((figEdges F).map (fun e => f e.1 + f e.2)).sum = 2 * (F.map f).sum := by
  cases F with
  | nil => exact absurd rfl hF
  | cons a t =>
      have h := figEdgesAux_sum_pair f a t a
      show ((figEdgesAux a (a :: t)).map (fun e => f e.1 + f e.2)).sum
        = 2 * ((a :: t).map f).sum
      omega

/-! ## 3. Every vertex lies on the boundary -/

theorem figEdgesAux_exists_fst (first : P) :
    ∀ (t : List P) (a : P) {V : P}, V ∈ a :: t →
      ∃ e ∈ figEdgesAux first (a :: t), e.1 = V := by
  intro t
  induction t with
  | nil =>
      intro a V hV
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
      exact ⟨(a, first), by simp [figEdgesAux], hV.symm⟩
  | cons b t' ih =>
      intro a V hV
      rcases List.mem_cons.mp hV with hVa | hV
      · exact ⟨(a, b), by simp [figEdgesAux], hVa.symm⟩
      · obtain ⟨e, he, hV'⟩ := ih b hV
        exact ⟨e, by simp [figEdgesAux, he], hV'⟩

/-- Every vertex of a figure is a point of its boundary. -/
theorem onBoundary_of_mem {F : Fig P} {V : P} (h : V ∈ F) : OnBoundary F V := by
  cases F with
  | nil => simp at h
  | cons a t =>
      obtain ⟨e, he, hV⟩ := figEdgesAux_exists_fst a t a h
      exact ⟨e, he, Or.inl hV.symm⟩

/-! ## 4. The local triangle statement -/

/-- `Z` lies on the closed boundary of the triangle `ABC`. -/
def OnTriangleBoundary (A B C Z : P) : Prop :=
  OnSegment A B Z ∨ OnSegment B C Z ∨ OnSegment C A Z

/--
**The local obligation P05 reduces to.**  For a nondegenerate triangle and a segment in
general position with it, the number of triangle sides properly crossed by the open segment
has the parity of the number of its endpoints lying in the closed triangle.

No polygon, no cyclic list, no ray and no parity infrastructure occurs here: this is a
statement about five points and one triangle.  It is the only remaining input of the whole
S8A layer.
-/
def SegmentTriangleCrossingParity (P : Type u) [ElemPlane P] : Prop :=
  ∀ {A B C U V : P}, ¬ Collinear A B C →
    ¬ OnTriangleBoundary A B C U → ¬ OnTriangleBoundary A B C V →
    ¬ OnSegment U V A → ¬ OnSegment U V B → ¬ OnSegment U V C →
    (ind (SegMeetsEdge A B (U, V)) + ind (SegMeetsEdge B C (U, V)) +
      ind (SegMeetsEdge C A (U, V))) % 2 =
    (ind (InTri A B C U) + ind (InTri A B C V)) % 2

/-! ## 6. Convexity of the closed triangle

`InTri` is a conjunction of three closed half-plane conditions, so it is convex.  This is one
of the tools the remaining local lemma will need; it is proved here because it is cheap and
independent of that lemma.
-/

theorem inTri_clause_convex [ElemDim P] {l : Line P} {C X Y Z : P}
    (hX : On X l ∨ SameSide l C X) (hY : On Y l ∨ SameSide l C Y) (hb : Btw X Z Y) :
    On Z l ∨ SameSide l C Z := by
  rcases hX with hX | hX
  · rcases hY with hY | hY
    · exact Or.inl (onMid_of_btw hb hX hY)
    · have hZY : SameSide l Z Y :=
        sameSide_of_btw_end (ElemPlane.btw_symm hb) hX hY.2.1
      exact Or.inr (sameSide_trans hY (sameSide_symm hZY))
  · rcases hY with hY | hY
    · have hZX : SameSide l Z X := sameSide_of_btw_end hb hY hX.2.1
      exact Or.inr (sameSide_trans hX (sameSide_symm hZX))
    · exact Or.inr (sameSide_of_btw_of_sameSide hX hY hb)

/-- **The closed triangle is convex.** -/
theorem inTri_convex [ElemDim P] {A B C X Y Z : P}
    (hX : InTri A B C X) (hY : InTri A B C Y) (hb : Btw X Z Y) : InTri A B C Z :=
  ⟨fun l hA hB => inTri_clause_convex (hX.1 l hA hB) (hY.1 l hA hB) hb,
   fun l hB hC => inTri_clause_convex (hX.2.1 l hB hC) (hY.2.1 l hB hC) hb,
   fun l hC hA => inTri_clause_convex (hX.2.2 l hC hA) (hY.2.2 l hC hA) hb⟩

/-! ## 5. The reduction -/

/-- General position of the triangle with `F` puts no vertex of `F` on the triangle's closed
boundary. -/
theorem not_onTriangleBoundary_of_mem {F : Fig P} {A B C V : P}
    (hgen : TriangleVertexGeneric F A B C) (hV : V ∈ F) : ¬ OnTriangleBoundary A B C V := by
  obtain ⟨hAB, hBC, hCA, hA, hB, hC⟩ := hgen
  rintro (h | h | h)
  · rcases h with rfl | rfl | h
    · exact hA (onBoundary_of_mem hV)
    · exact hB (onBoundary_of_mem hV)
    · exact hAB V hV h
  · rcases h with rfl | rfl | h
    · exact hB (onBoundary_of_mem hV)
    · exact hC (onBoundary_of_mem hV)
    · exact hBC V hV h
  · rcases h with rfl | rfl | h
    · exact hC (onBoundary_of_mem hV)
    · exact hA (onBoundary_of_mem hV)
    · exact hCA V hV h

/-- **P05 is reduced to the local statement.**  The polygon-side content of S4-L5 — the
telescoping of the endpoint labels around the cyclic edge list — is proved here; only the
five-point triangle lemma remains. -/
theorem triangleBoundaryParityPrinciple_of_local
    (hloc : SegmentTriangleCrossingParity P) : TriangleBoundaryParityPrinciple P := by
  classical
  intro F A B C hF hnc hgen
  have hFne : F ≠ [] := by
    intro h
    have hlen := hF.1
    rw [h] at hlen
    simp at hlen
  have hsum :
      segCrossings F A B + segCrossings F B C + segCrossings F C A
        = ((figEdges F).map (fun e =>
            ind (SegMeetsEdge A B e) + ind (SegMeetsEdge B C e) +
              ind (SegMeetsEdge C A e))).sum := by
    have h₁ := countP_eq_sum_ind (SegMeetsEdge A B) (figEdges F)
    have h₂ := countP_eq_sum_ind (SegMeetsEdge B C) (figEdges F)
    have h₃ := countP_eq_sum_ind (SegMeetsEdge C A) (figEdges F)
    have e₁ := sum_map_add
      (fun e : P × P => ind (SegMeetsEdge A B e) + ind (SegMeetsEdge B C e))
      (fun e : P × P => ind (SegMeetsEdge C A e)) (figEdges F)
    have e₂ := sum_map_add (fun e : P × P => ind (SegMeetsEdge A B e))
      (fun e : P × P => ind (SegMeetsEdge B C e)) (figEdges F)
    simp only [segCrossings]
    rw [h₁, h₂, h₃, e₁, e₂]
  rw [hsum]
  have hpt : ∀ e ∈ figEdges F,
      (ind (SegMeetsEdge A B e) + ind (SegMeetsEdge B C e) + ind (SegMeetsEdge C A e)) % 2
        = (ind (InTri A B C e.1) + ind (InTri A B C e.2)) % 2 := by
    intro e he
    obtain ⟨h₁, h₂⟩ := figEdges_mem he
    exact hloc hnc
      (not_onTriangleBoundary_of_mem hgen h₁)
      (not_onTriangleBoundary_of_mem hgen h₂)
      (fun h => hgen.2.2.2.1 ⟨e, he, h⟩)
      (fun h => hgen.2.2.2.2.1 ⟨e, he, h⟩)
      (fun h => hgen.2.2.2.2.2 ⟨e, he, h⟩)
  rw [sum_map_mod_two_congr (figEdges F) hpt,
    figEdges_sum_pair (fun Z => ind (InTri A B C Z)) hFne]
  omega

/-- **The S8A endpoint, fully reduced.**  Ray-parity coherence for every accepted simple
polygon — hence ray-independent `Inside`/`Outside` and their exclusivity — follows from the
single local triangle statement. -/
theorem simplePolygonRayParityCoherence_of_local [ElemDim P] [ElemCircleRay P]
    [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    [ElemParallel P] (hloc : SegmentTriangleCrossingParity P) :
    SimplePolygonRayParityCoherenceS8 P :=
  simplePolygonRayParityCoherence_of_triangleParity
    (triangleBoundaryParityPrinciple_of_local hloc)

end I45Research
end Elements
