module

public import Elements.I45.TriangleParity

@[expose] public section


/-!
# I.45 repair — the local triangle-parity lemma  (WS-V7-A)

`Elements/I45/TriangleParity.lean` reduces the packaged obligation P05
(`TriangleBoundaryParityPrinciple`) to the single five-point statement
`SegmentTriangleCrossingParity`:

> for a nondegenerate triangle `ABC` and a segment `UV` in general position with it, the
> number of triangle sides properly crossed by the open segment `UV` has the same parity as
> the number of endpoints of `UV` lying in the closed triangle.

This module **proves** that statement, at the bare `ElemPlane` (+ `ElemDim`) interface: no
metric, no coordinates, no Mathlib.  The assumptions consumed are Hilbert-style incidence
and order, `ElemPlane.pasch` and `ElemPlane.two_sides` (through the plane-separation toolkit
of `Elements/Order.lean`), and nothing else.

## Shape of the argument

Write `a`, `b`, `c` for the lines `BC`, `CA`, `AB` (§2, `TriFrame`).  The closed triangle is
the intersection of the three closed half-planes `SideClause B C A`, `SideClause C A B`,
`SideClause A B C` (§1), and a point off the triangle boundary satisfies all three (then it
is interior) or fails exactly one or two of them — never all three (§4, `sideClause_some`).

The reductions that carry the proof are

* a crossing of a *side* is exactly a point of the open segment lying on the corresponding
  *line* and in the closed triangle (§5, `segMeetsEdge_a_iff` and its two rotations);
* along the open segment, "on `U`'s side of `l`" is "before the cut with `l`"
  (§3, `sameSide_iff_btw_cut`);
* if both endpoints are strictly on the bad side of one of the three lines, the open segment
  misses the closed triangle entirely (§3, `bad_of_bad`), so there is no crossing at all.

The parity statement is then a finite case analysis on which clauses fail at `U` and at `V`,
reduced by the cyclic symmetry of the triangle and the `U ↔ V` symmetry to six core
configurations (§7).

No `sorry`, no `axiom`.
-/

namespace Elements
namespace I45Research

universe u

variable {P : Type u} [ElemPlane P]

/-! ## 1.  Half-plane clauses -/

/-- `Z` lies in the closed half-plane bounded by the line `XY` which contains `W`.  The three
conjuncts of `InTri` are exactly the three instances of this predicate. -/
def SideClause (X Y W Z : P) : Prop :=
  ∀ l : Line P, On X l → On Y l → On Z l ∨ SameSide l W Z

theorem inTri_iff_sideClause {A B C Z : P} :
    InTri A B C Z ↔ SideClause A B C Z ∧ SideClause B C A Z ∧ SideClause C A B Z := Iff.rfl

theorem sideClause_of {X Y W Z : P} {l : Line P} (hXY : X ≠ Y)
    (hX : On X l) (hY : On Y l) (h : On Z l ∨ SameSide l W Z) : SideClause X Y W Z := by
  intro m hXm hYm
  exact ElemPlane.line_unique hXY hX hY hXm hYm ▸ h

/-- The failure of a clause, in usable form: off the line, and not on the good side. -/
theorem not_sideClause_iff {X Y W Z : P} {l : Line P} (hXY : X ≠ Y)
    (hX : On X l) (hY : On Y l) (h : ¬ SideClause X Y W Z) :
    ¬ On Z l ∧ ¬ SameSide l W Z :=
  ⟨fun hZ => h (sideClause_of hXY hX hY (Or.inl hZ)),
   fun hs => h (sideClause_of hXY hX hY (Or.inr hs))⟩

/-- `InTri` is invariant under cyclic relabelling of the vertices. -/
theorem inTri_rot {A B C Z : P} : InTri A B C Z ↔ InTri B C A Z :=
  ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

theorem notCollinear_rot {A B C : P} (h : ¬ Collinear A B C) : ¬ Collinear B C A :=
  fun ⟨l, hB, hC, hA⟩ => h ⟨l, hA, hB, hC⟩

theorem onSegment_symm {U V X : P} (h : OnSegment U V X) : OnSegment V U X := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (ElemPlane.btw_symm h))

theorem onTriangleBoundary_rot {A B C Z : P} (h : OnTriangleBoundary B C A Z) :
    OnTriangleBoundary A B C Z := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-! ## 2.  Triangle frames -/

/-- The three side lines of a nondegenerate triangle, named: `a = BC`, `b = CA`, `c = AB`. -/
structure TriFrame (A B C : P) (a b c : Line P) : Prop where
  nc : ¬ Collinear A B C
  Ba : On B a
  Ca : On C a
  Cb : On C b
  Ab : On A b
  Ac : On A c
  Bc : On B c

namespace TriFrame

variable {A B C : P} {a b c : Line P}

/-- The cyclic relabelling `A,B,C ↦ B,C,A` sends the frame `a,b,c` to `b,c,a`. -/
theorem cyc (t : TriFrame A B C a b c) : TriFrame B C A b c a :=
  ⟨notCollinear_rot t.nc, t.Cb, t.Ab, t.Ac, t.Bc, t.Ba, t.Ca⟩

theorem notAa (t : TriFrame A B C a b c) : ¬ On A a := fun h => t.nc ⟨a, h, t.Ba, t.Ca⟩
theorem notBb (t : TriFrame A B C a b c) : ¬ On B b := fun h => t.nc ⟨b, t.Ab, h, t.Cb⟩
theorem notCc (t : TriFrame A B C a b c) : ¬ On C c := fun h => t.nc ⟨c, t.Ac, t.Bc, h⟩

theorem neAB [ElemDim P] (t : TriFrame A B C a b c) : A ≠ B := ne₁₂_of_not_collinear t.nc
theorem neBC [ElemDim P] (t : TriFrame A B C a b c) : B ≠ C := ne₁₂_of_not_collinear t.cyc.nc
theorem neCA [ElemDim P] (t : TriFrame A B C a b c) : C ≠ A :=
  ne₁₂_of_not_collinear t.cyc.cyc.nc

/-- The lines `a` and `b` meet only at `C`. -/
theorem meet_ab (t : TriFrame A B C a b c) {X : P} (hXa : On X a) (hXb : On X b) : X = C := by
  by_contra h
  have hab : a = b := ElemPlane.line_unique h hXa t.Ca hXb t.Cb
  exact t.notAa (by rw [hab]; exact t.Ab)

/-- The lines `b` and `c` meet only at `A`. -/
theorem meet_bc (t : TriFrame A B C a b c) {X : P} (hXb : On X b) (hXc : On X c) : X = A :=
  t.cyc.meet_ab hXb hXc

/-- The lines `c` and `a` meet only at `B`. -/
theorem meet_ca (t : TriFrame A B C a b c) {X : P} (hXc : On X c) (hXa : On X a) : X = B :=
  t.cyc.cyc.meet_ab hXc hXa

end TriFrame

/-- Every nondegenerate triangle carries a frame. -/
theorem exists_triFrame [ElemDim P] {A B C : P} (hnc : ¬ Collinear A B C) :
    ∃ a b c : Line P, TriFrame A B C a b c := by
  obtain ⟨a, hBa, hCa⟩ :=
    ElemPlane.post_1 (ne₁₂_of_not_collinear (P := P) (notCollinear_rot hnc))
  obtain ⟨b, hCb, hAb⟩ :=
    ElemPlane.post_1 (ne₁₂_of_not_collinear (P := P) (notCollinear_rot (notCollinear_rot hnc)))
  obtain ⟨c, hAc, hBc⟩ := ElemPlane.post_1 (ne₁₂_of_not_collinear (P := P) hnc)
  exact ⟨a, b, c, ⟨hnc, hBa, hCa, hCb, hAb, hAc, hBc⟩⟩

/-! ## 3.  Order and side tools along a segment -/

/-- **Chaining of betweenness** (Hilbert's Theorem 5). -/
theorem btw_chain [ElemDim P] {A B C D : P} (h₁ : Btw A B C) (h₂ : Btw B C D) :
    Btw A B D ∧ Btw A C D := by
  have hABD : Btw A B D :=
    btw_of_onRay_extend h₁ (onRay_of_btw h₂) (Ne.symm (ne₁₃_of_btw h₂))
  exact ⟨hABD, ElemPlane.btw_symm (btw_outer (ElemPlane.btw_symm h₂) (ElemPlane.btw_symm hABD))⟩

/-- Two points of one open segment are ordered from its first endpoint. -/
theorem btw_order [ElemDim P] {U V Y Z : P} (hY : Btw U Y V) (hZ : Btw U Z V) (hYZ : Y ≠ Z) :
    Btw U Y Z ∨ Btw U Z Y :=
  btw_or_btw_of_onRay (ne₁₃_of_btw hY) (onRay_of_btw_mid hY) (onRay_of_btw_mid hZ)
    (Ne.symm (ne₁₂_of_btw hY)) (Ne.symm (ne₁₂_of_btw hZ)) hYZ

/-- The order of two interior points of a segment, read from the other endpoint. -/
theorem btw_flip [ElemDim P] {U V Y Z : P} (hZ : Btw U Z V) (h : Btw U Y Z) : Btw V Z Y :=
  ElemPlane.btw_symm (btw_inner h hZ)

/-- A crossing point of `l` inside a segment refutes `SameSide`. -/
theorem not_sameSide_of_cut {l : Line P} {U Y Z : P} (hZl : On Z l) (h : Btw U Z Y) :
    ¬ SameSide l U Y := fun hs => hs.2.2 ⟨Z, hZl, h⟩

/-- The open segment meets a line missing one of its endpoints in at most one point. -/
theorem cut_unique {l : Line P} {U V Y Z : P} (hUl : ¬ On U l)
    (hY : Btw U Y V) (hYl : On Y l) (hZ : Btw U Z V) (hZl : On Z l) : Y = Z := by
  by_contra h
  obtain ⟨g, hUg, hYg, hVg⟩ := ElemPlane.btw_collinear hY
  have hZg : On Z g := onMid_of_btw hZ hUg hVg
  exact hUl (ElemPlane.line_unique h hYg hZg hYl hZl ▸ hUg)

/-- If one endpoint of the segment lies on `l` and the other does not, the open segment
misses `l`. -/
theorem no_cut_of_end_on {l : Line P} {U V : P} (hUl : ¬ On U l) (hVl : On V l) :
    ¬ ∃ Y, On Y l ∧ Btw U Y V := by
  rintro ⟨Y, hYl, hY⟩
  obtain ⟨g, hUg, hYg, hVg⟩ := ElemPlane.btw_collinear hY
  exact hUl (ElemPlane.line_unique (ne₂₃_of_btw hY) hYg hVg hYl hVl ▸ hUg)

/-- **Along the open segment, "on `U`'s side of `l`" means "before the cut".** -/
theorem sameSide_iff_btw_cut [ElemDim P] {l : Line P} {U V Y Z : P} (hUl : ¬ On U l)
    (hZ : Btw U Z V) (hZl : On Z l) (hY : Btw U Y V) (hYZ : Y ≠ Z) :
    SameSide l U Y ↔ Btw U Y Z := by
  constructor
  · intro hs
    rcases btw_order hY hZ hYZ with h | h
    · exact h
    · exact absurd hs (not_sameSide_of_cut hZl h)
  · intro h
    exact sameSide_symm (sameSide_of_btw_end h hZl hUl)

/-- **Weak convexity of a closed half-plane along a segment.**  If both endpoints lie in the
closed half-plane of `l` containing `W`, and not both lie on `l`, every point of the open
segment lies *strictly* inside that half-plane. -/
theorem sameSide_of_weak [ElemDim P] {l : Line P} {W U V Y : P}
    (hU : On U l ∨ SameSide l W U) (hV : On V l ∨ SameSide l W V)
    (hUV : ¬ (On U l ∧ On V l)) (hY : Btw U Y V) : SameSide l W Y := by
  rcases hU with hUl | hUs
  · have hVl : ¬ On V l := fun h => hUV ⟨hUl, h⟩
    have hVs : SameSide l W V := hV.resolve_left hVl
    exact sameSide_trans hVs
      (sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hY) hUl hVl))
  · rcases hV with hVl | hVs
    · exact sameSide_trans hUs (sameSide_symm (sameSide_of_btw_end hY hVl hUs.2.1))
    · exact sameSide_of_btw_of_sameSide hUs hVs hY

/-- In the situation of `sameSide_of_weak` the open segment does not meet `l`. -/
theorem no_cut_of_weak [ElemDim P] {l : Line P} {W U V : P}
    (hU : On U l ∨ SameSide l W U) (hV : On V l ∨ SameSide l W V)
    (hUV : ¬ (On U l ∧ On V l)) : ¬ ∃ Y, On Y l ∧ Btw U Y V := by
  rintro ⟨Y, hYl, hY⟩
  exact (sameSide_of_weak hU hV hUV hY).2.1 hYl

/-- **If both endpoints are strictly on the far side of `l` from `W`, so is every point of
the open segment.** -/
theorem bad_of_bad [ElemDim P] {l : Line P} {W U V Y : P} (hWl : ¬ On W l)
    (hUl : ¬ On U l) (hVl : ¬ On V l)
    (hUb : ¬ SameSide l W U) (hVb : ¬ SameSide l W V) (hY : Btw U Y V) :
    ¬ (On Y l ∨ SameSide l W Y) := by
  have sU : Sep l W U := (sameSide_or_sep hWl hUl).resolve_left hUb
  have sV : Sep l W V := (sameSide_or_sep hWl hVl).resolve_left hVb
  have hno : ¬ ∃ Z, On Z l ∧ Btw U Z V := ElemPlane.two_sides hWl hUl hVl sU.2.2 sV.2.2
  have hUVs : SameSide l U V := ⟨hUl, hVl, hno⟩
  have hUY : SameSide l U Y := sameSide_of_btw_of_sameSide (sameSide_refl hUl) hUVs hY
  rintro (hYl | hYs)
  · exact hno ⟨Y, hYl, hY⟩
  · exact hUb (sameSide_trans hYs (sameSide_symm hUY))

/-- If one endpoint lies on `l` and the other strictly on the far side from `W`, every point
of the open segment is strictly on the far side. -/
theorem bad_of_on_bad {l : Line P} {W U V Y : P} (hUl : On U l)
    (hVl : ¬ On V l) (hVb : ¬ SameSide l W V) (hY : Btw U Y V) :
    ¬ (On Y l ∨ SameSide l W Y) := by
  have hYV : SameSide l Y V := sameSide_of_btw_end (ElemPlane.btw_symm hY) hUl hVl
  rintro (hYl | hYs)
  · exact hYV.1 hYl
  · exact hVb (sameSide_trans hYs hYV)

/-! ## 4.  The closed triangle -/

/-- **The closed side `AB` lies in the closed triangle.** -/
theorem inTri_of_onSegment_ab {A B C Z : P} (hnc : ¬ Collinear A B C)
    (h : OnSegment A B Z) : InTri A B C Z := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hA hB
    refine Or.inl ?_
    rcases h with h | h | hb
    · rw [h]; exact hA
    · rw [h]; exact hB
    · exact onMid_of_btw hb hA hB
  · intro l hB hC
    have hAl : ¬ On A l := fun hA => hnc ⟨l, hA, hB, hC⟩
    rcases h with h | h | hb
    · rw [h]; exact Or.inr (sameSide_refl hAl)
    · rw [h]; exact Or.inl hB
    · exact Or.inr (sameSide_symm (sameSide_of_btw_end hb hB hAl))
  · intro l hC hA
    have hBl : ¬ On B l := fun hB => hnc ⟨l, hA, hB, hC⟩
    rcases h with h | h | hb
    · rw [h]; exact Or.inl hA
    · rw [h]; exact Or.inr (sameSide_refl hBl)
    · exact Or.inr (sameSide_symm (sameSide_of_btw_end (ElemPlane.btw_symm hb) hA hBl))

theorem inTri_of_onSegment_bc {A B C Z : P} (hnc : ¬ Collinear A B C)
    (h : OnSegment B C Z) : InTri A B C Z :=
  inTri_rot.mpr (inTri_of_onSegment_ab (notCollinear_rot hnc) h)

theorem inTri_of_onSegment_ca {A B C Z : P} (hnc : ¬ Collinear A B C)
    (h : OnSegment C A Z) : InTri A B C Z :=
  inTri_rot.mpr (inTri_rot.mpr
    (inTri_of_onSegment_ab (notCollinear_rot (notCollinear_rot hnc)) h))

/-- A point of the line `AB` off the triangle boundary is not in the closed triangle. -/
theorem not_inTri_of_on_c [ElemDim P] {A B C : P} {a b c : Line P} (t : TriFrame A B C a b c)
    {Z : P} (hbd : ¬ OnTriangleBoundary A B C Z) (hZc : On Z c) : ¬ InTri A B C Z := by
  intro hin
  have hZA : Z ≠ A := fun h => hbd (Or.inl (Or.inl h))
  have hZB : Z ≠ B := fun h => hbd (Or.inl (Or.inr (Or.inl h)))
  have hnb : ¬ Btw A Z B := fun h => hbd (Or.inl (Or.inr (Or.inr h)))
  rcases ElemPlane.btw_total t.Ac hZc t.Bc (Ne.symm hZA) hZB t.neAB with h | h | h
  · exact hnb h
  · have hZb : ¬ On Z b := fun hb => hZA (t.meet_bc hb hZc)
    rcases hin.2.2 b t.Cb t.Ab with h' | h'
    · exact hZb h'
    · exact not_sameSide_of_cut t.Ab (ElemPlane.btw_symm h) h'
  · have hZa : ¬ On Z a := fun ha => hZB (t.meet_ca hZc ha)
    rcases hin.2.1 a t.Ba t.Ca with h' | h'
    · exact hZa h'
    · exact not_sameSide_of_cut t.Ba h h'

/-- A point of the closed triangle off the boundary is strictly inside the half-plane of
`AB` containing `C`. -/
theorem sameSide_of_inTri [ElemDim P] {A B C : P} {a b c : Line P} (t : TriFrame A B C a b c)
    {Z : P} (hbd : ¬ OnTriangleBoundary A B C Z) (hin : InTri A B C Z) : SameSide c C Z :=
  (hin.1 c t.Ac t.Bc).resolve_left (fun h => not_inTri_of_on_c t hbd h hin)

/-- **No point is strictly outside all three side lines.**  (In the Cartesian picture: the
three "outer" open half-planes have empty common intersection.) -/
theorem sideClause_some [ElemDim P] {A B C : P} {a b c : Line P} (t : TriFrame A B C a b c)
    {Z : P} : SideClause A B C Z ∨ SideClause B C A Z ∨ SideClause C A B Z := by
  classical
  by_contra hall
  have h1 : ¬ SideClause A B C Z := fun h => hall (Or.inl h)
  have h2 : ¬ SideClause B C A Z := fun h => hall (Or.inr (Or.inl h))
  have h3 : ¬ SideClause C A B Z := fun h => hall (Or.inr (Or.inr h))
  obtain ⟨hZc, hZcs⟩ := not_sideClause_iff t.neAB t.Ac t.Bc h1
  obtain ⟨hZa, hZas⟩ := not_sideClause_iff t.neBC t.Ba t.Ca h2
  obtain ⟨hZb, hZbs⟩ := not_sideClause_iff t.neCA t.Cb t.Ab h3
  obtain ⟨-, -, Q, hQc, hCQZ⟩ := (sameSide_or_sep t.notCc hZc).resolve_left hZcs
  by_cases hQA : Q = A
  · subst hQA
    exact hZb (on₃_of_btw hCQZ t.Cb t.Ab)
  by_cases hQB : Q = B
  · subst hQB
    exact hZa (on₃_of_btw hCQZ t.Ca t.Ba)
  have hQa : ¬ On Q a := fun h => hQB (t.meet_ca hQc h)
  have hQb : ¬ On Q b := fun h => hQA (t.meet_bc h hQc)
  have hQZa : SameSide a Q Z := sameSide_of_btw_end (ElemPlane.btw_symm hCQZ) t.Ca hZa
  rcases ElemPlane.btw_total t.Ac hQc t.Bc (fun h => hQA h.symm) hQB t.neAB with h | h | h
  · exact hZas (sameSide_trans (sameSide_symm (sameSide_of_btw_end h t.Ba t.notAa)) hQZa)
  · exact hZas (sameSide_trans (sameSide_of_btw_end h t.Ba hQa) hQZa)
  · exact hZbs (sameSide_trans (sameSide_of_btw_end (ElemPlane.btw_symm h) t.Ab hQb)
      (sameSide_of_btw_end (ElemPlane.btw_symm hCQZ) t.Cb hZb))

/-- A point of the line `BC` in the closed triangle, distinct from `B` and `C`, lies strictly
inside the side `BC`. -/
theorem btw_of_inTri_on_a [ElemDim P] {A B C : P} {a b c : Line P} (t : TriFrame A B C a b c)
    {X : P} (hXa : On X a) (hXB : X ≠ B) (hXC : X ≠ C) (hin : InTri A B C X) : Btw B X C := by
  rcases ElemPlane.btw_total t.Ba hXa t.Ca (Ne.symm hXB) hXC t.neBC with h | h | h
  · exact h
  · have hXc : ¬ On X c := fun hc => hXB (t.meet_ca hc hXa)
    rcases hin.1 c t.Ac t.Bc with h' | h'
    · exact absurd h' hXc
    · exact absurd h' (not_sameSide_of_cut t.Bc (ElemPlane.btw_symm h))
  · have hXb : ¬ On X b := fun hb => hXC (t.meet_ab hXa hb)
    rcases hin.2.2 b t.Cb t.Ab with h' | h'
    · exact absurd h' hXb
    · exact absurd h' (not_sameSide_of_cut t.Cb h)

/-! ## 5.  Crossings -/

/-- **A crossing of the side `BC` by the open segment `UV` is exactly a point of the open
segment which lies on the line `BC` and in the closed triangle.** -/
theorem segMeetsEdge_a_iff [ElemDim P] {A B C : P} {a b c : Line P} (t : TriFrame A B C a b c)
    {U V : P} (hB : ¬ OnSegment U V B) (hC : ¬ OnSegment U V C) :
    SegMeetsEdge B C (U, V) ↔ ∃ X, Btw U X V ∧ On X a ∧ InTri A B C X := by
  constructor
  · rintro ⟨X, hbtw, hseg⟩
    exact ⟨X, hseg, onMid_of_btw hbtw t.Ba t.Ca,
      inTri_of_onSegment_bc t.nc (Or.inr (Or.inr hbtw))⟩
  · rintro ⟨X, hseg, hXa, hin⟩
    have hXB : X ≠ B := fun h => hB (Or.inr (Or.inr (by rw [← h]; exact hseg)))
    have hXC : X ≠ C := fun h => hC (Or.inr (Or.inr (by rw [← h]; exact hseg)))
    exact ⟨X, btw_of_inTri_on_a t hXa hXB hXC hin, hseg⟩

/-! ## 6.  The parity goal and its symmetries -/

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

/-- The statement to be proved, for one labelled triangle and one ordered segment. -/
def ParityGoal (A B C U V : P) : Prop :=
  (ind (SegMeetsEdge A B (U, V)) + ind (SegMeetsEdge B C (U, V)) +
    ind (SegMeetsEdge C A (U, V))) % 2 = (ind (InTri A B C U) + ind (InTri A B C V)) % 2

theorem parityGoal_cyc {A B C U V : P} (h : ParityGoal B C A U V) : ParityGoal A B C U V := by
  have eU : ind (InTri B C A U) = ind (InTri A B C U) := ind_congr inTri_rot.symm
  have eV : ind (InTri B C A V) = ind (InTri A B C V) := ind_congr inTri_rot.symm
  simp only [ParityGoal] at h ⊢
  rw [eU, eV] at h
  omega

theorem segMeetsEdge_swap {X Y U V : P} : SegMeetsEdge X Y (U, V) ↔ SegMeetsEdge X Y (V, U) :=
  ⟨fun ⟨Z, h1, h2⟩ => ⟨Z, h1, ElemPlane.btw_symm h2⟩,
   fun ⟨Z, h1, h2⟩ => ⟨Z, h1, ElemPlane.btw_symm h2⟩⟩

theorem parityGoal_swap {A B C U V : P} (h : ParityGoal A B C V U) : ParityGoal A B C U V := by
  have e1 : ind (SegMeetsEdge A B (V, U)) = ind (SegMeetsEdge A B (U, V)) :=
    ind_congr segMeetsEdge_swap.symm
  have e2 : ind (SegMeetsEdge B C (V, U)) = ind (SegMeetsEdge B C (U, V)) :=
    ind_congr segMeetsEdge_swap.symm
  have e3 : ind (SegMeetsEdge C A (V, U)) = ind (SegMeetsEdge C A (U, V)) :=
    ind_congr segMeetsEdge_swap.symm
  simp only [ParityGoal] at h ⊢
  rw [e1, e2, e3] at h
  omega

/-- The general-position hypotheses of `SegmentTriangleCrossingParity`, bundled. -/
structure Config (A B C U V : P) : Prop where
  nc : ¬ Collinear A B C
  bU : ¬ OnTriangleBoundary A B C U
  bV : ¬ OnTriangleBoundary A B C V
  sA : ¬ OnSegment U V A
  sB : ¬ OnSegment U V B
  sC : ¬ OnSegment U V C

namespace Config

variable {A B C U V : P}

theorem cyc (h : Config A B C U V) : Config B C A U V :=
  ⟨notCollinear_rot h.nc, fun x => h.bU (onTriangleBoundary_rot x),
   fun x => h.bV (onTriangleBoundary_rot x), h.sB, h.sC, h.sA⟩

theorem swap (h : Config A B C U V) : Config A B C V U :=
  ⟨h.nc, h.bV, h.bU, fun x => h.sA (onSegment_symm x), fun x => h.sB (onSegment_symm x),
   fun x => h.sC (onSegment_symm x)⟩

end Config

/-! ## 7.  The core configurations -/

section Core

variable {A B C U V : P} {a b c : Line P}

/-- **Both endpoints in the closed triangle: no side is crossed.** -/
theorem no_cross_of_both_in [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : InTri A B C U) (hV : InTri A B C V) : ¬ SegMeetsEdge A B (U, V) := by
  rintro ⟨X, hbtw, hseg⟩
  have hUc : SameSide c C U := sameSide_of_inTri t cfg.bU hU
  have hVc : SameSide c C V := sameSide_of_inTri t cfg.bV hV
  exact (sameSide_of_weak (Or.inr hUc) (Or.inr hVc) (fun h => hUc.2.1 h.1) hseg).2.1
    (onMid_of_btw hbtw t.Ac t.Bc)

theorem core_both_in [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : InTri A B C U) (hV : InTri A B C V) : ParityGoal A B C U V := by
  have h1 : ¬ SegMeetsEdge A B (U, V) := no_cross_of_both_in t cfg hU hV
  have h2 : ¬ SegMeetsEdge B C (U, V) :=
    no_cross_of_both_in t.cyc cfg.cyc (inTri_rot.mp hU) (inTri_rot.mp hV)
  have h3 : ¬ SegMeetsEdge C A (U, V) :=
    no_cross_of_both_in t.cyc.cyc cfg.cyc.cyc (inTri_rot.mp (inTri_rot.mp hU))
      (inTri_rot.mp (inTri_rot.mp hV))
  simp only [ParityGoal]
  rw [ind_neg h1, ind_neg h2, ind_neg h3, ind_pos hU, ind_pos hV]

/-- **Both endpoints strictly beyond the line `BC`: the segment misses the triangle.** -/
theorem not_inTri_of_common_bad [ElemDim P] (t : TriFrame A B C a b c) {X : P}
    (hU : ¬ SideClause B C A U) (hV : ¬ SideClause B C A V) (hX : Btw U X V) :
    ¬ InTri A B C X := by
  obtain ⟨hUa, hUs⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hU
  obtain ⟨hVa, hVs⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hV
  intro hin
  exact bad_of_bad t.notAa hUa hVa hUs hVs hX (hin.2.1 a t.Ba t.Ca)

/-- If no point of the open segment lies in the closed triangle, no side is crossed. -/
theorem no_cross_of_miss {A B C U V : P} (hnc : ¬ Collinear A B C)
    (h : ∀ X, Btw U X V → ¬ InTri A B C X) :
    ¬ SegMeetsEdge A B (U, V) ∧ ¬ SegMeetsEdge B C (U, V) ∧ ¬ SegMeetsEdge C A (U, V) :=
  ⟨fun ⟨X, hb, hs⟩ => h X hs (inTri_of_onSegment_ab hnc (Or.inr (Or.inr hb))),
   fun ⟨X, hb, hs⟩ => h X hs (inTri_of_onSegment_bc hnc (Or.inr (Or.inr hb))),
   fun ⟨X, hb, hs⟩ => h X hs (inTri_of_onSegment_ca hnc (Or.inr (Or.inr hb)))⟩

/-- The parity goal whenever the open segment misses the closed triangle and neither endpoint
lies in it. -/
theorem parityGoal_of_miss {A B C U V : P} (hnc : ¬ Collinear A B C)
    (h : ∀ X, Btw U X V → ¬ InTri A B C X) (hU : ¬ InTri A B C U) (hV : ¬ InTri A B C V) :
    ParityGoal A B C U V := by
  obtain ⟨h1, h2, h3⟩ := no_cross_of_miss hnc h
  simp only [ParityGoal]
  rw [ind_neg h1, ind_neg h2, ind_neg h3, ind_neg hU, ind_neg hV]

/-- **Core 1.**  Both endpoints strictly beyond one side line. -/
theorem core_common_bad [ElemDim P] (t : TriFrame A B C a b c)
    (hU : ¬ SideClause B C A U) (hV : ¬ SideClause B C A V) : ParityGoal A B C U V :=
  parityGoal_of_miss t.nc (fun _ hX => not_inTri_of_common_bad t hU hV hX)
    (fun h => hU h.2.1) (fun h => hV h.2.1)

/-- **Core 2.**  One endpoint on a side line, the other strictly beyond it. -/
theorem core_on_bad [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hUa : On U a) (hV : ¬ SideClause B C A V) : ParityGoal A B C U V := by
  obtain ⟨hVa, hVs⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hV
  refine parityGoal_of_miss t.nc (fun X hX hin => ?_) ?_ (fun h => hV h.2.1)
  · exact bad_of_on_bad hUa hVa hVs hX (hin.2.1 a t.Ba t.Ca)
  · exact fun h => not_inTri_of_on_c t.cyc cfg.cyc.bU hUa (inTri_rot.mp h)

/-- The order of two interior points of a segment, read from the far endpoint. -/
theorem btw_from_V_iff [ElemDim P] {U V Y Z : P} (hY : Btw U Y V) (hZ : Btw U Z V) :
    Btw V Z Y ↔ Btw U Y Z :=
  ⟨fun h => ElemPlane.btw_symm (btw_inner h (ElemPlane.btw_symm hY)),
   fun h => ElemPlane.btw_symm (btw_inner h hZ)⟩

/-- **The side `BC` is crossed exactly when the cut with the line `BC` lies in the closed
triangle.** -/
theorem segMeets_a_iff_inTri [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    {Ya : P} (hUal : ¬ On U a) (hYaa : On Ya a) (hUYaV : Btw U Ya V) :
    SegMeetsEdge B C (U, V) ↔ InTri A B C Ya := by
  constructor
  · rintro ⟨Y, hbtw, hseg⟩
    have hY : Y = Ya := cut_unique hUal hseg (onMid_of_btw hbtw t.Ba t.Ca) hUYaV hYaa
    rw [hY] at hbtw
    exact inTri_of_onSegment_bc t.nc (Or.inr (Or.inr hbtw))
  · intro hin
    have hYaB : Ya ≠ B := fun h => cfg.sB (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
    have hYaC : Ya ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
    exact ⟨Ya, btw_of_inTri_on_a t hYaa hYaB hYaC hin, hUYaV⟩

/-- **Core 3.**  One endpoint interior, the other failing exactly the clause of `AB`. -/
theorem core_in_out_1 [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : InTri A B C U) (hVc : ¬ SideClause A B C V)
    (hVa : SideClause B C A V) (hVb : SideClause C A B V) : ParityGoal A B C U V := by
  have hUc : SameSide c C U := sameSide_of_inTri t cfg.bU hU
  have hUa : SameSide a A U := sameSide_of_inTri t.cyc cfg.cyc.bU (inTri_rot.mp hU)
  have hUb : SameSide b B U :=
    sameSide_of_inTri t.cyc.cyc cfg.cyc.cyc.bU (inTri_rot.mp (inTri_rot.mp hU))
  obtain ⟨hVcl, hVcs⟩ := not_sideClause_iff t.neAB t.Ac t.Bc hVc
  obtain ⟨-, -, X, hXc, hUXV⟩ : Sep c U V := by
    rcases sameSide_or_sep hUc.2.1 hVcl with hs | hs
    · exact absurd (sameSide_trans hUc hs) hVcs
    · exact hs
  have hXin : InTri A B C X :=
    ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inl hXc),
     sideClause_of t.neBC t.Ba t.Ca (Or.inr
       (sameSide_of_weak (Or.inr hUa) (hVa a t.Ba t.Ca) (fun h => hUa.2.1 h.1) hUXV)),
     sideClause_of t.neCA t.Cb t.Ab (Or.inr
       (sameSide_of_weak (Or.inr hUb) (hVb b t.Cb t.Ab) (fun h => hUb.2.1 h.1) hUXV))⟩
  have hAB : SegMeetsEdge A B (U, V) :=
    (segMeets_a_iff_inTri t.cyc.cyc cfg.cyc.cyc hUc.2.1 hXc hUXV).mpr
      (inTri_rot.mp (inTri_rot.mp hXin))
  have hBC : ¬ SegMeetsEdge B C (U, V) := by
    rintro ⟨Y, hbtw, hseg⟩
    exact no_cut_of_weak (Or.inr hUa) (hVa a t.Ba t.Ca) (fun h => hUa.2.1 h.1)
      ⟨Y, onMid_of_btw hbtw t.Ba t.Ca, hseg⟩
  have hCA : ¬ SegMeetsEdge C A (U, V) := by
    rintro ⟨Y, hbtw, hseg⟩
    exact no_cut_of_weak (Or.inr hUb) (hVb b t.Cb t.Ab) (fun h => hUb.2.1 h.1)
      ⟨Y, onMid_of_btw hbtw t.Cb t.Ab, hseg⟩
  have hVn : ¬ InTri A B C V := fun h => hVc h.1
  simp only [ParityGoal]
  rw [ind_pos hAB, ind_neg hBC, ind_neg hCA, ind_pos hU, ind_neg hVn]

/-- **Core 4.**  One endpoint interior, the other failing exactly the clauses of `BC`
and `CA`. -/
theorem core_in_out_2 [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : InTri A B C U) (hVa : ¬ SideClause B C A V) (hVb : ¬ SideClause C A B V)
    (hVc : SideClause A B C V) : ParityGoal A B C U V := by
  classical
  have hUc : SameSide c C U := sameSide_of_inTri t cfg.bU hU
  have hUa : SameSide a A U := sameSide_of_inTri t.cyc cfg.cyc.bU (inTri_rot.mp hU)
  have hUb : SameSide b B U :=
    sameSide_of_inTri t.cyc.cyc cfg.cyc.cyc.bU (inTri_rot.mp (inTri_rot.mp hU))
  obtain ⟨hVal, hVas⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hVa
  obtain ⟨hVbl, hVbs⟩ := not_sideClause_iff t.neCA t.Cb t.Ab hVb
  obtain ⟨-, -, Ya, hYaa, hUYaV⟩ : Sep a U V := by
    rcases sameSide_or_sep hUa.2.1 hVal with hs | hs
    · exact absurd (sameSide_trans hUa hs) hVas
    · exact hs
  obtain ⟨-, -, Yb, hYbb, hUYbV⟩ : Sep b U V := by
    rcases sameSide_or_sep hUb.2.1 hVbl with hs | hs
    · exact absurd (sameSide_trans hUb hs) hVbs
    · exact hs
  have hYaC : Ya ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
  have hYbC : Yb ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYbV)))
  have hYab : Ya ≠ Yb := fun h => hYaC (t.meet_ab hYaa (by rw [h]; exact hYbb))
  have hcgood : ∀ Y, Btw U Y V → SameSide c C Y := fun Y hY =>
    sameSide_of_weak (Or.inr hUc) (hVc c t.Ac t.Bc) (fun h => hUc.2.1 h.1) hY
  have hAB : ¬ SegMeetsEdge A B (U, V) := by
    rintro ⟨Y, hbtw, hseg⟩
    exact (hcgood Y hseg).2.1 (onMid_of_btw hbtw t.Ac t.Bc)
  have hVn : ¬ InTri A B C V := fun h => hVa h.2.1
  have hYaIn : InTri A B C Ya ↔ Btw U Ya Yb := by
    constructor
    · intro hin
      exact (sameSide_iff_btw_cut hUb.2.1 hUYbV hYbb hUYaV hYab).mp
        (sameSide_trans (sameSide_symm hUb)
          ((hin.2.2 b t.Cb t.Ab).resolve_left (fun hb => hYaC (t.meet_ab hYaa hb))))
    · intro h
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (hcgood Ya hUYaV)),
        sideClause_of t.neBC t.Ba t.Ca (Or.inl hYaa),
        sideClause_of t.neCA t.Cb t.Ab (Or.inr (sameSide_trans hUb
          ((sameSide_iff_btw_cut hUb.2.1 hUYbV hYbb hUYaV hYab).mpr h)))⟩
  have hYbIn : InTri A B C Yb ↔ Btw U Yb Ya := by
    constructor
    · intro hin
      exact (sameSide_iff_btw_cut hUa.2.1 hUYaV hYaa hUYbV (Ne.symm hYab)).mp
        (sameSide_trans (sameSide_symm hUa)
          ((hin.2.1 a t.Ba t.Ca).resolve_left (fun ha => hYbC (t.meet_ab ha hYbb))))
    · intro h
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (hcgood Yb hUYbV)),
        sideClause_of t.neBC t.Ba t.Ca (Or.inr (sameSide_trans hUa
          ((sameSide_iff_btw_cut hUa.2.1 hUYaV hYaa hUYbV (Ne.symm hYab)).mpr h))),
        sideClause_of t.neCA t.Cb t.Ab (Or.inl hYbb)⟩
  have eBC : SegMeetsEdge B C (U, V) ↔ InTri A B C Ya :=
    segMeets_a_iff_inTri t cfg hUa.2.1 hYaa hUYaV
  have eCA : SegMeetsEdge C A (U, V) ↔ InTri A B C Yb :=
    (segMeets_a_iff_inTri t.cyc cfg.cyc hUb.2.1 hYbb hUYbV).trans inTri_rot.symm
  rcases btw_order hUYaV hUYbV hYab with h | h
  · have h1 : SegMeetsEdge B C (U, V) := eBC.mpr (hYaIn.mpr h)
    have h2 : ¬ SegMeetsEdge C A (U, V) := fun hx => not_btw_acb h (hYbIn.mp (eCA.mp hx))
    simp only [ParityGoal]
    rw [ind_neg hAB, ind_pos h1, ind_neg h2, ind_pos hU, ind_neg hVn]
  · have h1 : ¬ SegMeetsEdge B C (U, V) := fun hx => not_btw_acb h (hYaIn.mp (eBC.mp hx))
    have h2 : SegMeetsEdge C A (U, V) := eCA.mpr (hYbIn.mpr h)
    simp only [ParityGoal]
    rw [ind_neg hAB, ind_neg h1, ind_pos h2, ind_pos hU, ind_neg hVn]

/-! ### Points of a side line, off the closed side -/

theorem btw_of_on_c_bad_b [ElemDim P] (t : TriFrame A B C a b c) {Z : P}
    (hbd : ¬ OnTriangleBoundary A B C Z) (hZc : On Z c) (h : ¬ SideClause C A B Z) :
    Btw Z A B := by
  have hZA : Z ≠ A := fun e => hbd (Or.inl (Or.inl e))
  have hZB : Z ≠ B := fun e => hbd (Or.inl (Or.inr (Or.inl e)))
  have hnb : ¬ Btw A Z B := fun e => hbd (Or.inl (Or.inr (Or.inr e)))
  rcases ElemPlane.btw_total t.Ac hZc t.Bc (Ne.symm hZA) hZB t.neAB with e | e | e
  · exact absurd e hnb
  · exact e
  · exact absurd (sideClause_of t.neCA t.Cb t.Ab (Or.inr
      (sameSide_of_btw_end (ElemPlane.btw_symm e) t.Ab
        (fun hb => hZA (t.meet_bc hb hZc))))) h

theorem btw_of_on_c_bad_a [ElemDim P] (t : TriFrame A B C a b c) {Z : P}
    (hbd : ¬ OnTriangleBoundary A B C Z) (hZc : On Z c) (h : ¬ SideClause B C A Z) :
    Btw A B Z := by
  have hZA : Z ≠ A := fun e => hbd (Or.inl (Or.inl e))
  have hZB : Z ≠ B := fun e => hbd (Or.inl (Or.inr (Or.inl e)))
  have hnb : ¬ Btw A Z B := fun e => hbd (Or.inl (Or.inr (Or.inr e)))
  rcases ElemPlane.btw_total t.Ac hZc t.Bc (Ne.symm hZA) hZB t.neAB with e | e | e
  · exact absurd e hnb
  · exact absurd (sideClause_of t.neBC t.Ba t.Ca (Or.inr
      (sameSide_of_btw_end e t.Ba (fun ha => hZB (t.meet_ca hZc ha))))) h
  · exact e

/-- **Core 5.**  Both endpoints on the line `AB`, off the closed side. -/
theorem core_both_on_c [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hUc : On U c) (hVc : On V c) : ParityGoal A B C U V := by
  classical
  by_cases hUa : SideClause B C A U
  · have hUb : ¬ SideClause C A B U := fun hUb =>
      not_inTri_of_on_c t cfg.bU hUc
        ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inl hUc), hUa, hUb⟩
    by_cases hVa : SideClause B C A V
    · have hVb : ¬ SideClause C A B V := fun hVb =>
        not_inTri_of_on_c t cfg.bV hVc
          ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inl hVc), hVa, hVb⟩
      exact parityGoal_cyc (core_common_bad t.cyc hUb hVb)
    · exact absurd (show OnSegment U V A from Or.inr (Or.inr
        (btw_chain (btw_of_on_c_bad_b t cfg.bU hUc hUb)
          (btw_of_on_c_bad_a t cfg.bV hVc hVa)).1)) cfg.sA
  · by_cases hVa : SideClause B C A V
    · have hVb : ¬ SideClause C A B V := fun hVb =>
        not_inTri_of_on_c t cfg.bV hVc
          ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inl hVc), hVa, hVb⟩
      exact absurd (show OnSegment U V A from Or.inr (Or.inr (ElemPlane.btw_symm
        (btw_chain (btw_of_on_c_bad_b t cfg.bV hVc hVb)
          (btw_of_on_c_bad_a t cfg.bU hUc hUa)).1))) cfg.sA
    · exact core_common_bad t hUa hVa

/-- **Core 6.**  `U` fails exactly the clause of `BC`, `V` exactly the clause of `CA`. -/
theorem core_11 [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hUa : ¬ SideClause B C A U) (hUb : SideClause C A B U) (hUc : SideClause A B C U)
    (hVa : SideClause B C A V) (hVb : ¬ SideClause C A B V) (hVc : SideClause A B C V) :
    ParityGoal A B C U V := by
  classical
  obtain ⟨hUal, hUas⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hUa
  obtain ⟨hVbl, hVbs⟩ := not_sideClause_iff t.neCA t.Cb t.Ab hVb
  have hUn : ¬ InTri A B C U := fun h => hUa h.2.1
  have hVn : ¬ InTri A B C V := fun h => hVb h.2.2
  by_cases hboth : On U c ∧ On V c
  · exact core_both_on_c t cfg hboth.1 hboth.2
  have hAB : ¬ SegMeetsEdge A B (U, V) := by
    rintro ⟨Y, hbtw, hseg⟩
    exact no_cut_of_weak (hUc c t.Ac t.Bc) (hVc c t.Ac t.Bc) hboth
      ⟨Y, onMid_of_btw hbtw t.Ac t.Bc, hseg⟩
  by_cases hVal : On V a
  · have hBC : ¬ SegMeetsEdge B C (U, V) := by
      rintro ⟨Y, hbtw, hseg⟩
      exact no_cut_of_end_on hUal hVal ⟨Y, onMid_of_btw hbtw t.Ba t.Ca, hseg⟩
    have hCA : ¬ SegMeetsEdge C A (U, V) := by
      rintro ⟨Y, hbtw, hseg⟩
      exact bad_of_on_bad hVal hUal hUas (ElemPlane.btw_symm hseg)
        ((inTri_of_onSegment_ca t.nc (Or.inr (Or.inr hbtw))).2.1 a t.Ba t.Ca)
    simp only [ParityGoal]
    rw [ind_neg hAB, ind_neg hBC, ind_neg hCA, ind_neg hUn, ind_neg hVn]
  have hVas : SameSide a A V := (hVa a t.Ba t.Ca).resolve_left hVal
  obtain ⟨-, -, Ya, hYaa, hUYaV⟩ : Sep a U V := by
    rcases sameSide_or_sep hUal hVal with hs | hs
    · exact absurd (sameSide_trans hVas (sameSide_symm hs)) hUas
    · exact hs
  by_cases hUbl : On U b
  · have hCA : ¬ SegMeetsEdge C A (U, V) := by
      rintro ⟨Y, hbtw, hseg⟩
      exact no_cut_of_end_on hVbl hUbl
        ⟨Y, onMid_of_btw hbtw t.Cb t.Ab, ElemPlane.btw_symm hseg⟩
    have hBC : ¬ SegMeetsEdge B C (U, V) := by
      rintro ⟨Y, hbtw, hseg⟩
      exact bad_of_on_bad hUbl hVbl hVbs hseg
        ((inTri_of_onSegment_bc t.nc (Or.inr (Or.inr hbtw))).2.2 b t.Cb t.Ab)
    simp only [ParityGoal]
    rw [ind_neg hAB, ind_neg hBC, ind_neg hCA, ind_neg hUn, ind_neg hVn]
  have hUbs : SameSide b B U := (hUb b t.Cb t.Ab).resolve_left hUbl
  obtain ⟨-, -, Yb, hYbb, hUYbV⟩ : Sep b U V := by
    rcases sameSide_or_sep hUbl hVbl with hs | hs
    · exact absurd (sameSide_trans hUbs hs) hVbs
    · exact hs
  have hYaC : Ya ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
  have hYbC : Yb ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYbV)))
  have hYab : Ya ≠ Yb := fun h => hYaC (t.meet_ab hYaa (by rw [h]; exact hYbb))
  have hcgood : ∀ Y, Btw U Y V → SameSide c C Y := fun Y hY =>
    sameSide_of_weak (hUc c t.Ac t.Bc) (hVc c t.Ac t.Bc) hboth hY
  have hYaIn : InTri A B C Ya ↔ Btw U Ya Yb := by
    constructor
    · intro hin
      exact (sameSide_iff_btw_cut hUbl hUYbV hYbb hUYaV hYab).mp
        (sameSide_trans (sameSide_symm hUbs)
          ((hin.2.2 b t.Cb t.Ab).resolve_left (fun hb => hYaC (t.meet_ab hYaa hb))))
    · intro h
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (hcgood Ya hUYaV)),
        sideClause_of t.neBC t.Ba t.Ca (Or.inl hYaa),
        sideClause_of t.neCA t.Cb t.Ab (Or.inr (sameSide_trans hUbs
          ((sameSide_iff_btw_cut hUbl hUYbV hYbb hUYaV hYab).mpr h)))⟩
  have hYbIn : InTri A B C Yb ↔ Btw U Ya Yb := by
    constructor
    · intro hin
      refine (btw_from_V_iff hUYaV hUYbV).mp
        ((sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
          (ElemPlane.btw_symm hUYbV) (Ne.symm hYab)).mp ?_)
      exact sameSide_trans (sameSide_symm hVas)
        ((hin.2.1 a t.Ba t.Ca).resolve_left (fun ha => hYbC (t.meet_ab ha hYbb)))
    · intro h
      refine ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (hcgood Yb hUYbV)),
        sideClause_of t.neBC t.Ba t.Ca (Or.inr (sameSide_trans hVas ?_)),
        sideClause_of t.neCA t.Cb t.Ab (Or.inl hYbb)⟩
      exact (sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
        (ElemPlane.btw_symm hUYbV) (Ne.symm hYab)).mpr ((btw_from_V_iff hUYaV hUYbV).mpr h)
  have eBC : SegMeetsEdge B C (U, V) ↔ InTri A B C Ya :=
    segMeets_a_iff_inTri t cfg hUal hYaa hUYaV
  have eCA : SegMeetsEdge C A (U, V) ↔ InTri A B C Yb :=
    (segMeets_a_iff_inTri t.cyc cfg.cyc hUbl hYbb hUYbV).trans inTri_rot.symm
  by_cases horder : Btw U Ya Yb
  · simp only [ParityGoal]
    rw [ind_neg hAB, ind_pos (eBC.mpr (hYaIn.mpr horder)),
      ind_pos (eCA.mpr (hYbIn.mpr horder)), ind_neg hUn, ind_neg hVn]
  · simp only [ParityGoal]
    rw [ind_neg hAB, ind_neg (fun hx => horder (hYaIn.mp (eBC.mp hx))),
      ind_neg (fun hx => horder (hYbIn.mp (eCA.mp hx))), ind_neg hUn, ind_neg hVn]

/-- **Core 7.**  `U` fails exactly the clause of `BC`; `V` fails those of `CA` and `AB`. -/
theorem core_12 [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hUa : ¬ SideClause B C A U) (hUb : SideClause C A B U) (hUc : SideClause A B C U)
    (hVa : SideClause B C A V) (hVb : ¬ SideClause C A B V) (hVc : ¬ SideClause A B C V) :
    ParityGoal A B C U V := by
  classical
  obtain ⟨hUal, hUas⟩ := not_sideClause_iff t.neBC t.Ba t.Ca hUa
  obtain ⟨hVbl, hVbs⟩ := not_sideClause_iff t.neCA t.Cb t.Ab hVb
  obtain ⟨hVcl, hVcs⟩ := not_sideClause_iff t.neAB t.Ac t.Bc hVc
  have hUn : ¬ InTri A B C U := fun h => hUa h.2.1
  have hVn : ¬ InTri A B C V := fun h => hVb h.2.2
  by_cases hUbl : On U b
  · exact parityGoal_of_miss t.nc
      (fun X hX hin => bad_of_on_bad hUbl hVbl hVbs hX (hin.2.2 b t.Cb t.Ab)) hUn hVn
  by_cases hUcl : On U c
  · exact parityGoal_of_miss t.nc
      (fun X hX hin => bad_of_on_bad hUcl hVcl hVcs hX (hin.1 c t.Ac t.Bc)) hUn hVn
  by_cases hVal : On V a
  · exact parityGoal_of_miss t.nc
      (fun X hX hin =>
        bad_of_on_bad hVal hUal hUas (ElemPlane.btw_symm hX) (hin.2.1 a t.Ba t.Ca)) hUn hVn
  have hUbs : SameSide b B U := (hUb b t.Cb t.Ab).resolve_left hUbl
  have hUcs : SameSide c C U := (hUc c t.Ac t.Bc).resolve_left hUcl
  have hVas : SameSide a A V := (hVa a t.Ba t.Ca).resolve_left hVal
  obtain ⟨-, -, Ya, hYaa, hUYaV⟩ : Sep a U V := by
    rcases sameSide_or_sep hUal hVal with hs | hs
    · exact absurd (sameSide_trans hVas (sameSide_symm hs)) hUas
    · exact hs
  obtain ⟨-, -, Yb, hYbb, hUYbV⟩ : Sep b U V := by
    rcases sameSide_or_sep hUbl hVbl with hs | hs
    · exact absurd (sameSide_trans hUbs hs) hVbs
    · exact hs
  obtain ⟨-, -, Yc, hYcc, hUYcV⟩ : Sep c U V := by
    rcases sameSide_or_sep hUcl hVcl with hs | hs
    · exact absurd (sameSide_trans hUcs hs) hVcs
    · exact hs
  have hYaB : Ya ≠ B := fun h => cfg.sB (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
  have hYaC : Ya ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYaV)))
  have hYbC : Yb ≠ C := fun h => cfg.sC (Or.inr (Or.inr (by rw [← h]; exact hUYbV)))
  have hYbA : Yb ≠ A := fun h => cfg.sA (Or.inr (Or.inr (by rw [← h]; exact hUYbV)))
  have hYcA : Yc ≠ A := fun h => cfg.sA (Or.inr (Or.inr (by rw [← h]; exact hUYcV)))
  have hYcB : Yc ≠ B := fun h => cfg.sB (Or.inr (Or.inr (by rw [← h]; exact hUYcV)))
  have hYab : Ya ≠ Yb := fun h => hYaC (t.meet_ab hYaa (by rw [h]; exact hYbb))
  have hYbc : Yb ≠ Yc := fun h => hYbA (t.meet_bc hYbb (by rw [h]; exact hYcc))
  have hYac : Ya ≠ Yc := fun h => hYaB (t.meet_ca (by rw [h]; exact hYcc) hYaa)
  have hYaIn : InTri A B C Ya ↔ (Btw U Ya Yb ∧ Btw U Ya Yc) := by
    constructor
    · intro hin
      refine ⟨(sameSide_iff_btw_cut hUbl hUYbV hYbb hUYaV hYab).mp
          (sameSide_trans (sameSide_symm hUbs)
            ((hin.2.2 b t.Cb t.Ab).resolve_left (fun hb => hYaC (t.meet_ab hYaa hb)))),
        (sameSide_iff_btw_cut hUcl hUYcV hYcc hUYaV hYac).mp
          (sameSide_trans (sameSide_symm hUcs)
            ((hin.1 c t.Ac t.Bc).resolve_left (fun hc => hYaB (t.meet_ca hc hYaa))))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (sameSide_trans hUcs
          ((sameSide_iff_btw_cut hUcl hUYcV hYcc hUYaV hYac).mpr h2))),
        sideClause_of t.neBC t.Ba t.Ca (Or.inl hYaa),
        sideClause_of t.neCA t.Cb t.Ab (Or.inr (sameSide_trans hUbs
          ((sameSide_iff_btw_cut hUbl hUYbV hYbb hUYaV hYab).mpr h1)))⟩
  have hYbIn : InTri A B C Yb ↔ (Btw U Ya Yb ∧ Btw U Yb Yc) := by
    constructor
    · intro hin
      refine ⟨(btw_from_V_iff hUYaV hUYbV).mp
          ((sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
            (ElemPlane.btw_symm hUYbV) (Ne.symm hYab)).mp
            (sameSide_trans (sameSide_symm hVas)
              ((hin.2.1 a t.Ba t.Ca).resolve_left (fun ha => hYbC (t.meet_ab ha hYbb))))),
        (sameSide_iff_btw_cut hUcl hUYcV hYcc hUYbV hYbc).mp
          (sameSide_trans (sameSide_symm hUcs)
            ((hin.1 c t.Ac t.Bc).resolve_left (fun hc => hYbA (t.meet_bc hYbb hc))))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inr (sameSide_trans hUcs
          ((sameSide_iff_btw_cut hUcl hUYcV hYcc hUYbV hYbc).mpr h2))),
        sideClause_of t.neBC t.Ba t.Ca (Or.inr (sameSide_trans hVas
          ((sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
            (ElemPlane.btw_symm hUYbV) (Ne.symm hYab)).mpr
            ((btw_from_V_iff hUYaV hUYbV).mpr h1)))),
        sideClause_of t.neCA t.Cb t.Ab (Or.inl hYbb)⟩
  have hYcIn : InTri A B C Yc ↔ (Btw U Ya Yc ∧ Btw U Yc Yb) := by
    constructor
    · intro hin
      refine ⟨(btw_from_V_iff hUYaV hUYcV).mp
          ((sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
            (ElemPlane.btw_symm hUYcV) (Ne.symm hYac)).mp
            (sameSide_trans (sameSide_symm hVas)
              ((hin.2.1 a t.Ba t.Ca).resolve_left (fun ha => hYcB (t.meet_ca hYcc ha))))),
        (sameSide_iff_btw_cut hUbl hUYbV hYbb hUYcV (Ne.symm hYbc)).mp
          (sameSide_trans (sameSide_symm hUbs)
            ((hin.2.2 b t.Cb t.Ab).resolve_left (fun hb => hYcA (t.meet_bc hb hYcc))))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨sideClause_of t.neAB t.Ac t.Bc (Or.inl hYcc),
        sideClause_of t.neBC t.Ba t.Ca (Or.inr (sameSide_trans hVas
          ((sameSide_iff_btw_cut hVal (ElemPlane.btw_symm hUYaV) hYaa
            (ElemPlane.btw_symm hUYcV) (Ne.symm hYac)).mpr
            ((btw_from_V_iff hUYaV hUYcV).mpr h1)))),
        sideClause_of t.neCA t.Cb t.Ab (Or.inr (sameSide_trans hUbs
          ((sameSide_iff_btw_cut hUbl hUYbV hYbb hUYcV (Ne.symm hYbc)).mpr h2)))⟩
  have eBC : SegMeetsEdge B C (U, V) ↔ InTri A B C Ya :=
    segMeets_a_iff_inTri t cfg hUal hYaa hUYaV
  have eCA : SegMeetsEdge C A (U, V) ↔ InTri A B C Yb :=
    (segMeets_a_iff_inTri t.cyc cfg.cyc hUbl hYbb hUYbV).trans inTri_rot.symm
  have eAB : SegMeetsEdge A B (U, V) ↔ InTri A B C Yc :=
    (segMeets_a_iff_inTri t.cyc.cyc cfg.cyc.cyc hUcl hYcc hUYcV).trans
      (inTri_rot.trans inTri_rot).symm
  rcases btw_order hUYaV hUYbV hYab with hab | hba
  · rcases btw_order hUYaV hUYcV hYac with hac | hca
    · rcases btw_order hUYbV hUYcV hYbc with hbc | hcb
      · have h1 : SegMeetsEdge B C (U, V) := eBC.mpr (hYaIn.mpr ⟨hab, hac⟩)
        have h2 : SegMeetsEdge C A (U, V) := eCA.mpr (hYbIn.mpr ⟨hab, hbc⟩)
        have h3 : ¬ SegMeetsEdge A B (U, V) := fun hx =>
          not_btw_acb hbc ((hYcIn.mp (eAB.mp hx)).2)
        simp only [ParityGoal]
        rw [ind_neg h3, ind_pos h1, ind_pos h2, ind_neg hUn, ind_neg hVn]
      · have h1 : SegMeetsEdge B C (U, V) := eBC.mpr (hYaIn.mpr ⟨hab, hac⟩)
        have h2 : ¬ SegMeetsEdge C A (U, V) := fun hx =>
          not_btw_acb hcb ((hYbIn.mp (eCA.mp hx)).2)
        have h3 : SegMeetsEdge A B (U, V) := eAB.mpr (hYcIn.mpr ⟨hac, hcb⟩)
        simp only [ParityGoal]
        rw [ind_pos h3, ind_pos h1, ind_neg h2, ind_neg hUn, ind_neg hVn]
    · have hcb : Btw U Yc Yb := btw_outer hca hab
      have h1 : ¬ SegMeetsEdge B C (U, V) := fun hx =>
        not_btw_acb hca ((hYaIn.mp (eBC.mp hx)).2)
      have h2 : ¬ SegMeetsEdge C A (U, V) := fun hx =>
        not_btw_acb hcb ((hYbIn.mp (eCA.mp hx)).2)
      have h3 : ¬ SegMeetsEdge A B (U, V) := fun hx =>
        not_btw_acb hca ((hYcIn.mp (eAB.mp hx)).1)
      simp only [ParityGoal]
      rw [ind_neg h3, ind_neg h1, ind_neg h2, ind_neg hUn, ind_neg hVn]
  · rcases btw_order hUYaV hUYcV hYac with hac | hca
    · have hbc : Btw U Yb Yc := btw_outer hba hac
      have h1 : ¬ SegMeetsEdge B C (U, V) := fun hx =>
        not_btw_acb hba ((hYaIn.mp (eBC.mp hx)).1)
      have h2 : ¬ SegMeetsEdge C A (U, V) := fun hx =>
        not_btw_acb hba ((hYbIn.mp (eCA.mp hx)).1)
      have h3 : ¬ SegMeetsEdge A B (U, V) := fun hx =>
        not_btw_acb hbc ((hYcIn.mp (eAB.mp hx)).2)
      simp only [ParityGoal]
      rw [ind_neg h3, ind_neg h1, ind_neg h2, ind_neg hUn, ind_neg hVn]
    · have h1 : ¬ SegMeetsEdge B C (U, V) := fun hx =>
        not_btw_acb hba ((hYaIn.mp (eBC.mp hx)).1)
      have h2 : ¬ SegMeetsEdge C A (U, V) := fun hx =>
        not_btw_acb hba ((hYbIn.mp (eCA.mp hx)).1)
      have h3 : ¬ SegMeetsEdge A B (U, V) := fun hx =>
        not_btw_acb hca ((hYcIn.mp (eAB.mp hx)).1)
      simp only [ParityGoal]
      rw [ind_neg h3, ind_neg h1, ind_neg h2, ind_neg hUn, ind_neg hVn]

/-! ## 8.  Dispatch -/

/-- A point off the closed triangle fails exactly one or exactly two of the three clauses:
six possibilities, listed as `{c}`, `{a}`, `{b}`, `{c,a}`, `{c,b}`, `{a,b}`. -/
theorem classify_out [ElemDim P] (t : TriFrame A B C a b c) {Z : P} (h : ¬ InTri A B C Z) :
    (¬ SideClause A B C Z ∧ SideClause B C A Z ∧ SideClause C A B Z) ∨
    (SideClause A B C Z ∧ ¬ SideClause B C A Z ∧ SideClause C A B Z) ∨
    (SideClause A B C Z ∧ SideClause B C A Z ∧ ¬ SideClause C A B Z) ∨
    (¬ SideClause A B C Z ∧ ¬ SideClause B C A Z ∧ SideClause C A B Z) ∨
    (¬ SideClause A B C Z ∧ SideClause B C A Z ∧ ¬ SideClause C A B Z) ∨
    (SideClause A B C Z ∧ ¬ SideClause B C A Z ∧ ¬ SideClause C A B Z) := by
  classical
  by_cases h1 : SideClause A B C Z <;> by_cases h2 : SideClause B C A Z <;>
    by_cases h3 : SideClause C A B Z
  · exact absurd ⟨h1, h2, h3⟩ h
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
  · exact absurd (sideClause_some t) (fun hx => hx.elim h1 (fun hy => hy.elim h2 h3))

/-- One endpoint in the closed triangle, the other outside. -/
theorem core_in_out [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : InTri A B C U) (hV : ¬ InTri A B C V) : ParityGoal A B C U V := by
  rcases classify_out t hV with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ |
    ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
  · exact core_in_out_1 t cfg hU v1 v2 v3
  · exact parityGoal_cyc (core_in_out_1 t.cyc cfg.cyc (inTri_rot.mp hU) v2 v3 v1)
  · exact parityGoal_cyc (parityGoal_cyc (core_in_out_1 t.cyc.cyc cfg.cyc.cyc
      (inTri_rot.mp (inTri_rot.mp hU)) v3 v1 v2))
  · exact parityGoal_cyc (parityGoal_cyc (core_in_out_2 t.cyc.cyc cfg.cyc.cyc
      (inTri_rot.mp (inTri_rot.mp hU)) v1 v2 v3))
  · exact parityGoal_cyc (core_in_out_2 t.cyc cfg.cyc (inTri_rot.mp hU) v3 v1 v2)
  · exact core_in_out_2 t cfg hU v2 v3 v1

/-- Neither endpoint in the closed triangle. -/
theorem core_out_out [ElemDim P] (t : TriFrame A B C a b c) (cfg : Config A B C U V)
    (hU : ¬ InTri A B C U) (hV : ¬ InTri A B C V) : ParityGoal A B C U V := by
  rcases classify_out t hU with ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩ |
      ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩ <;>
    rcases classify_out t hV with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ |
      ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
  -- U in class {c}
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (parityGoal_cyc (core_11 t.cyc.cyc cfg.cyc.cyc u1 u2 u3 v1 v2 v3))
  · exact parityGoal_swap (parityGoal_cyc (core_11 t.cyc cfg.swap.cyc v3 v1 v2 u3 u1 u2))
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (parityGoal_cyc (core_12 t.cyc.cyc cfg.cyc.cyc u1 u2 u3 v1 v2 v3))
  -- U in class {a}
  · exact parityGoal_swap (parityGoal_cyc (parityGoal_cyc
      (core_11 t.cyc.cyc cfg.swap.cyc.cyc v1 v2 v3 u1 u2 u3)))
  · exact core_common_bad t u2 v2
  · exact core_11 t cfg u2 u3 u1 v2 v3 v1
  · exact core_common_bad t u2 v2
  · exact core_12 t cfg u2 u3 u1 v2 v3 v1
  · exact core_common_bad t u2 v2
  -- U in class {b}
  · exact parityGoal_cyc (core_11 t.cyc cfg.cyc u3 u1 u2 v3 v1 v2)
  · exact parityGoal_swap (core_11 t cfg.swap v2 v3 v1 u2 u3 u1)
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  · exact parityGoal_cyc (core_12 t.cyc cfg.cyc u3 u1 u2 v3 v1 v2)
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  -- U in class {c,a}
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact core_common_bad t u2 v2
  · exact parityGoal_swap (parityGoal_cyc (core_12 t.cyc cfg.swap.cyc v3 v1 v2 u3 u1 u2))
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact core_common_bad t u2 v2
  -- U in class {c,b}
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_swap (core_12 t cfg.swap v2 v3 v1 u2 u3 u1)
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (parityGoal_cyc (core_common_bad t.cyc.cyc u1 v1))
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  -- U in class {a,b}
  · exact parityGoal_swap (parityGoal_cyc (parityGoal_cyc
      (core_12 t.cyc.cyc cfg.swap.cyc.cyc v1 v2 v3 u1 u2 u3)))
  · exact core_common_bad t u2 v2
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  · exact core_common_bad t u2 v2
  · exact parityGoal_cyc (core_common_bad t.cyc u3 v3)
  · exact core_common_bad t u2 v2

end Core

/-! ## 9.  The theorem -/

/-- **The local triangle-parity lemma.** -/
theorem parityGoal_main [ElemDim P] {A B C U V : P} (cfg : Config A B C U V) :
    ParityGoal A B C U V := by
  classical
  obtain ⟨a, b, c, t⟩ := exists_triFrame cfg.nc
  by_cases hU : InTri A B C U
  · by_cases hV : InTri A B C V
    · exact core_both_in t cfg hU hV
    · exact core_in_out t cfg hU hV
  · by_cases hV : InTri A B C V
    · exact parityGoal_swap (core_in_out t cfg.swap hV hU)
    · exact core_out_out t cfg hU hV

/--
**`SegmentTriangleCrossingParity` — the single open obligation of the S8A layer, PROVED.**

For a nondegenerate triangle `ABC` and a segment `UV` in general position with it, the number
of triangle sides properly crossed by the open segment `UV` has the parity of the number of
endpoints of `UV` lying in the closed triangle.
-/
theorem segmentTriangleCrossingParity [ElemDim P] : SegmentTriangleCrossingParity P := by
  intro A B C U V hnc hU hV hA hB hC
  exact parityGoal_main ⟨hnc, hU, hV, hA, hB, hC⟩

/-- **P05 `TriangleBoundaryParityPrinciple`, discharged.** -/
theorem triangleBoundaryParityPrinciple [ElemDim P] : TriangleBoundaryParityPrinciple P :=
  triangleBoundaryParityPrinciple_of_local segmentTriangleCrossingParity

/-- **The S8A endpoint, discharged.**  Ray-parity coherence for every accepted simple
polygon — hence ray-independent `Inside`/`Outside` and their exclusivity. -/
theorem simplePolygonRayParityCoherence [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] :
    SimplePolygonRayParityCoherenceS8 P :=
  simplePolygonRayParityCoherence_of_local segmentTriangleCrossingParity

/-! ## Audit -/

/-- info: 'Elements.I45Research.segmentTriangleCrossingParity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segmentTriangleCrossingParity

/-- info: 'Elements.I45Research.simplePolygonRayParityCoherence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simplePolygonRayParityCoherence

end I45Research
end Elements
