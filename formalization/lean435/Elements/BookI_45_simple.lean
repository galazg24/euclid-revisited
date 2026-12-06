module

public import Elements.BookI_45_exists

@[expose] public section


/-!
# Simple rectilinear figures, and Proposition 1.45 for them

Work stream **WS-A4** of `docs/PLAN-V6.md`, second half: the **figure class**.
`Elements/BookI_45_exists.lean` builds the parallelogram for a figure already divided into
triangles; this file says which figures Prop. 1.45 speaks of, and divides them.

## The class

`SimpleRectilinearFig` (`Elements/Axioms.lean`) is Euclid's "rectilinear figure" of Def. 1.19
read as a *simple* closed boundary: at least three vertices, no vertex repeated, consecutive
edges never collinear, and nonadjacent edges with no point in common.  Convex and concave
simple polygons are both inside it; self-crossing boundaries and degenerate ones are outside.
It is **not** `ConvexFig`: `ConvexFig` is what the V5 development could dissect, and it is
strictly narrower — every convex figure is simple (`simpleRectilinearFig_of_convexFig`, the
bridge proved below), and a dart is simple and not convex.

## Why the base had to be widened, and how far

`Cut` (hence `Dissect`, hence every Common Notion for figures) demanded a **convex** figure
to be cut.  So before this stage `Dissect F ps` was uninhabited whenever `F` was concave, and
no equality of areas involving a concave figure could be *stated*, let alone proved — Prop.
1.45 for "a given rectilinear figure" was out of reach not for want of a proof but for want
of a statement.  `Elements/Axioms.lean` therefore widens `Cut` by one disjunct: the figure
being cut may be simple rather than convex, provided the two pieces lie strictly on opposite
sides of the chord (`ChordSides`).  That proviso is not decoration: without it the *outer*
diagonal of a dart — the one lying outside the figure — would satisfy every other clause, and
C.N. 2 would add two pieces that are not the figure.  The pieces themselves are still
required convex, so the parts of a dissection are convex exactly as before, and the model
(`elements-model`) re-proves additivity for the new case from the separation clause alone.

## What is here, and what is not

* the bridge `ConvexFig → SimpleRectilinearFig`;
* `dissect_chord_simple`, the producer for the widened `Cut`;
* `Triangulation`, and Prop. 1.45 for any figure carrying one — of any arity;
* the two mandated regressions, a convex pentagon and a concave simple pentagon.

**NOT here, and disclosed**: the theorem that *every* simple rectilinear figure has a
triangulation (Meisters' "two ears" theorem) and its convex special case, the arbitrary-length
chord producer that `PLAN-AREA` §6.1 item L1 asks for.  See "What is NOT here" at the end of
this file, which states exactly which hypotheses of the two regressions stand in for it.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The edges of a figure -/

omit [ElemPlane P] in
/-- AUXILIARY.  Every endpoint of an edge of `figEdgesAux first l` is a vertex of `l`, except
that an edge's second endpoint may be the closing vertex `first`. -/
theorem mem_figEdgesAux : ∀ {first : P} {l : List P} {e : P × P},
    e ∈ figEdgesAux first l → e.1 ∈ l ∧ (e.2 ∈ l ∨ e.2 = first)
  | _, [], _, he => by simp [figEdgesAux] at he
  | first, [a], e, he => by
      simp only [figEdgesAux, List.mem_singleton] at he
      subst he
      exact ⟨by simp, Or.inr rfl⟩
  | first, a :: b :: t, e, he => by
      simp only [figEdgesAux, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp, Or.inl (by simp)⟩
      · obtain ⟨h₁, h₂⟩ := mem_figEdgesAux he
        exact ⟨by simp [h₁], by
          rcases h₂ with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr h⟩

omit [ElemPlane P] in
/-- AUXILIARY.  Both endpoints of an edge are vertices of the figure. -/
theorem mem_figEdges {F : Fig P} {e : P × P} (he : e ∈ figEdges F) : e.1 ∈ F ∧ e.2 ∈ F := by
  cases F with
  | nil => simp [figEdges] at he
  | cons a t =>
      obtain ⟨h₁, h₂⟩ := mem_figEdgesAux he
      refine ⟨h₁, ?_⟩
      rcases h₂ with h | h
      · exact h
      · rw [h]; simp

omit [ElemPlane P] in
/-- AUXILIARY.  The two endpoints of an edge are distinct vertices — for a vertex list whose
entries are pairwise distinct, and whose closing vertex `first` is not among the rest. -/
theorem figEdgesAux_ne : ∀ {first : P} {l : List P}, (∀ x ∈ l, first ≠ x) → AllDistinct l →
    ∀ e ∈ figEdgesAux first l, e.1 ≠ e.2
  | _, [], _, _, _, he => by simp [figEdgesAux] at he
  | first, [a], hf, _, e, he => by
      simp only [figEdgesAux, List.mem_singleton] at he
      subst he
      exact fun h => hf a (by simp) h.symm
  | first, a :: b :: t, hf, hd, e, he => by
      simp only [figEdgesAux, List.mem_cons] at he
      rcases he with rfl | he
      · exact hd.1 b (by simp)
      · exact figEdgesAux_ne (fun x hx => hf x (by simp [hx])) hd.2 e he

omit [ElemPlane P] in
/-- AUXILIARY.  In a figure with pairwise distinct vertices, no edge is degenerate. -/
theorem figEdges_ne {F : Fig P} (hlen : 2 ≤ F.length) (hd : AllDistinct F) {e : P × P}
    (he : e ∈ figEdges F) : e.1 ≠ e.2 := by
  cases F with
  | nil => simp [figEdges] at he
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t' =>
          simp only [figEdges, figEdgesAux, List.mem_cons] at he
          rcases he with rfl | he
          · exact hd.1 b (by simp)
          · exact figEdgesAux_ne (fun x hx => hd.1 x (by simp [hx])) hd.2 e he

/-! ## §2  The bridge: every convex figure is simple -/

/--
**Every convex rectilinear figure is a simple one** — the bridge WS-A4 owes the V5
development, so that every figure the older theorems accept is a figure this one accepts.

Both new clauses come from the one clause `ConvexFig` has.  Consecutive edges are not
collinear because the far vertex of the second edge is one of the "remaining vertices" of the
first, and `SameSide` puts it strictly off that edge's line.  Nonadjacent edges are disjoint
because both endpoints of the second are strictly on one side of the first's line, so the
whole of the second edge misses that line, while every point of the first lies on it.

The clause `f.2 ≠ e.1` in the third conjunct of `SimpleRectilinearFig` is what makes the
first statement say what it means: for a boundary of three vertices or more the successor of
a successor is a third vertex, and the clause is the hypothesis under which "the two edges at
a vertex are not collinear" is about three points and not two.
-/
theorem simpleRectilinearFig_of_convexFig {F : Fig P} (h : ConvexFig F) :
    SimpleRectilinearFig F := by
  obtain ⟨hlen, hdist, hedge⟩ := h
  have hlen2 : 2 ≤ F.length := by omega
  refine ⟨hlen, hdist, ?_, ?_⟩
  · -- consecutive edges are not collinear
    rintro e he f hf hef hne ⟨n, h₁, h₂, h₃⟩
    obtain ⟨l, hl₁, hl₂, hside⟩ := hedge e he
    have hf₂ : f.2 ∈ F := (mem_figEdges hf).2
    have hne₂ : f.2 ≠ e.2 := hef ▸ (figEdges_ne hlen2 hdist hf).symm
    have hoff : ¬ On f.2 l := (hside f.2 hf₂ f.2 hf₂ hne hne₂ hne hne₂).1
    exact hoff (ElemPlane.line_unique (figEdges_ne hlen2 hdist he) h₁ h₂ hl₁ hl₂ ▸ h₃)
  · -- nonadjacent edges have no point in common
    rintro e he f hf hadj X hX hXf
    obtain ⟨l, hl₁, hl₂, hside⟩ := hedge e he
    have hf₁ : f.1 ∈ F := (mem_figEdges hf).1
    have hf₂ : f.2 ∈ F := (mem_figEdges hf).2
    have h₁₁ : f.1 ≠ e.1 := fun hx => hadj (Or.inl hx.symm)
    have h₁₂ : f.1 ≠ e.2 := fun hx => hadj (Or.inr (Or.inr (Or.inl hx.symm)))
    have h₂₁ : f.2 ≠ e.1 := fun hx => hadj (Or.inr (Or.inl hx.symm))
    have h₂₂ : f.2 ≠ e.2 := fun hx => hadj (Or.inr (Or.inr (Or.inr hx.symm)))
    have hss : SameSide l f.1 f.2 := hside f.1 hf₁ f.2 hf₂ h₁₁ h₁₂ h₂₁ h₂₂
    -- the common point is on the first edge's line
    have hXl : On X l := by
      rcases hX with rfl | rfl | hbtw
      · exact hl₁
      · exact hl₂
      · exact onMid_of_btw hbtw hl₁ hl₂
    rcases hXf with rfl | rfl | hbtw
    · exact hss.1 hXl
    · exact hss.2.1 hXl
    · exact hss.2.2 ⟨X, hXl, hbtw⟩

/-! ## §3  The chord of a simple figure -/

/--
**A chord of a simple rectilinear figure** — the producer for the widened `Cut`.

It is only the packaging of the definition, and it is stated so that the separation clause is
visible at every use: the two pieces must lie strictly on opposite sides of the chord.  That
is the clause which makes the widening *true of areas*, and every caller pays it.

Contrast `dissect_quad_diagonal` and `dissect_parallelogram_transversal`
(`Elements/BookI_43_45.lean`), which cut a **convex** figure and therefore need no such
clause: for a convex figure, every chord between boundary points lies inside it, and that is
exactly what convexity buys.
-/
theorem cut_chord_simple {F F₁ F₂ : Fig P} {X Y : P} {m : Line P} {α β : List P}
    (hF : SimpleRectilinearFig F) (h₁ : ConvexFig F₁) (h₂ : ConvexFig F₂) (hXY : X ≠ Y)
    (hXm : On X m) (hYm : On Y m)
    (hsides : ∀ V ∈ F₁, ∀ W ∈ F₂, V ≠ X → V ≠ Y → W ≠ X → W ≠ Y → Sep m V W)
    (hF₁ : F₁ = X :: α ++ [Y]) (hF₂ : F₂ = Y :: β ++ [X]) (hchain : CutChain F X α Y β) :
    Cut F X Y F₁ F₂ :=
  ⟨Or.inr ⟨hF, m, hXm, hYm, hsides⟩, h₁, h₂, hXY, α, β, hF₁, hF₂, hchain⟩

/-! ## §4  Half-planes are convex, and the chord of a convex pentagon -/

omit [ElemPlane P] in
/-- AUXILIARY.  The edges of a five-sided figure, computed. -/
theorem figEdges_five (A B C D E : P) :
    figEdges [A, B, C, D, E] = [(A, B), (B, C), (C, D), (D, E), (E, A)] := rfl

/--
AUXILIARY.  **A half-plane is convex**: a point between two points on one side of a line is
on that side too.

Euclid reads it off the diagram, everywhere.  The proof is plane separation and the order
axioms alone: were the crossing point `X` of `l` with `AV` real, the three collinear points
`A`, `X`, `C` would be ordered [Hilbert II.3], and each of the three orders is refused — the
first by the hypothesis, the other two by the uniqueness half of II.3 after one application
of `btw_inner`.
-/
theorem sameSide_of_btw_mid [ElemDim P] {l : Line P} {A V C : P}
    (hAVC : Btw A V C) (hss : SameSide l A C) : SameSide l A V := by
  have hVl : ¬ On V l := fun hV => hss.2.2 ⟨V, hV, hAVC⟩
  rcases sameSide_or_sep hss.1 hVl with hs | hsep
  · exact hs
  · exfalso
    obtain ⟨X, hXl, hAXV⟩ := hsep.2.2
    obtain ⟨n, hAn, hVn, hCn⟩ := ElemPlane.btw_collinear hAVC
    have hXn : On X n := onMid_of_btw hAXV hAn hVn
    have hAX : A ≠ X := (ElemPlane.btw_ne hAXV).1
    have hXC : X ≠ C := fun he => hss.2.1 (he ▸ hXl)
    have hAC : A ≠ C := (ElemPlane.btw_ne hAVC).2.2
    rcases ElemPlane.btw_total hAn hXn hCn hAX hXC hAC with hb | hb | hb
    · exact hss.2.2 ⟨X, hXl, hb⟩
    · -- `A` between `X` and `C`: then `A` is between `V` and `X`, against `Btw A X V`
      exact ElemPlane.btw_asymm hAXV
        (ElemPlane.btw_symm (btw_inner (ElemPlane.btw_symm hAVC) (ElemPlane.btw_symm hb)))
    · -- `C` between `A` and `X`: then `V` is between `X` and `A`, against `Btw A X V`
      exact ElemPlane.btw_asymm (btw_inner (btw_inner hb hAXV) (ElemPlane.btw_symm hAVC))
        (ElemPlane.btw_symm hAXV)

section Pentagon

variable [ElemDim P] [ElemAngles P]

/--
**The diagonal of a convex pentagon separates.**  In the convex figure `ABCDE`, the chord
`AC` has `B` strictly on one side of it and `D`, `E` strictly on the other.

This is the five-sided case of the chord producer `PLAN-AREA` §6.1 item L1 asks for, and its
proof is Euclid's own diagram-reading made explicit.  Neither `D` nor `E` is *on* `AC`: each
is joined by an edge to `A` or to `C`, and that edge's line already carries the third of the
three points strictly off it.  Neither is on `B`'s side: were it there, it would be interior
to the angle `∠ABC` — the two remaining edges at `B` put it inside both arms — so the
crossbar would send the ray `BD` (or `BE`) across the chord `AC`, and the vertex would fall
between `B` and that crossing; but the edge `DE` has `A`, `B`, `C` all strictly on one side
of it, so the crossing, lying between `A` and `C`, is on `B`'s side of `DE` too, and the
segment from `B` to it cannot pass through a point of `DE`'s line.
-/
theorem convexFig_pentagon_diag {A B C D E : P} (hF : ConvexFig ([A, B, C, D, E] : Fig P))
    {ac : Line P} (hAac : On A ac) (hCac : On C ac) :
    Sep ac B D ∧ Sep ac B E := by
  obtain ⟨-, hdist, hedge⟩ := hF
  -- the five vertices are pairwise distinct
  have hAB : A ≠ B := hdist.1 B (by simp)
  have hAC : A ≠ C := hdist.1 C (by simp)
  have hAD : A ≠ D := hdist.1 D (by simp)
  have hAE : A ≠ E := hdist.1 E (by simp)
  have hBC : B ≠ C := hdist.2.1 C (by simp)
  have hBD : B ≠ D := hdist.2.1 D (by simp)
  have hBE : B ≠ E := hdist.2.1 E (by simp)
  have hCD : C ≠ D := hdist.2.2.1 D (by simp)
  have hCE : C ≠ E := hdist.2.2.1 E (by simp)
  have hDE : D ≠ E := hdist.2.2.2.1 E (by simp)
  -- the five edge lines, with the remaining vertices strictly on one side of each
  obtain ⟨lab, hAlab, hBlab, hsAB⟩ := hedge (A, B) (by rw [figEdges_five]; simp)
  obtain ⟨lbc, hBlbc, hClbc, hsBC⟩ := hedge (B, C) (by rw [figEdges_five]; simp)
  obtain ⟨lcd, hClcd, hDlcd, hsCD⟩ := hedge (C, D) (by rw [figEdges_five]; simp)
  obtain ⟨lde, hDlde, hElde, hsDE⟩ := hedge (D, E) (by rw [figEdges_five]; simp)
  obtain ⟨lea, hElea, hAlea, hsEA⟩ := hedge (E, A) (by rw [figEdges_five]; simp)
  -- `B` is off the chord: `A`, `B`, `C` are not in a straight-line
  have hBac : ¬ On B ac := by
    intro hBac
    have hClab : ¬ On C lab :=
      (hsAB C (by simp) C (by simp) hAC.symm hBC.symm hAC.symm hBC.symm).1
    exact hClab (ElemPlane.line_unique hAB hAlab hBlab hAac hBac ▸ hCac)
  -- `D` and `E` are off the chord: each is joined by an edge to `A` or to `C`
  have hDac : ¬ On D ac := by
    intro hDac
    have hAlcd : ¬ On A lcd := (hsCD A (by simp) A (by simp) hAC hAD hAC hAD).1
    exact hAlcd (ElemPlane.line_unique hCD hCac hDac hClcd hDlcd ▸ hAac)
  have hEac : ¬ On E ac := by
    intro hEac
    have hClea : ¬ On C lea := (hsEA C (by simp) C (by simp) hCE hAC.symm hCE hAC.symm).1
    exact hClea (ElemPlane.line_unique hAE.symm hEac hAac hElea hAlea ▸ hCac)
  -- the edge `DE` has all three of `A`, `B`, `C` strictly on one side of it
  have hAlde : ¬ On A lde := (hsDE A (by simp) A (by simp) hAD hAE hAD hAE).1
  have hBlde : ¬ On B lde := (hsDE B (by simp) B (by simp) hBD hBE hBD hBE).1
  have hssAC : SameSide lde A C := hsDE A (by simp) C (by simp) hAD hAE hCD hCE
  have hssAB : SameSide lde A B := hsDE A (by simp) B (by simp) hAD hAE hBD hBE
  -- the uniform argument, for either of the two far vertices
  have main : ∀ Z : P, (Z = D ∨ Z = E) → ¬ On Z ac → On Z lde → Sep ac B Z := by
    intro Z hZ hZac hZlde
    have hZA : Z ≠ A := by
      rcases hZ with rfl | rfl
      · exact hAD.symm
      · exact hAE.symm
    have hZB : Z ≠ B := by
      rcases hZ with rfl | rfl
      · exact hBD.symm
      · exact hBE.symm
    have hZC : Z ≠ C := by
      rcases hZ with rfl | rfl
      · exact hCD.symm
      · exact hCE.symm
    have hZmem : Z ∈ ([A, B, C, D, E] : List P) := by rcases hZ with rfl | rfl <;> simp
    rcases sameSide_or_sep hBac hZac with hs | hsep
    · exfalso
      -- `Z` is interior to the angle at `B`
      have hint : InteriorAngle A B C Z := by
        constructor
        · intro m hBm hAm
          rw [ElemPlane.line_unique hAB hAm hBm hAlab hBlab]
          exact hsAB Z hZmem C (by simp) hZA hZB hAC.symm hBC.symm
        · intro m hBm hCm
          rw [ElemPlane.line_unique hBC hBm hCm hBlbc hClbc]
          exact hsBC Z hZmem A (by simp) hZB hZC hAB hAC
      obtain ⟨X, hAXC, hray⟩ := ElemAngles.crossbar hint
      have hXac : On X ac := onMid_of_btw hAXC hAac hCac
      -- the crossing of the ray with the chord is on `B`'s side of the edge `DE`
      have hssAX : SameSide lde A X := sameSide_of_btw_mid hAXC hssAC
      have hssBX : SameSide lde B X := sameSide_trans (sameSide_symm hssAB) hssAX
      -- and `Z`, a point of the straight-line `DE`, cannot lie between `B` and it
      rcases hray with he | he | hb | hb
      · exact hBac (he ▸ hXac)
      · exact hZac (he ▸ hXac)
      · exact hs.2.2 ⟨X, hXac, hb⟩
      · exact hssBX.2.2 ⟨Z, hZlde, hb⟩
    · exact hsep
  exact ⟨main D (Or.inl rfl) hDac hDlde, main E (Or.inr rfl) hEac hElde⟩

end Pentagon

/-! ## §4  Triangulations, and Proposition 1.45 -/

/--
**A triangulation of a figure**: the figure is a simple rectilinear one, and it is divided —
by chords, in the sense of `Dissect`, which is the only sense this development has — into a
nonempty list of genuine triangles.

Euclid says "*let the rectilinear figure be divided into the triangles*" and argues no
further; this is that sentence, and it is an input rather than a theorem for the reason set
out under "What is NOT here" below.
-/
def Triangulation (vs : Fig P) (ts : List (P × P × P)) : Prop :=
  SimpleRectilinearFig vs ∧ ts ≠ [] ∧ (∀ t ∈ ts, ¬ Collinear t.1 t.2.1 t.2.2) ∧
    Dissect vs (ts.map fun t => ([t.1, t.2.1, t.2.2] : Fig P))

section FortyFive

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**Proposition 1.45** — *the construction, for an arbitrary simple rectilinear figure.*

> To construct, in a given rectilinear angle, a parallelogram equal to a given rectilinear
> figure.

The figure is any `SimpleRectilinearFig` carrying a triangulation — of **any** number of
sides, convex or concave — and the given angle is any nondegenerate angle.  The conclusion
produces the parallelogram together with both pairs of parallels and all its incidences: no
part of Euclid's diagram is received, no `FigEq` premise stands in for Prop. 1.42 or
Prop. 1.44, and no order fact about the finished figure is assumed.

Contrast V5's `prop_I_45` (`Elements/BookI_43_45.lean`), which is the convex **quadrilateral**
case with the whole diagram, both figure equalities and the four side-by-side facts given.
-/
theorem prop_I_45_exists {vs : Fig P} {ts : List (P × P × P)} {d₁ d₂ d₃ : P}
    (htri : Triangulation vs ts) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A B C D : P),
      Parallel g h ∧ Parallel k l ∧
      On A g ∧ On B g ∧ On C h ∧ On D h ∧ On A k ∧ On C k ∧ On B l ∧ On D l ∧
      FigEq vs [A, B, D, C] ∧ AngCong B D C d₁ d₂ d₃ := by
  obtain ⟨-, hne, hnc, hdis⟩ := htri
  cases ts with
  | nil => exact absurd rfl hne
  | cons T ts =>
      exact prop_I_45_exists_of_triangles (by simpa using hdis) (hnc T (by simp))
        (fun t ht => hnc t (by simp [ht])) hd

end FortyFive

/-! ## §6  The two regressions -/

/--
**The convex pentagon divides into three triangles** — from `ConvexFig` alone.

The chord `AC` cuts off the triangle `ABC`, leaving the quadrilateral `CDEA`, which is again
convex because `D` and `E` are strictly on one side of the chord
[`convexFig_pentagon_diag`]; its own diagonal then divides it [`dissect_quad_diagonal`,
reused].  Five sides is the first arity Euclid's own proof does not treat, and the first at
which the missing general chord producer (`PLAN-AREA` §6.1 item L1) would be needed — it is
that producer, at this one arity, that `convexFig_pentagon_diag` supplies.
-/
theorem triangulation_convex_pentagon [ElemDim P] [ElemAngles P] {A B C D E : P}
    (hF : ConvexFig ([A, B, C, D, E] : Fig P)) :
    Triangulation ([A, B, C, D, E] : Fig P) [(A, B, C), (D, E, A), (A, C, D)] := by
  have hdist := hF.2.1
  have hedge := hF.2.2
  have hAB : A ≠ B := hdist.1 B (by simp)
  have hAC : A ≠ C := hdist.1 C (by simp)
  have hAD : A ≠ D := hdist.1 D (by simp)
  have hAE : A ≠ E := hdist.1 E (by simp)
  have hBC : B ≠ C := hdist.2.1 C (by simp)
  have hBD : B ≠ D := hdist.2.1 D (by simp)
  have hBE : B ≠ E := hdist.2.1 E (by simp)
  have hCD : C ≠ D := hdist.2.2.1 D (by simp)
  have hCE : C ≠ E := hdist.2.2.1 E (by simp)
  have hDE : D ≠ E := hdist.2.2.2.1 E (by simp)
  obtain ⟨lab, hAlab, hBlab, hsAB⟩ := hedge (A, B) (by rw [figEdges_five]; simp)
  obtain ⟨lbc, hBlbc, hClbc, hsBC⟩ := hedge (B, C) (by rw [figEdges_five]; simp)
  obtain ⟨lcd, hClcd, hDlcd, hsCD⟩ := hedge (C, D) (by rw [figEdges_five]; simp)
  obtain ⟨lde, hDlde, hElde, hsDE⟩ := hedge (D, E) (by rw [figEdges_five]; simp)
  obtain ⟨lea, hElea, hAlea, hsEA⟩ := hedge (E, A) (by rw [figEdges_five]; simp)
  -- the chord, and the separation it effects
  obtain ⟨ac, hAac, hCac⟩ := ElemPlane.post_1 hAC
  obtain ⟨hsepD, hsepE⟩ := convexFig_pentagon_diag hF hAac hCac
  have hssDE : SameSide ac D E := sameSide_of_sep_of_sep hsepD hsepE
  -- the two pieces
  have hncABC : ¬ Collinear A B C := by
    rintro ⟨n, hAn, hBn, hCn⟩
    exact (hsAB C (by simp) C (by simp) hAC.symm hBC.symm hAC.symm hBC.symm).1
      (ElemPlane.line_unique hAB hAn hBn hAlab hBlab ▸ hCn)
  have hpiece₁ : ConvexFig ([A, B, C] : Fig P) := convexFig_triangle hncABC
  have hpiece₂ : ConvexFig ([C, D, E, A] : Fig P) := by
    refine ⟨by simp, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hCD
        · exact hCE
        · exact hAC.symm
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hDE
        · exact hAD.symm
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        exact hAE.symm
      · exact ⟨by simp, trivial⟩
    · intro e he
      rw [figEdges_quad] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine ⟨lcd, hClcd, hDlcd, ?_⟩
        intro X hX Y hY h1 h2 h3 h4
        refine hsCD X ?_ Y ?_ h1 h2 h3 h4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl | rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl | rfl | rfl <;> simp
      · refine ⟨lde, hDlde, hElde, ?_⟩
        intro X hX Y hY h1 h2 h3 h4
        refine hsDE X ?_ Y ?_ h1 h2 h3 h4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl | rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl | rfl | rfl <;> simp
      · refine ⟨lea, hElea, hAlea, ?_⟩
        intro X hX Y hY h1 h2 h3 h4
        refine hsEA X ?_ Y ?_ h1 h2 h3 h4
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl | rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl | rfl | rfl <;> simp
      · -- the chord `AC`: the two remaining vertices are on one side of it
        refine ⟨ac, hAac, hCac, ?_⟩
        intro X hX Y hY h1 h2 h3 h4
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
        have hX' : X = D ∨ X = E := by
          rcases hX with rfl | rfl | rfl | rfl
          · exact absurd rfl h2
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl h1
        have hY' : Y = D ∨ Y = E := by
          rcases hY with rfl | rfl | rfl | rfl
          · exact absurd rfl h4
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl h3
        rcases hX' with rfl | rfl <;> rcases hY' with rfl | rfl
        · exact sameSide_refl hsepD.2.1
        · exact hssDE
        · exact sameSide_symm hssDE
        · exact sameSide_refl hsepE.2.1
  -- the chord, and then the diagonal of the piece it leaves
  have hcut : Cut ([A, B, C, D, E] : Fig P) A C [A, B, C] [C, D, E, A] :=
    ⟨Or.inl hF, hpiece₁, hpiece₂, hAC, [B], [D, E], rfl, rfl,
      Or.inl ⟨[], [A, B, C, D, E], rfl, rfl⟩⟩
  have hdis : Dissect ([A, B, C, D, E] : Fig P) [[A, B, C], [D, E, A], [A, C, D]] :=
    Dissect.glue hcut (Dissect.refl hpiece₁) (dissect_quad_diagonal hpiece₂)
  refine ⟨simpleRectilinearFig_of_convexFig hF, by simp, ?_, by simpa using hdis⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hncABC
  · rintro ⟨n, hDn, hEn, hAn⟩
    exact (hsDE A (by simp) A (by simp) hAD hAE hAD hAE).1
      (ElemPlane.line_unique hDE hDn hEn hDlde hElde ▸ hAn)
  · rintro ⟨n, hAn, hCn, hDn⟩
    exact (hsCD A (by simp) A (by simp) hAC hAD hAC hAD).1
      (ElemPlane.line_unique hCD hCn hDn hClcd hDlcd ▸ hAn)

section Regressions

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**REGRESSION (mandatory, `docs/PLAN-V6.md` WS-A4): a convex pentagon.**

Five sides, and nothing given but the figure and the angle: the triangulation is proved from
`ConvexFig` (through the bridge and `triangulation_convex_pentagon`), and the parallelogram
is constructed.  Neither the arity nor the shape is written into `prop_I_45_exists`; this is
one instance of it.
-/
theorem prop_I_45_convex_pentagon {A B C D E d₁ d₂ d₃ : P}
    (hF : ConvexFig ([A, B, C, D, E] : Fig P)) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ([A, B, C, D, E] : Fig P) [A', B', D', C'] ∧ AngCong B' D' C' d₁ d₂ d₃ :=
  prop_I_45_exists (triangulation_convex_pentagon hF) hd

/--
**REGRESSION (mandatory, `docs/PLAN-V6.md` WS-A4): a concave simple pentagon.**

`ABCDE` is simple and **not** assumed convex — `ConvexFig` of the whole figure does not occur
in the hypotheses, and cannot: the intended instance is the pentagon with a reflex angle at
`C`, whose chord `CE` cuts off the triangle `CDE` and leaves the convex quadrilateral `EABC`.
What the hypotheses say is exactly what the widened `Cut` asks of such a chord: the two
pieces lie strictly on opposite sides of it (`Sep m D A`, `Sep m D B`).  It is the same
`prop_I_45_exists` as the convex regression, at the same arity, on a figure the V5
development could not so much as state an area equality for.
-/
theorem prop_I_45_concave_pentagon {A B C D E d₁ d₂ d₃ : P} {m : Line P}
    (hfig : SimpleRectilinearFig ([A, B, C, D, E] : Fig P))
    (hCDE : ¬ Collinear C D E) (hquad : ConvexFig ([E, A, B, C] : Fig P))
    (hCE : C ≠ E) (hCm : On C m) (hEm : On E m)
    (hsepA : Sep m D A) (hsepB : Sep m D B)
    (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A' B' C' D' : P),
      Parallel g h ∧ Parallel k l ∧
      On A' g ∧ On B' g ∧ On C' h ∧ On D' h ∧ On A' k ∧ On C' k ∧ On B' l ∧ On D' l ∧
      FigEq ([A, B, C, D, E] : Fig P) [A', B', D', C'] ∧ AngCong B' D' C' d₁ d₂ d₃ := by
  obtain ⟨-, hqdist, hqedge⟩ := hquad
  have hEA : E ≠ A := hqdist.1 A (by simp)
  have hEB : E ≠ B := hqdist.1 B (by simp)
  have hAB : A ≠ B := hqdist.2.1 B (by simp)
  have hAC : A ≠ C := hqdist.2.1 C (by simp)
  have hBC : B ≠ C := hqdist.2.2.1 C (by simp)
  have hquad : ConvexFig ([E, A, B, C] : Fig P) := ⟨by simp, hqdist, hqedge⟩
  -- the chord of the simple figure, with its separation clause
  have hcut : Cut ([A, B, C, D, E] : Fig P) C E [C, D, E] [E, A, B, C] := by
    refine cut_chord_simple (m := m) (α := [D]) (β := [A, B]) hfig
      (convexFig_triangle hCDE) hquad hCE hCm hEm ?_ rfl rfl
      (Or.inl ⟨[A, B], [C, D, E], rfl, rfl⟩)
    intro V hV W hW h1 h2 h3 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV hW
    have hV' : V = D := by
      rcases hV with rfl | rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact absurd rfl h2
    have hW' : W = A ∨ W = B := by
      rcases hW with rfl | rfl | rfl | rfl
      · exact absurd rfl h4
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl h3
    subst hV'
    rcases hW' with rfl | rfl
    · exact hsepA
    · exact hsepB
  have hdis : Dissect ([A, B, C, D, E] : Fig P) [[C, D, E], [A, B, C], [C, E, A]] :=
    Dissect.glue hcut (Dissect.refl (convexFig_triangle hCDE)) (dissect_quad_diagonal hquad)
  refine prop_I_45_exists (ts := [(C, D, E), (A, B, C), (C, E, A)])
    ⟨hfig, by simp, ?_, by simpa using hdis⟩ hd
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hCDE
  · rintro ⟨n, hAn, hBn, hCn⟩
    obtain ⟨lab, hAlab, hBlab, hs⟩ := hqedge (A, B) (by rw [figEdges_quad]; simp)
    exact (hs C (by simp) C (by simp) hAC.symm hBC.symm hAC.symm hBC.symm).1
      (ElemPlane.line_unique hAB hAn hBn hAlab hBlab ▸ hCn)
  · rintro ⟨n, hCn, hEn, hAn⟩
    obtain ⟨lea, hElea, hAlea, hs⟩ := hqedge (E, A) (by rw [figEdges_quad]; simp)
    exact (hs C (by simp) C (by simp) hCE hAC.symm hCE hAC.symm).1
      (ElemPlane.line_unique hEA hEn hAn hElea hAlea ▸ hCn)

end Regressions

/-! ## What is NOT here

* **The ear theorem.**  That *every* simple rectilinear figure has a triangulation — the
  "two ears" theorem — is not proved, and `Triangulation` is therefore an input to
  `prop_I_45_exists` rather than a consequence of `SimpleRectilinearFig`.  What that costs is
  visible in exactly one place: the concave regression states the chord and its two
  separations as hypotheses.  Euclid himself asserts the division into triangles and argues
  no further ("*let the rectilinear figure be divided into the triangles*"), so this is the
  step he leaves open too — but it is left open here as an explicit premise, not hidden.
* **The chord producer for convex figures of arbitrary length** (`PLAN-AREA` §6.1 item L1).
  `convexFig_pentagon_diag` proves it at five sides — enough for the mandated convex
  regression, and enough to show the argument, which is crossbar plus the convexity of
  half-planes — and not beyond.  The general statement needs an induction over the vertex
  list with the same two ingredients; nothing in it is new mathematics, and none of it is
  here.
* **A concrete concave pentagon in the model.**  `elements-model` exhibits convex figures
  over ℂ and a convex `Cut`; it does not yet exhibit a concave `SimpleRectilinearFig` with
  its chord.  The widened `Cut` is *re-proved sound* there (additivity of the absolute
  shoelace area across the new disjunct), which is the load-bearing evidence; an inhabited
  concave instance would be additional evidence, and is not claimed.

## Audit -/

/-- info: 'Elements.simpleRectilinearFig_of_convexFig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms simpleRectilinearFig_of_convexFig

/-- info: 'Elements.cut_chord_simple' does not depend on any axioms -/
#guard_msgs in
#print axioms cut_chord_simple

/-- info: 'Elements.sameSide_of_btw_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameSide_of_btw_mid

/-- info: 'Elements.convexFig_pentagon_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms convexFig_pentagon_diag

/-- info: 'Elements.triangulation_convex_pentagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangulation_convex_pentagon

/-- info: 'Elements.prop_I_45_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_exists

/-- info: 'Elements.prop_I_45_convex_pentagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_convex_pentagon

/-- info: 'Elements.prop_I_45_concave_pentagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_concave_pentagon

/-! The elaborated types, pinned.  This is the dependency/type-level test WS-A4's acceptance
asks for: the premises of `prop_I_45_exists` are the figure with its triangulation and the
given angle, and nothing else — no `Parallel`, no `Btw`, no incidence and no `FigEq`; and the
premises of `applied_parallelogram_step`, which is where
`dissect_parallelogram_transversal` is applied, contain neither of that lemma's two `Btw`
premises nor its `Parallel m k`/`Parallel m l`, all four of which it *derives*. -/

/--
info: @prop_I_45_exists : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [inst_9 : ElemArea P] [ElemAreaHalves P]
  {vs : Fig P} {ts : List (P × P × P)} {d₁ d₂ d₃ : P},
  Triangulation vs ts →
    ¬Collinear d₁ d₂ d₃ →
      ∃ g h k l A B C D,
        Parallel g h ∧
          Parallel k l ∧
            On A g ∧
              On B g ∧
                On C h ∧ On D h ∧ On A k ∧ On C k ∧ On B l ∧ On D l ∧ FigEq vs [A, B, D, C] ∧ AngCong B D C d₁ d₂ d₃
-/
#guard_msgs in
#check @prop_I_45_exists

/--
info: @applied_parallelogram_step : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
  [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [inst_9 : ElemArea P] [ElemAreaHalves P]
  {g h k l : Line P} {A B C D X Y Z d₁ d₂ d₃ : P},
  Parallel g h →
    Parallel k l →
      On A g →
        On B g →
          On C h →
            On D h →
              On A k →
                On C k →
                  On B l →
                    On D l →
                      AngCong B D C d₁ d₂ d₃ →
                        ¬Collinear X Y Z →
                          ¬Collinear d₁ d₂ d₃ →
                            ∃ k' A' C',
                              Parallel k' l ∧
                                On A' g ∧
                                  On C' h ∧
                                    On A' k' ∧
                                      On C' k' ∧
                                        AngCong B D C' d₁ d₂ d₃ ∧
                                          Dissect [A', B, D, C'] [[A, B, D, C], [C, C', A', A]] ∧
                                            FigEq [X, Y, Z] [C, C', A', A]
-/
#guard_msgs in
#check @applied_parallelogram_step

end Elements
