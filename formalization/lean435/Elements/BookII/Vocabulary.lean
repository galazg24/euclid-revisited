module

public import Elements.BookI_46_48

@[expose] public section


/-!
# Book II — the vocabulary layer

Stage G2b.  This is the first Lean of the Book II development.  It carries the eighteen
vocabulary obligations **V1–V18** of `books/book-ii/VOCABULARY-RECONCILIATION.md` §5.1, which
is the union of two independent derivations — the firewalled census's eighteen items read from
`vendor/fitzpatrick/Book02/Book2.tex` with no Lean access, and the scope analysis's list read
from the tree.  Four items (V10, V12, V13, V14) were found by the census **only**.

Every rendering here obeys `books/book-ii/criteria/STATEMENT-IDIOM.md`, fixed before
proposition 1.  The one fact the whole file follows from:

> **Book II is fourteen equations between sums of rectangles and squares, and the frozen Book I
> layer has no `+` for figures and no term for a sum.**

The area vocabulary is exhausted by `FigEq` (a field of `ElemArea`, `Axioms.lean:1370`),
`Dissect` (`Axioms.lean:1276`), `Forall2` (`:1324`), `FigLt` (`:1453`) and `Double` (`:1458`).
Every definition below is a way of saying "sum" without one.

## Nothing here is an assumption

This file adds **no class and no field**.  Book II's one new assumption — `ElemCircleChord`,
decision D1 — is not declared here: it lands at G5, in its own file, in the same commit as its
instance at ℂ (`R2.5`, and `book.toml`'s `[[new_classes]]`).

`elements/Elements/Axioms.lean` is byte-identity-attested at every freeze and is not touched.
-/

namespace Elements

open ElemArea

variable {P : Type u} [ElemPlane P]

/-! ## V1 — Def. II.1, the rectangle -/

/--
**Def. II.1.**  `Rect A B C D` — the quadrilateral `A→B→C→D` is a **rectangular
parallelogram**: opposite sides equal, all four angles right.

> "Any rectangular parallelogram is said to be contained by the two straight-lines containing
> the right-angle." (`Book2.tex:43-44`)

**This must admit the equilateral case, and does.**  Def. I.22 reserves the English word
"rectangle" for a figure "right-angled but *not* equilateral" (`Book1.tex:163-165`), but
Def. II.1 says "**any** rectangular parallelogram", translating *orthogonion parallelogrammon*.
Book II relies on the wider reading throughout: at `Book2.tex:1152-1154` the same figure `BD`
is called "the right-angled parallelogram BD" and then, in the case `BE = ED`, "the square BD".
Importing Def. I.22's exclusion here is, in the census's words, *"the single most likely silent
narrowing in the whole book"* (`CENSUS_NOTES.md` §3(ii)) — so **no inequality clause appears
below**, and `Square A B C D → Rect A B C D` is proved immediately afterwards to keep it that
way.

Shape mirrors `Square` (`BookI_46_48.lean:115`), with the equilaterality chain
`AB ≅ BC ≅ CD ≅ DA` replaced by the two opposite-side equalities.
-/
def Rect (A B C D : P) : Prop :=
  SegCong A B D C ∧ SegCong B C A D ∧
    IsRight D A B ∧ IsRight A B C ∧ IsRight B C D ∧ IsRight C D A

/-- **V1, the non-narrowing guard.**  Every square is a rectangle in Def. II.1's sense.  If
this ever fails to typecheck, Def. I.22's exclusion has been imported and every Book II
theorem has been narrowed off Euclid's stated domain. -/
theorem rect_of_square {A B C D : P} (h : Square A B C D) : Rect A B C D := by
  obtain ⟨s₁, s₂, s₃, r₀, r₁, r₂, r₃⟩ := h
  -- `AB ≅ BC ≅ CD`, then flip to `DC`;  `BC ≅ CD ≅ DA`, then flip to `AD`.
  exact ⟨segCong_flip_right (segCong_trans' s₁ s₂),
         segCong_flip_right (segCong_trans' s₂ s₃), r₀, r₁, r₂, r₃⟩

/-! ## V3 — "the rectangle contained by XY and ZW" -/

/--
**V3.**  `RectOn R X Y Z W` — the figure `R` **is a rectangle contained by `XY` and `ZW`**.

Euclid's designation names the figure by two *given* straight-lines, which **need not be sides
of the diagram at all**: at `Book2.tex:89` the rectangle is "contained by `A` and `BC`", where
`A` is a wholly separate straight-line, and the identification with a figure of the diagram is
made because a side has been *made equal* to it (`:98`, "BH is the (rectangle contained) by A
and BC.  For it is contained by GB and BC, and BG (is) equal to A").  A rendering that can only
designate a rectangle by two of its own adjacent sides cannot state II.1 at all.

Per `STATEMENT-IDIOM.md` §1 this is a **predicate on a ∀-quantified figure**, never a term:
there is no rectangle-former, and there must not become one.  Well-definedness — that a
statement does not depend on *which* `R` the caller supplies — is `figEq_rect` below.
-/
def RectOn (R : Fig P) (X Y Z W : P) : Prop :=
  ∃ A B C D : P, R = [A, B, C, D] ∧ Rect A B C D ∧ SegCong A B X Y ∧ SegCong B C Z W

/-! ## V4 — "the square on a straight-line" -/

/--
**V4.**  `SqOn S X Y` — the figure `S` **is the square on the straight-line `XY`**.

`Square` (`BookI_46_48.lean:115`) is a predicate on a figure's own four vertices; Book II needs
"the square **on** `AB`" as a designated magnitude, exactly as V3 designates a rectangle.
`docs/PLAN-AREA.md` §7 reserved the name `IsSquareOn` and never built it.
-/
def SqOn (S : Fig P) (X Y : P) : Prop :=
  ∃ A B C D : P, S = [A, B, C, D] ∧ Square A B C D ∧ SegCong A B X Y

/-- **V4, coherence with V3.**  The square on `XY` is a rectangle contained by `XY` and `XY` —
Def. II.1's designation applies to it, which is the whole content of V1's non-narrowing. -/
theorem rectOn_of_sqOn {S : Fig P} {X Y : P} (h : SqOn S X Y) : RectOn S X Y X Y := by
  obtain ⟨A, B, C, D, rfl, hsq, hside⟩ := h
  refine ⟨A, B, C, D, rfl, rect_of_square hsq, hside, ?_⟩
  obtain ⟨s₁, -, -, -, -, -, -⟩ := hsq
  exact segCong_trans' (segCong_symm s₁) hside

/-! ## V7, V8, V9 — multiples -/

/--
**V7.**  `NTimes n F G` — "`F` is `n` times `G`": `F` divides into exactly `n` parts, each
equal to `G`.  No numeral occurs in the *figures*; the number lives in the length of the part
list, which is the same manoeuvre `Double` (`Axioms.lean:1458`) and `SumTwoRight`
(`BookI_13_15.lean:138`) already use.

**V8 — "`n` times a sum".**  Under decision D7 a sum is a ∀-carrier, so `NTimes n F G` with
`G` a carrier *is* "`F` is `n` times the sum".  II.9 and II.10 (`Book2.tex:665-668, 771-776`)
no longer *conclude* through it — Route β, § below; `sumOf_pair_iff_nTimes_two` meets V8.
-/
def NTimes (n : Nat) (F G : Fig P) [ElemArea P] : Prop :=
  ∃ ps : List (Fig P), Dissect F ps ∧ ps.length = n ∧ ∀ Q ∈ ps, FigEq Q G

/-- **V7.**  `Double` is `NTimes 2` — **proved, not redefined.**  `Double` is a frozen
definition (`Axioms.lean:1458`) and must not be shadowed. -/
theorem double_iff_nTimes_two [ElemArea P] {F G : Fig P} :
    Double F G ↔ NTimes 2 F G := by
  constructor
  · rintro ⟨G₁, G₂, hd, h₁, h₂⟩
    refine ⟨[G₁, G₂], hd, rfl, ?_⟩
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact h₁
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · exact h₂
      · exact absurd hQ (List.not_mem_nil)
  · rintro ⟨ps, hd, hlen, hall⟩
    match ps, hlen with
    | [G₁, G₂], _ =>
      exact ⟨G₁, G₂, hd, hall G₁ (by simp), hall G₂ (by simp)⟩

/-- **V9.**  "Four times" is `NTimes 4` — a factor of **exactly four**, not `Double ∘ Double`.
Euclid establishes quadruplicity *as such* at II.8 ("the four (taken together) are quadruple
(square) CK", `Book2.tex:588-606`), so the four parts must be exhibited together. -/
abbrev Quadruple [ElemArea P] (F G : Fig P) : Prop := NTimes 4 F G

/-! ## V16, V17, V18 — the parallelogram, its complements, and the gnomon -/

/--
**V16.**  `Parallelogram A B C D` — the quadrilateral `A→B→C→D` has both pairs of opposite
sides parallel.

The vertex list is a **boundary traversal**: with `A,B` on one parallel and `C,D` on the other,
the two vertices on the same parallel are *adjacent*, so the figure is `[A, B, D, C]` — verified
against `prop_I_35` (`BookI_35_38.lean:439-448`), `BookI_39_41.lean:93` and
`BookI_38_median.lean:363`, and recorded in `STATEMENT-IDIOM.md`.

Book I encodes this configuration at **every use site**, at 11–26 hypotheses per proposition
(`prop_I_43` carries 26).  Defining it once repays itself immediately in signature size, and
Def. II.2 cannot be *stated* without it.
-/
def Parallelogram (A B C D : P) : Prop :=
  ∃ g h k m : Line P,
    On A g ∧ On B g ∧ On D h ∧ On C h ∧ Parallel g h ∧
    On B k ∧ On D k ∧ On A m ∧ On C m ∧ Parallel k m

/--
**V17 — the diagram Def. II.2 presupposes (`B2-RR05`): a parallelogram, its diagonal, and the
two parallels through a point of the diagonal.**  The fields are **verbatim the antecedent of
`prop_I_43`** (`Elements/BookI_38_median.lean:353`): `A,B` on `g`, `D,C` on the parallel `h`,
`A,D` on `k`, `B,C` on the parallel `l` (boundary `A→B→C→D`); `K` on the diagonal `AC` (line
`i`); `p ∥ g,h` and `q ∥ k,l` through `K`, meeting the sides at `H ∈ AD`, `G ∈ BC`, `E ∈ AB`,
`F ∈ DC`.  That the four cells **dissect** the whole and that the complements are equal are
*theorems* (`Elements/BookII/DiagonalGrid.lean`), not fields.  No class, no field, no axiom. -/
structure DiagonalGrid (g h k l p q i : Line P) (A B C D E F G H K : P) : Prop where
  (parGH : Parallel g h) (parKL : Parallel k l)
  (onAg : On A g) (onBg : On B g) (onCh : On C h) (onDh : On D h)
  (onAk : On A k) (onDk : On D k) (onBl : On B l) (onCl : On C l)
  (onAi : On A i) (onCi : On C i) (btwAKC : Btw A K C)
  (parGP : Parallel g p) (parPH : Parallel p h) (parKQ : Parallel k q) (parQL : Parallel q l)
  (onHp : On H p) (onKp : On K p) (onGp : On G p)
  (onEq : On E q) (onKq : On K q) (onFq : On F q)
  (btwAEB : Btw A E B) (btwAHD : Btw A H D) (btwBGC : Btw B G C) (btwDFC : Btw D F C)

/--
**V17.**  `AboutDiagonal Pa C₁ C₂ W` — `Pa` is a parallelogram **about the diagonal** of the
parallelogrammic figure `W` and `C₁`, `C₂` are **its two complements** (I.43, "the so-called
complements", `Book1.tex:2996-3001`): a `DiagonalGrid` stands on `W`, `Pa` is one of its two
parallelograms about the diagonal (`[H,A,E,K]` or `[G,C,F,K]`) and `C₁`, `C₂` its complements.
**`B2-RR05` / `B2-REC-F022`.**  The earlier body `∃ Pa', Dissect W [Pa, C₁, C₂, Pa']` was an
*arbitrary* four-piece dissection — no diagonal, no parallels, no incidence.  It is now the
theorem `aboutDiagonal_dissect` (`DiagonalGrid.lean`): nothing provable before is lost, and
an unrelated four-piece sum no longer certifies a gnomon. -/
def AboutDiagonal (Pa C₁ C₂ W : Fig P) : Prop :=
  ∃ (g h k l p q i : Line P) (A B C D E F G H K : P),
    DiagonalGrid g h k l p q i A B C D E F G H K ∧ W = [A, B, C, D] ∧
    ((Pa = [H, A, E, K] ∧ C₁ = [K, F, D, H] ∧ C₂ = [K, E, B, G]) ∨
     (Pa = [G, C, F, K] ∧ C₁ = [K, E, B, G] ∧ C₂ = [K, F, D, H]))

/--
**V18 — Def. II.2, the gnomon.  Decision D2 = option A: a relation on three figures, no `Fig`.**
> "And in any parallelogrammic figure, let any one whatsoever of the parallelograms about its
> diagonal, (taken) with its two complements, be called a gnomon." (`Book2.tex:46-48`)
An L-shaped hexagon (a `SimpleRectilinearFig`, never a `ConvexFig`) can never be a *part* of a
`Dissect` (`Cut`, `Axioms.lean:1100`), so every "let `LG` be added to both" of II.5–II.8 is a
4-cell `Dissect` of the whole with the gnomon never a part.  "Two complements" is literal: three
figure arguments, not a list.  **DISCLOSED NARROWING**: Euclid treats the triple as one
magnitude, this rendering does not.  "gnomon" occurs in no enunciation (17 uses in `Book2.tex`,
all in Def. II.2 and proof bodies).  Full rationale: `Elements/BookII/DiagonalGrid.lean`. -/
def Gnomon (Pa C₁ C₂ W : Fig P) : Prop := AboutDiagonal Pa C₁ C₂ W

/-! ## V5 — the sum idiom (decision D7) -/

/--
**V5.**  `SumOf S ps` — the figure `S` **is a sum of** the figures `ps`: `S` is dissected into
parts respectively equal to them.

**Decision D7 / conflict X1, signed by the named human 2026-09-05: the ∀-carrier form.**  A
Book II statement never asserts that such an `S` exists; it quantifies over any `S` that
happens to be one.  This mirrors `cn2_fig`'s own shape (`Axioms.lean:1382`), which is already
*n*-ary, and it is what makes II.9, II.10, II.12 and II.13 statable at all — each asserts an
equality between sums of figures that are parts of no figure in the diagram, four squares
standing apart on the page.  Book I never hit this, because I.47's sum has a carrier: the
square on the hypotenuse.

**The ∃-carrier form is rejected**: it asserts the existence of a figure Euclid never
constructs, and its soundness over the base is `[UNVERIFIED]` — no theorem in the tree says two
arbitrary squares can be composed into one figure.

**The vacuity objection is discharged mechanically, not by strengthening the statement.**  A
∀-form is vacuously true when no carrier exists; criterion **C15-II** requires an exhibited
non-vacuity witness at ℂ for every definition here.  That is where the objection is answered.
-/
def SumOf [ElemArea P] (S : Fig P) (ps : List (Fig P)) : Prop :=
  ∃ qs : List (Fig P), Dissect S qs ∧ Forall2 FigEq qs ps

/-! ## V6 — the variadic cut of II.1 -/

/--
**V6.**  `CutInto A B cs` — the straight-line `AB` **is cut at the points `cs`**, in order,
exhaustively.

Decision D4 states II.1 *n*-arily, per Euclid's "cut into any number of pieces whatsoever"
(`Book2.tex:82-83`); his proof does only the 3-piece case, and that is the trap.  **The
representation must carry ordering and exhaustion**, not merely a set of points on the line: a
set of points fixes neither the order of the pieces nor that they exhaust the whole.  Both are
carried here by the recursion — each cut point is `Btw` its predecessor and the far end, and
the list terminates at `B`.
-/
def CutInto (A B : P) : List P → Prop
  | [] => A ≠ B
  | c :: cs => Btw A c B ∧ CutInto c B cs

/-- **V6.**  The pieces of a cut, in order: `AB` cut at `[C, D]` has pieces `AC`, `CD`, `DB`. -/
def cutPieces (A B : P) : List P → List (P × P)
  | [] => [(A, B)]
  | c :: cs => (A, c) :: cutPieces c B cs

/-! ## V12 — excess and defect -/

/--
**V12.**  `ExceedsBy Q Z F` — "`F` exceeds `Q` by `Z`", as **two separate conjuncts**, each a
comparison of magnitudes against *the figure composed of `Q` and `Z`*: every `W` that is a
sum of `Q` and `Z` is equal to `F`, **and** `Q` is less than every such `W`.

**Route β (decision S1 / D-6, `B2-RR03`): compose, never redissect.**  The earlier shape,
`SumOf F [Q, Z] ∧ FigLt Q F`, demanded *dissections of the compared figures*; where one is a
hypothesis carrier (II.13's `L`) both demands are false in the shipped ℂ model — see the §
"Route β" at the end of this file.  Here nothing is dissected but `W`, which the antecedent
supplies.  **Never one clause** (I.34's shape; Book I lost I.34's second statement through
three audits and a repair round — 20 days): the second conjunct is derivable
(`figLt_of_sumOf_pair`) and its *strictness* is C.N. 5's (`exceedsBy_strict`).  II.12 and
II.13 each carry both rows (`Book2.tex:997-999`, `:1080-1082`); found by the census **only**.
-/
def ExceedsBy [ElemArea P] (Q Z F : Fig P) : Prop :=
  (∀ W : Fig P, SumOf W [Q, Z] → FigEq F W) ∧ (∀ W : Fig P, SumOf W [Q, Z] → FigLt Q W)

/-- **V12, the mirror.**  "`F` falls short of `Q` by `Z`" — II.13's form; see § "Route β". -/
def FallsShortBy [ElemArea P] (Q Z F : Fig P) : Prop :=
  (∀ W : Fig P, SumOf W [F, Z] → FigEq Q W) ∧ (∀ W : Fig P, SumOf W [F, Z] → FigLt F W)

/-! ## V13, V14 — obtuse and acute -/

/-- **V13.**  `IsObtuse A B C` — the angle `∠ABC` is **greater than** a right angle.  Written
over `AngLt` and `IsRight` (`Axioms.lean:368`, `:435`) so that a clause-wise checker sees the
comparison, not a new primitive. -/
def IsObtuse (A B C : P) : Prop := ∃ D E F : P, IsRight D E F ∧ AngLt D E F A B C

/-- **V13.**  `IsAcute A B C` — the angle `∠ABC` is **less than** a right angle. -/
def IsAcute (A B C : P) : Prop := ∃ D E F : P, IsRight D E F ∧ AngLt A B C D E F

/--
**V14.**  `ObtuseTriangle A B C` — the triangle `ABC` is obtuse-angled **at `A`**.

Def. I.21's asymmetry is preserved and is the reason this is not symmetric in the vertices: a
triangle is obtuse-angled if it has *one* obtuse angle, but acute-angled only if **all three**
angles are acute.  II.12's setting-out names the obtuse vertex ("having the angle `BAC`
obtuse", `Book2.tex:979-983`), so the vertex is a parameter here, not existentially hidden.
-/
def ObtuseTriangle (A B C : P) : Prop := ¬ Collinear A B C ∧ IsObtuse B A C

/--
**V14.**  `AcuteTriangle A B C` — the triangle `ABC` is acute-angled: **all three** angles
acute (Def. I.21).  Dropping any one of the three conjuncts is the narrowing this row exists to
prevent.
-/
def AcuteTriangle (A B C : P) : Prop :=
  ¬ Collinear A B C ∧ IsAcute B A C ∧ IsAcute A B C ∧ IsAcute B C A

/-! ## V15 — the perpendicular, with its foot's position -/

/--
**V15.**  `PerpFootOutside A C D B` — `BD` is perpendicular to `CA` produced, meeting it at `D`
**outside** the triangle, beyond `A` (II.12, `Book2.tex:979-983`).

The foot's position is a **stated hypothesis**, not a consequence: it is outside at II.12 and
inside at II.13, and the two propositions differ in nothing else.  A rendering that leaves it
implicit states neither.
-/
def PerpFootOutside (A C D B : P) : Prop := Btw C A D ∧ IsRight B D C

/-- **V15.**  `PerpFootInside A B C D` — `AD` is perpendicular to `BC`, meeting it at `D`
**between** `B` and `C` (II.13, `Book2.tex:1070-1072`). -/
def PerpFootInside (A B C D : P) : Prop := Btw B D C ∧ IsRight A D B

/-! ## V10 — "as on one complete straight-line" -/

/--
**V10.**  `ComposedOf A C B` — the straight-line `AC` is `AB` and `BC` **laid straight-on**, so
that the two together are "one (complete) straight-line".

> "the square described on `AB` and `BD`, **as on one (complete) straight-line**"
> (`Book2.tex:409`; also `:567-568`, `:771-776`)

This item was found by the firewalled census **only** — the Lean-side analysis has no entry for
it at any level.  It is `Btw` and nothing more, but it must be *named*, because II.6, II.8 and
II.10 each describe a square on a segment that is not in the diagram until the composition is
performed, and a rendering that silently uses whichever segment is convenient has not said what
Euclid said.
-/
def ComposedOf (A C B : P) : Prop := Btw A B C

/-- **V10, uniqueness.**  The composite is determined by its parts: on a given ray from `A`,
the point `C` with `Btw A B C` and `BC` of a given length is unique.  This is Hilbert III.1's
uniqueness clause, which is a **theorem** on this base — `segment_transfer_unique`
(`Elements/Order.lean`, restated at `Elements/BookI.lean`) — so V10's uniqueness obligation is
discharged by citation rather than by a new lemma.  Recorded here so the obligation is visibly
closed and no consumer invents a competing one. -/
theorem composedOf_iff_btw {A C B : P} : ComposedOf A C B ↔ Btw A B C := Iff.rfl

/-! ## V11 — the bisection guard -/

/--
**V11 is a guard, not a definition: nothing new is built.**

"Half" in Book II's conclusions is always **one of the two equal pieces** of the figure or
straight-line, never an abstract halving of a magnitude.  The existing `Btw` + `SegCong` say
exactly that, and this abbreviation exists **only** so that no consumer invents a competing
notion.  It is what keeps `ElemAreaHalves.fig_halves` (`Axioms.lean:1442`) out of statements
that do not need it.
-/
def Bisects (C A B : P) : Prop := Btw A C B ∧ SegCong A C C B

/-! ## V2 — `figEq_rect`, the first lemma of the book -/

/--
**V2.  Rectangles on equal straight-lines are equal figures.**

**This is the first lemma Book II must prove.**  It is what discharges the well-definedness
presupposed by Euclid's definite article: he writes "**the** rectangle contained by `A` and
`BC`" (`Book2.tex:89`) and then adds it to others and compares it, treating the phrase as
naming one magnitude.  Without this lemma every Book II clause *that names a rectangle* could
only be rendered existentially, which is strictly weaker than the source and would let a
canonical pass while proving almost nothing.

**How far that reaches is measured, not assumed.**  This paragraph used to end "and every
statement in the book depends on it", and that was an overclaim (`B2-V2-PRIMARY-F011`).
Measured at `16b1faf` by `books/book-ii/repair-v3/f011_route_probe.sh` — VALUE edges only, so
an occurrence in a *type*, or the mere fact that this module is imported everywhere, does not
count as a use — `figEq_rect` is reached by the proof terms of **twelve of the fourteen**
canonicals, and by neither `prop_II_9` nor `prop_II_10`.  Those two name no rectangle: the only
figures their enunciations quantify over are squares and sums of squares (`SqOn`, `SumOf`,
`FigEq` — `PII_09.lean:140`, `PII_10.lean:151`), their carriers come from
`exists_double_carrier`, and
the representative-invariance they consume is `figEq_sqOn` → `figEq_square`
(`BookI_46_48.lean:205`) — the square-only twin of this lemma, and source-faithful for a
statement that is about squares only.  So the argument above is this lemma's **motivation**,
and it is sound for the rectangle vocabulary as such; the *dependency* it induces is on the
twelve.  The per-canonical table, with a shortest path for every reachable pair, is
`books/book-ii/repair-v3/evidence/F011_ROUTE_PROBE.tsv`; the claim that the twelve/two split is
what the tree does is re-checkable by rerunning that one script.

The route mirrors `figEq_square` (`BookI_46_48.lean:205`) exactly: the four sides are equal by
hypothesis, the two diagonals are equal by I.4 applied at the right angles they subtend (the
included angles being right and therefore equal, Post. 4), and the whole is C.N. 4 for figures
via `figEq_quad` (`BookI_46_48.lean:185`).  No area principle is consumed — only congruence; in
particular this does **not** use C.N. 5.
-/
theorem figEq_rect [ElemDim P] [ElemSAS P] [ElemAngles P] [ElemArea P]
    {A B C D A' B' C' D' : P}
    (h : Rect A B C D) (h' : Rect A' B' C' D')
    (hAB : SegCong A B A' B') (hBC : SegCong B C B' C') :
    FigEq ([A, B, C, D] : Fig P) [A', B', C', D'] := by
  obtain ⟨s₁, s₂, r₀, r₁, -, -⟩ := h
  obtain ⟨s₁', s₂', r₀', r₁', -, -⟩ := h'
  -- the remaining two sides, by C.N. 1 through each rectangle's opposite-side equalities
  have hAD : SegCong A D A' D' :=
    segCong_trans' (segCong_trans' (segCong_symm s₂) hBC) s₂'
  have hCD : SegCong C D C' D' :=
    segCong_flip_left (segCong_flip_right
      (segCong_trans' (segCong_trans' (segCong_symm s₁) hAB) s₁'))
  -- the two diagonals, by Prop. 1.4 at the vertices they subtend, the included angles
  -- being right and therefore equal [Post. 4]
  have hncBAC : ¬ Collinear B A C := fun ⟨l, hB, hA, hC⟩ => r₁.1 ⟨l, hA, hB, hC⟩
  have hncBAC' : ¬ Collinear B' A' C' := fun ⟨l, hB, hA, hC⟩ => r₁'.1 ⟨l, hA, hB, hC⟩
  have hncABD : ¬ Collinear A B D := fun ⟨l, hA, hB, hD⟩ => r₀.1 ⟨l, hD, hA, hB⟩
  have hncABD' : ¬ Collinear A' B' D' := fun ⟨l, hA, hB, hD⟩ => r₀'.1 ⟨l, hD, hA, hB⟩
  have hAC : SegCong A C A' C' :=
    (prop_I_4 hncBAC hncBAC' (segCong_flip_left (segCong_flip_right hAB)) hBC
      (ElemAngles.post_4 r₁ r₁')).1
  have hangD : AngCong B A D B' A' D' :=
    angCong_trans' (angCong_trans' (ElemPlane.angCong_rev B A D)
      (ElemAngles.post_4 r₀ r₀')) (ElemPlane.angCong_rev D' A' B')
  have hBD : SegCong B D B' D' := (prop_I_4 hncABD hncABD' hAB hAD hangD).1
  exact figEq_quad hAB hAC hAD hBC hBD hCD

/-! ## Route β — comparing a figure with a composed carrier  (`B2-RR03`, decision S1 / D-6)

**Ruled by the named human, 2026-09-11** (`books/book-ii/repair-v2/AUTHOR_DECISIONS.md`, "S1 /
D-6 / D-5"): *compose, do not redissect.*

**The defect (M2, `books/book-ii/repair-v2/COUNTERMODELS.md` §1).**  Under decision D7 a sum
is a ∀-quantified carrier: II.9's `hU : SumOf U [S₁, S₂]` admits *any* figure `U` that dissects
into parts equal to the two squares.  The earlier conclusion `NTimes 2 U V` then demanded a
*second* dissection of that same arbitrary `U`, into two parts each equal to `V`.  In the
shipped ℂ model the Q11 hexagon `[(0,0), (−1,1/3), (3,1/3), (2,0), (4,−1), (−2,−1)]` admits
exactly one two-part dissection, with areas `{1, 4}`, so with `V` of area `5/2` every
hypothesis held and the conclusion failed — II.9, II.10 and II.13 were **false in ℂ** while
Euclid's identity `1 + 4 = 2(9/4 + 1/4)` was true.  No class can repair this; only the
representation can.

**The repair.**  "`U` is the sum of `ps`" is rendered as a comparison of magnitudes with every
figure that *is* such a sum, and nothing is ever redissected:

    ∀ W : Fig P, SumOf W ps → FigEq U W

II.9 and II.10 conclude `∀ W, SumOf W [V, V] → FigEq U W`; II.13's `FallsShortBy L R₂ T`
unfolds to `(∀ W, SumOf W [T, R₂] → FigEq L W) ∧ (∀ W, SumOf W [T, R₂] → FigLt T W)`; II.12's
`ExceedsBy` is the same relation read from the other side.  The ∀-carrier discipline of D7 is
kept — `W` is quantified, never asserted to exist; non-vacuity is C15-II's business, exactly as
for `SumOf`.

**Why the comparison conjunct changed too.**  The ruling's formula names the equality
conjunct; its principle — "nothing is ever redissected; both sides are compared as magnitudes"
— reaches the comparison as well.  The old `FigLt T L` is itself a dissection of the carrier
`L`, and it is *also* false in ℂ: with `CB² = 1`, `BA² = 4`, `AC² = 5809/1201` and `L` the
L-shaped hexagon `[(0,0), (1,0), (3,−1), (3,2), (1,1), (0,1)]` (areas `1`, `4` across the
chord `(1,0)–(1,1)`), every convex part of every dissection of `L` has area `≤ 19/4 <
5809/1201` (`books/book-ii/repair-v2/rr03_witness_recheck.py`, "L-shape"; the audit's own
hexagon never exercised this conjunct, its `T` having area `97/25 < 4`).  So `FigLt` is taken
against `W`, the composed carrier, in both V12 predicates.

**What is excluded, and why.**  In any model the new conclusion depends on `U` only through
its `FigEq`-class (`eqSum_congr`), and the antecedent `SumOf U [S₁, S₂]` fixes that class in
every model where `FigEq` is additive over `Dissect` — in ℂ, it fixes the area.  So *no*
choice of carrier shape can refute it: the whole M2 mechanism is closed, not one hexagon.
This is `B2-RR03` outcome **(B)** — the carrier interpretation replaced, Euclid's point
configuration retained — for each of II.9, II.10, II.13
(`books/book-ii/repair-v2/RR03_WITNESS_OUTCOMES.tsv`).

**The proved interpretation.**  RR03 forbids asserting the correspondence in prose; the lemmas
below are it, and `books/book-ii/repair-v2/rr03_interpretation_check.sh` attests that each
closes over `book.toml`'s allowed axiom closure — no `sorryAx`.

* `sumOf_pair_iff_nTimes_two`, `sumOf_pair_iff_double` — "a sum of `V` and `V`" *is* "twice
  `V`" in V7's sense and in the frozen `Double`'s sense; so II.9's conclusion reads "`U` is
  equal to every figure that is double `V`".
* `figEq_of_sumOf_sumOf` — two sums of the same parts are equal (C.N. 2 through the parts);
  hence `eqSum_iff_of_sumOf`: given one realized sum `W₀`, the ∀-form is exactly `FigEq U W₀`.
* `eqSum_of_nTimes_two`, `exceedsBy_of_sumOf`, `fallsShortBy_of_sumOf` — the dissection
  reading implies the magnitude reading; nothing provable before is lost.
* `eqSum_congr` — the form is invariant under `FigEq` in the compared figure: it is a claim
  about a magnitude, which the redissection form was not.
* `figLt_of_sumOf_pair` — the comparison conjunct is derivable from its antecedent; it is
  kept as a stated clause (I.34's lesson), and its strictness is C.N. 5's:
* `exceedsBy_strict`, `fallsShortBy_strict` — at `[ElemAreaCN5 P]`, given one realized `W₀`,
  the compared figure is *not* equal to the smaller one.  Only irreflexivity
  (`figEq_not_figLt`) is used; the general asymmetry of `FigLt`, which `ElemAreaCN5` does not
  deliver, is **not** needed anywhere in this section.  That the class is *necessary* — under
  the collapse reading `FigEq := True` the V12 predicates hold of every triple, so no
  strictness is derivable at `[ElemArea P]` alone — is kernel-checked in
  `books/book-ii/repair-v2/RR03_InterpretationCheck.lean` (`strictness_at_elemArea_kills_sums`).

Nothing here is an assumption: no class, no field, no axiom.
-/

section RouteBeta

variable [ElemArea P]

/-- AUXILIARY.  Two lists entrywise equal to the same third list are entrywise equal. -/
theorem forall2_figEq_of_common {qs rs ps : List (Fig P)}
    (h₁ : Forall2 FigEq qs ps) (h₂ : Forall2 FigEq rs ps) : Forall2 FigEq qs rs := by
  induction qs generalizing rs ps with
  | nil =>
    cases ps with
    | nil =>
      cases rs with
      | nil => trivial
      | cons _ _ => exact False.elim h₂
    | cons _ _ => exact False.elim h₁
  | cons _ qs ih =>
    cases ps with
    | nil => exact False.elim h₁
    | cons _ ps =>
      cases rs with
      | nil => exact False.elim h₂
      | cons _ rs => exact ⟨figEq_trans h₁.1 (figEq_symm h₂.1), ih h₁.2 h₂.2⟩

/-- **C.N. 2 through the parts.**  Two figures that are each a sum of the same parts are
equal. -/
theorem figEq_of_sumOf_sumOf {U W : Fig P} {ps : List (Fig P)}
    (hU : SumOf U ps) (hW : SumOf W ps) : FigEq U W := by
  obtain ⟨qs, hdU, hqs⟩ := hU
  obtain ⟨rs, hdW, hrs⟩ := hW
  exact ElemArea.cn2_fig hdU hdW (forall2_figEq_of_common hqs hrs)

/-- **Route β means what it says.**  Once one sum `W₀` of the parts is realized, "`U` is equal
to every sum of the parts" is exactly "`U` is equal to `W₀`". -/
theorem eqSum_iff_of_sumOf {U W₀ : Fig P} {ps : List (Fig P)} (h₀ : SumOf W₀ ps) :
    (∀ W : Fig P, SumOf W ps → FigEq U W) ↔ FigEq U W₀ :=
  ⟨fun h => h W₀ h₀, fun h _ hW => figEq_trans h (figEq_of_sumOf_sumOf h₀ hW)⟩

/-- **Magnitude invariance.**  The Route β form is a property of `U`'s `FigEq`-class — the
property the redissection form lacked. -/
theorem eqSum_congr {U U' : Fig P} {ps : List (Fig P)} (h : FigEq U U')
    (hU : ∀ W : Fig P, SumOf W ps → FigEq U W) : ∀ W : Fig P, SumOf W ps → FigEq U' W :=
  fun W hW => figEq_trans (figEq_symm h) (hU W hW)

/-- **V5 ↔ V7.**  A sum of `V` and `V` is a figure twice `V`, and conversely. -/
theorem sumOf_pair_iff_nTimes_two {W V : Fig P} : SumOf W [V, V] ↔ NTimes 2 W V := by
  constructor
  · rintro ⟨qs, hd, hf⟩
    match qs, hf with
    | [q₁, q₂], ⟨h₁, h₂, _⟩ =>
      refine ⟨[q₁, q₂], hd, rfl, ?_⟩
      intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact h₁
      · rcases List.mem_cons.1 hQ with rfl | hQ
        · exact h₂
        · exact absurd hQ (List.not_mem_nil)
  · rintro ⟨ps, hd, hlen, hall⟩
    match ps, hlen with
    | [q₁, q₂], _ =>
      exact ⟨[q₁, q₂], hd, hall q₁ (by simp), hall q₂ (by simp), trivial⟩

/-- **V5 ↔ the frozen `Double`.**  A sum of `V` and `V` is a double of `V`. -/
theorem sumOf_pair_iff_double {W V : Fig P} : SumOf W [V, V] ↔ Double W V :=
  sumOf_pair_iff_nTimes_two.trans double_iff_nTimes_two.symm

/-- **The dissection reading implies the magnitude reading.**  If `U` itself divides into two
parts equal to `V` (the earlier `NTimes 2 U V`), it is equal to every sum of `V` and `V`. -/
theorem eqSum_of_nTimes_two {U V : Fig P} (h : NTimes 2 U V) :
    ∀ W : Fig P, SumOf W [V, V] → FigEq U W :=
  fun _ hW => figEq_of_sumOf_sumOf (sumOf_pair_iff_nTimes_two.2 h) hW

/-- **A part of a sum is less than it.**  The comparison conjunct of the V12 predicates is
derivable from its own antecedent; it is stated anyway (I.34's lesson). -/
theorem figLt_of_sumOf_pair {W F Z : Fig P} (h : SumOf W [F, Z]) : FigLt F W := by
  obtain ⟨qs, hd, hf⟩ := h
  match qs, hf with
  | [q₁, q₂], ⟨h₁, _, _⟩ =>
    exact ⟨[q₁, q₂], hd, Nat.le_refl 2, q₁, by simp, figEq_symm h₁⟩

/-- **V12, the mirror is definitional.**  "`F` falls short of `Q` by `Z`" and "`Q` exceeds `F`
by `Z`" are one relation, read from either side. -/
theorem fallsShortBy_iff_exceedsBy {Q Z F : Fig P} : FallsShortBy Q Z F ↔ ExceedsBy F Z Q :=
  Iff.rfl

/-- **The dissection reading implies the magnitude reading**, II.12's shape: if `F` itself
divides into parts equal to `Q` and `Z`, then `F` exceeds `Q` by `Z`. -/
theorem exceedsBy_of_sumOf {Q Z F : Fig P} (h : SumOf F [Q, Z]) : ExceedsBy Q Z F :=
  ⟨fun _ hW => figEq_of_sumOf_sumOf h hW, fun _ hW => figLt_of_sumOf_pair hW⟩

/-- The same, II.13's shape: if `Q` itself divides into parts equal to `F` and `Z`, then `F`
falls short of `Q` by `Z`. -/
theorem fallsShortBy_of_sumOf {Q Z F : Fig P} (h : SumOf Q [F, Z]) : FallsShortBy Q Z F :=
  exceedsBy_of_sumOf h

/-- **Strictness is C.N. 5's.**  If `F` exceeds `Q` by `Z` and one sum `W₀` of `Q` and `Z` is
realized, then `F` is not equal to `Q` — the whole is greater than the part.  Only
irreflexivity (`figEq_not_figLt`) is used, not asymmetry of `FigLt`. -/
theorem exceedsBy_strict [ElemAreaCN5 P] {Q Z F W₀ : Fig P} (h : ExceedsBy Q Z F)
    (h₀ : SumOf W₀ [Q, Z]) : ¬ FigEq F Q :=
  fun hFQ => figEq_not_figLt (h.2 W₀ h₀) (figEq_trans (figEq_symm hFQ) (h.1 W₀ h₀))

/-- The same for II.13's shape: `T` falls short of `L` by `R₂`, so `L` is not equal to `T`. -/
theorem fallsShortBy_strict [ElemAreaCN5 P] {Q Z F W₀ : Fig P} (h : FallsShortBy Q Z F)
    (h₀ : SumOf W₀ [F, Z]) : ¬ FigEq Q F :=
  exceedsBy_strict h h₀

end RouteBeta

end Elements
