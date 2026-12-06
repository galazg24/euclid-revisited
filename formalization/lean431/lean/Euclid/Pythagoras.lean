import Euclid.Angles
import Euclid.Area

/-!
# Thales, Pythagoras and the parallelogram theory — `latex/04-thales-pythagoras.tex`

Stage **L3**.  Every labelled item of the chapter that is formalized here carries its English
statement and its `\label` in its doc-comment; auxiliary declarations are marked
`AUXILIARY (no label)`.

**Scope — this file is four of DESIGN.md §6's planned modules.**  FIX-L23-F11: the work plan
put `Thales`, `Parallelograms`, `Squares` and `Pythagoras` in four separate files (§6, modules
14–17).  They are the four *sections* of this one file instead.  `Euclid/Thales.lean`,
`Euclid/Parallelograms.lean` and `Euclid/Squares.lean` do not exist and will not; DESIGN.md
§6.1 records the actual chain, and the pointers to `Parallelograms.lean`/`Squares.lean` in
`Euclid/Area.lean` should be read as pointing here.

**Citations into the LaTeX are by `\label`, never by line number** (FIX-L23-F7): line numbers
into `latex/04-thales-pythagoras.tex` were wrong when written, and the file's own `GAP-T4` and
`% ADDED-T4` marks are locatable by the labelled environment that contains them.

## THE TWO MISSING-AXIOM FINDINGS OF THIS STAGE — read before auditing

1. **`ax:area_addition` (A2) has no producer, and none is derivable.**
   `FigurePlane.Divides` is a primitive relation whose only governing field is the *consumer*
   `farea_divides`.  There is no introduction rule anywhere in the axiom base, so no instance
   of `Divides` can be proved — the interpretation `Divides := fun _ _ => False` satisfies
   every field of `FigurePlane`.  The chapter consumes five decomposition instances
   (REPORT-T4.md, A-14).  Following the hard rule *do not add axioms*, the producers are
   formalized below as named `Prop`s (`DiagonalDivides`, `FlankDivides`,
   `CornerSquareDivides`, `SquareTransversalDivides`) — exactly the pattern stage L2 used for
   `ParallelPostulate` — and every theorem that consumes one carries it as an **explicit,
   disclosed hypothesis**.  `lean/REPORT-L3.md` proposes them as BLOCK B axioms, with the
   sufficiency argument machine-checked by this file: with the four Props all of chapter 4's
   area reasoning closes.

2. **No axiom makes any area nonzero.**  The interpretation `triArea := 0`, `farea := 0`
   (with `Area := Len`) satisfies *every* field of `EuclidAreaPlane` and
   `FigurePlane`.  (FIX-FINAL-1: this used to also read `sqArea := 0`; the `sqArea` field has
   since been deleted from `EuclidAreaPlane` as dead — see `Axioms.lean` — so it is no longer
   part of the interpretation to check.)  Consequently the strict inequality of
   `lem:square_area_monotone` — and with
   it the converse direction of `thm:pythagoras`, which the book derives from it — is
   **unprovable** on the current base.  The missing assumption is isolated below as the `Prop`
   `NondegenerateAreas` (a genuine triangle has nonzero area), threaded as an explicit
   hypothesis, and proposed as an axiom in the report.  It is *not* added to the base.

   FIX-L23-F9: **the chapter says this itself, and the remark to read is
   `rem:pythagoras_area_inventory`** — the chapter's own enumeration (P1)–(P4) of exactly which
   area facts the Pythagoras proof consumes.  Its item (P4) singles out (M5′), *"a magnitude is
   greater than any part of it"*, as what `lem:square_area_monotone` uses and what the second
   half of `thm:pythagoras` therefore depends on.  That is precisely this gap: (M5′) is about
   *magnitudes*, and nothing in the base connects it to areas by making a genuine triangle's
   area a nonzero magnitude in the first place.  The inventory is the single most relevant
   remark in the chapter to this finding and is worth reading alongside it; (P1)–(P3) are
   discharged by `ax:area_addition` and cancellation and give no trouble here.

## Other deviations, disclosed here and at each declaration

* `def:square_area_notation`: the primitive `EuclidAreaPlane.sqArea` had **no defining
  axiom** — nothing connected it to any figure, so nothing could ever have been proved about
  it — and has since been **deleted** (FIX-FINAL-1: zero consumers anywhere in the project,
  verified independently of the audit; see `Axioms.lean`).  The notation `⟨AB⟩²` is instead
  *defined* (`sqAreaOf`, noncomputable, via `Classical.choose`) as the `farea` of a chosen
  square of the given side; `thm:square_construction` part 2 makes it well defined, which is
  exactly the book's own justification for the notation.
* `thm:thales`, second direction: proved by a lay-off-and-compare argument instead of the
  book's circle argument; see the doc-comment there for why the book's proof cannot be run on
  this base.
-/

namespace Euclid

universe u

/-! ############################################################################
    # `lem:doubling_cancellation`
    ############################################################################ -/

/--
**`lem:doubling_cancellation` (Halving; not in the original).**

> "Let `x` and `y` be magnitudes of the same kind.  If `2·x = 2·y`, then `x = y`."

`2·x` is (M6) repetition, `Magnitude.two x = x + x` — not scalar multiplication; there is no
scalar action on magnitudes anywhere in this development.  The content is `double_cancel`
(`Angles.lean`), which stage L2 already needed; this declaration is the labelled statement in
the chapter's own notation.
-/
theorem doubling_cancellation {M : Type u} [Magnitude M] {x y : M}
    (h : Magnitude.two x = Magnitude.two y) : x = y :=
  double_cancel h

/-! ############################################################################
    # AUXILIARY — magnitude arithmetic used by the area arguments
    ############################################################################ -/

section MagnitudeAux

variable {M : Type u} [Magnitude M]

/-- AUXILIARY (no label).  If `a + x = b + y` and `a < b`, then `y < x`.  (Removing a larger
part leaves a smaller remainder.)  Used to turn "the adjacent angle of an acute angle" into a
magnitude strictly above a right angle. -/
theorem lt_of_add_eq_add {a b x y : M} (h : a + x = b + y) (hab : a < b) : y < x := by
  rcases Magnitude.lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have h₁ : a + x < b + x := Magnitude.add_lt_add_right hab x
    have h₂ : b + x < b + y := by
      rw [Magnitude.add_comm b x, Magnitude.add_comm b y]
      exact Magnitude.add_lt_add_right hlt b
    rw [h] at h₁
    exact Magnitude.lt_irrefl _ (Magnitude.lt_trans h₁ h₂)
  · exfalso
    rw [heq] at h
    exact Magnitude.ne_of_lt hab (Magnitude.add_right_cancel h)
  · exact hgt

/-- AUXILIARY (no label).  Strict inequalities add. -/
theorem add_lt_add_of_lt_of_lt {a b c d : M} (h₁ : a < b) (h₂ : c < d) : a + c < b + d := by
  have s₁ : a + c < b + c := Magnitude.add_lt_add_right h₁ c
  have s₂ : b + c < b + d := by
    rw [Magnitude.add_comm b c, Magnitude.add_comm b d]
    exact Magnitude.add_lt_add_right h₂ b
  exact Magnitude.lt_trans s₁ s₂

/-- AUXILIARY (no label).  A sum with a nonzero first summand is nonzero.  (Used to see that
the area of a union of genuine triangles is nonzero.) -/
theorem add_ne_zero_left {x y : M} (hx : x ≠ 0) : x + y ≠ 0 := by
  by_cases hy : y = 0
  · rw [hy, Magnitude.add_zero]; exact hx
  · have h₁ : (0 : M) < x := Magnitude.zero_lt x hx
    have h₂ : x < x + y := Magnitude.lt_add_of_ne_zero x hy
    have h₃ : (0 : M) < x + y := Magnitude.lt_trans h₁ h₂
    intro h
    rw [h] at h₃
    exact Magnitude.lt_irrefl _ h₃

end MagnitudeAux

/-! ############################################################################
    # AUXILIARY — the order and separation toolkit
    #
    # Everything here is DERIVED from the existing base (no assumption is
    # consumed beyond the classes in the signatures).  These are the facts the
    # chapter's `GAP-T4` marks appeal to under the headings "betweenness /
    # order on a line" and "plane separation".
    ############################################################################ -/

section OrderToolkit

variable {P : Type u} [NeutralPlane P] [EuclidPlane P]

-- FIX-L23-F5: the lemma `btw_of_dist` ("metric criterion for betweenness": of three distinct
-- collinear points, the one nearer to both others lies between them) stood here and has been
-- DELETED.  It had no consumer anywhere in the project, and its doc-comment claimed it was
-- "how the four-point order arguments of `prop:parallelograms_same_base_equal_area` are settled
-- without any new order axiom" — which is false, and misdirecting about the derivation this
-- stage is proudest of.  Those arguments are settled by `flank_sameSide` / `flank_beyond` /
-- `flank_between` below, via Pasch and plane separation; the metric facts they use are
-- `dist_lt_of_btw` and `exists_btw_of_dist_lt`, both of which are live.  (`REPORT-L3.md`'s
-- toolkit enumeration still lists the deleted lemma; that report is a dated stage record.)

/-- AUXILIARY (no label).  A ray from a point `S` of a line `l` does not cross `l`: every
point of the ray other than `S` is on the same side of `l` as the point that names the ray. -/
theorem sameSide_of_onRay_vertex {l : Line P} {S A X : P}
    (hS : On S l) (hA : ¬ On A l) (h : OnRay S A X) (hXS : X ≠ S) : SameSide l A X := by
  rcases h with rfl | rfl | hb | hb
  · exact absurd rfl hXS
  · exact sameSide_refl hA
  · -- `Btw S X A`
    have hXl : ¬ On X l := by
      intro hXl
      obtain ⟨n, hSn, hXn, hAn⟩ := NeutralPlane.btw_collinear hb
      exact hA (on_of_on_line_of_ne (Ne.symm' hXS) hS hXl hSn hXn hAn)
    exact (sameSide_of_btw_vertex hS hXl hb).symm
  · exact sameSide_of_btw_vertex hS hA hb

/-- AUXILIARY (no label).  Two points on one and the same ray from `S` are never separated by
`S`: `S` does not lie between them.  This is the "two points on the same side of `S` along a
line" fact `rem:parallelogram_area_repair` records as open; it is derived, not assumed. -/
theorem not_btw_of_onRay_pair {S A X Y : P}
    (hX : OnRay S A X) (hY : OnRay S A Y) (hXS : X ≠ S) (hYS : Y ≠ S) : ¬ Btw X S Y := by
  intro hb
  have hAS : A ≠ S := by
    rintro rfl
    rcases hX with rfl | rfl | h | h
    · exact hXS rfl
    · exact hXS rfl
    · exact (NeutralPlane.btw_ne h).2.2 rfl
    · exact (NeutralPlane.btw_ne h).1 rfl
  obtain ⟨l₀, ⟨hSl₀, hAl₀⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hAS)
  obtain ⟨Q, hQ⟩ := exists_off_line l₀
  have hSQ : S ≠ Q := fun he => hQ (he ▸ hSl₀)
  obtain ⟨m, ⟨hSm, hQm⟩, -⟩ := EuclidPlane.line_through_two_points hSQ
  have hAm : ¬ On A m := not_on_of_other_line hSl₀ hSm hQm hQ hAl₀ hAS
  have h₁ : SameSide m A X := sameSide_of_onRay_vertex hSm hAm hX hXS
  have h₂ : SameSide m A Y := sameSide_of_onRay_vertex hSm hAm hY hYS
  have h₃ : SameSide m X Y := sameSide_trans' hSm hQm hSQ h₁.symm h₂
  exact h₃.2.2 (sep_of_btw hSm hb)

/-- AUXILIARY (no label).  **Two points of a line are on the same side of any parallel.**
This single fact discharges most of the chapter's unmarked plane-separation appeals (U-1, U-2
of REPORT-T4.md): the points of one of two parallels are never separated by the other. -/
theorem parallel_same_side {g h : Line P} (hpar : Parallel g h) {X Y : P}
    (hX : On X h) (hY : On Y h) : SameSide g X Y := by
  have hXg : ¬ On X g := fun hx => hpar.2 ⟨X, hx, hX⟩
  have hYg : ¬ On Y g := fun hy => hpar.2 ⟨Y, hy, hY⟩
  refine ⟨hXg, hYg, ?_⟩
  rintro ⟨Z, hZg, hb⟩
  obtain ⟨n, hXn, hZn, hYn⟩ := NeutralPlane.btw_collinear hb
  have hn : n = h := line_unique (NeutralPlane.btw_ne hb).2.2 hXn hYn hX hY
  exact hpar.2 ⟨Z, hZg, hn ▸ hZn⟩

/-- AUXILIARY (no label).  Separation composes with "same side": if `A` and `B` are on the
same side and `l` separates `A` from `C`, it separates `B` from `C`.  Stated, like
`sameSide_trans'`, with two named points of `l`, since the base does not prove a line carries
any point (REPORT-L2.md §9.2). -/
theorem sep_of_sameSide_sep {l : Line P} {Z₁ Z₂ A B C : P}
    (hZ₁ : On Z₁ l) (hZ₂ : On Z₂ l) (hZ : Z₁ ≠ Z₂)
    (hAB : SameSide l A B) (hAC : Sep l A C) (hC : ¬ On C l) : Sep l B C := by
  rcases sameSide_or_sep hAB.2.1 hC with hs | hs
  · exact absurd hAC (sameSide_trans' hZ₁ hZ₂ hZ hAB hs).2.2
  · exact hs

end OrderToolkit

/-! ############################################################################
    # AUXILIARY — right angles as magnitudes
    ############################################################################ -/

section RightAngles

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]

/-- AUXILIARY (no label).  An angle *equal in magnitude* to a right angle is a right angle.
`def:right_angle` asks for an adjacent angle of equal size; `prop:adjacent_angles_two_right`
supplies it.  This is the bridge the chapter uses silently whenever it concludes "… is
therefore itself a right angle" from an equation of magnitudes. -/
theorem isRight_of_angle_eq [ContinuityPlane P] [CongruencePlane P] {A B C : P} {ρ : Ang P}
    (hρ : RightValue ρ) (hncol : ¬ Collinear A B C) (h : angle A B C = ρ) : IsRight A B C := by
  obtain ⟨hAB, -, -⟩ := ne_of_not_collinear hncol
  obtain ⟨D, hD⟩ := NeutralPlane.btw_extend hAB
  have hadj : angle A B C + angle C B D = ρ + ρ := adjacent_angles_two_right hρ hD hncol
  rw [h] at hadj
  have hCBD : angle C B D = ρ := Magnitude.add_left_cancel hadj
  exact ⟨D, hD, by rw [h, NeutralPlane.angle_symm D B C, hCBD]⟩

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The magnitude of a right angle is `RightValue`. -/
theorem rightValue_angle {A B C : P} (h : IsRight A B C) : RightValue (angle A B C) :=
  ⟨A, B, C, h, rfl⟩

end RightAngles

/-! ############################################################################
    # `sec:parallelograms` — `def:parallelogram`, `thm:parallelogram_diagonal`
    ############################################################################ -/

section Parallelograms

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]

/--
**`def:parallelogram`.**

> "Four pairwise distinct points `ABCD` are called a *parallelogram* if the lines `AB` and
> `CD` are parallel and the lines `AD` and `BC` are parallel.  The segments `AB`, `BC`, `CD`,
> `DA` are called its *sides*, and the segments `AC` and `BD` its *diagonals*."

The two parallelism clauses quantify over *all* lines through the respective point pairs
rather than naming "the" line, exactly as `Euclid.InteriorAngle` does; with Axiom 1 the line
is unique, so the readings coincide, and the ∀-form keeps the definition usable before a
particular line has been chosen.
-/
def Parallelogram (A B C D : P) : Prop :=
  (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) ∧
  (∀ {l m : Line P}, On A l → On B l → On C m → On D m → Parallel l m) ∧
  (∀ {l m : Line P}, On A l → On D l → On B m → On C m → Parallel l m)

namespace Parallelogram

variable {A B C D : P}

-- FIX-L23-F11: these six were the only declarations in the file carrying no doc-comment,
-- against DESIGN.md §5.4.  Each is a named projection out of the non-degeneracy conjunct of
-- `def:parallelogram`; the index pair is the vertex pair, in the order `A B C D`.

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The vertices `A` and `B` of a parallelogram are distinct — the first
component of the non-degeneracy conjunct of `def:parallelogram`. -/
theorem ne₁₂ (h : Parallelogram A B C D) : A ≠ B := h.1.1
omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The opposite vertices `A` and `C` of a parallelogram are distinct
(the diagonal `AC` is a genuine segment). -/
theorem ne₁₃ (h : Parallelogram A B C D) : A ≠ C := h.1.2.1
omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The vertices `A` and `D` of a parallelogram are distinct. -/
theorem ne₁₄ (h : Parallelogram A B C D) : A ≠ D := h.1.2.2.1
omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The vertices `B` and `C` of a parallelogram are distinct. -/
theorem ne₂₃ (h : Parallelogram A B C D) : B ≠ C := h.1.2.2.2.1
omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The opposite vertices `B` and `D` of a parallelogram are distinct
(the diagonal `BD` is a genuine segment). -/
theorem ne₂₄ (h : Parallelogram A B C D) : B ≠ D := h.1.2.2.2.2.1
omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  The vertices `C` and `D` of a parallelogram are distinct. -/
theorem ne₃₄ (h : Parallelogram A B C D) : C ≠ D := h.1.2.2.2.2.2

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  Cyclic relabelling: `ABCD` a parallelogram iff `BCDA` is. -/
theorem cycle (h : Parallelogram A B C D) : Parallelogram B C D A := by
  obtain ⟨⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩, hp₁, hp₂⟩ := h
  refine ⟨⟨h₂₃, h₂₄, Ne.symm' h₁₂, h₃₄, Ne.symm' h₁₃, Ne.symm' h₁₄⟩, ?_, ?_⟩
  · intro l m hBl hCl hDm hAm
    exact (hp₂ hAm hDm hBl hCl).symm
  · intro l m hBl hAl hCm hDm
    exact hp₁ hAl hBl hCm hDm

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  Reversal: `ABCD` a parallelogram iff `DCBA` is. -/
theorem rev (h : Parallelogram A B C D) : Parallelogram D C B A := by
  obtain ⟨⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩, hp₁, hp₂⟩ := h
  refine ⟨⟨Ne.symm' h₃₄, Ne.symm' h₂₄, Ne.symm' h₁₄, Ne.symm' h₂₃, Ne.symm' h₁₃,
    Ne.symm' h₁₂⟩, ?_, ?_⟩
  · intro l m hDl hCl hBm hAm
    exact (hp₁ hAm hBm hCl hDl).symm
  · intro l m hDl hAl hCm hBm
    exact hp₂ hAl hDl hBm hCm

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  Diagonal swap: `ABCD` a parallelogram iff `ADCB` is.  (Reading the
same four points around the other way starting from `A`.) -/
theorem swap (h : Parallelogram A B C D) : Parallelogram A D C B := by
  obtain ⟨⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩, hp₁, hp₂⟩ := h
  refine ⟨⟨h₁₄, h₁₃, h₁₂, Ne.symm' h₃₄, Ne.symm' h₂₄, Ne.symm' h₂₃⟩, ?_, ?_⟩
  · intro l m hAl hDl hCm hBm
    exact hp₂ hAl hDl hBm hCm
  · intro l m hAl hBl hDm hCm
    exact hp₁ hAl hBl hCm hDm

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  The opposite side misses a side line: `C` and `D` are off every
line through `A` and `B`. -/
theorem off_side (h : Parallelogram A B C D) {l : Line P}
    (hA : On A l) (hB : On B l) : ¬ On C l ∧ ¬ On D l := by
  obtain ⟨m, ⟨hCm, hDm⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₃₄
  have hp := h.2.1 hA hB hCm hDm
  exact ⟨fun hx => hp.2 ⟨C, hx, hCm⟩, fun hx => hp.2 ⟨D, hx, hDm⟩⟩

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  The two remaining vertices are off a diagonal line: `A` and `C`
are off every line through `B` and `D`. -/
theorem off_diag (h : Parallelogram A B C D) {l : Line P}
    (hB : On B l) (hD : On D l) : ¬ On A l ∧ ¬ On C l := by
  obtain ⟨m, ⟨hCm, hDm⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₃₄
  obtain ⟨n, ⟨hAn, hBn⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₂
  constructor
  · intro hAl
    exact (h.2.1 hAl hB hCm hDm).2 ⟨D, hD, hDm⟩
  · intro hCl
    exact (h.2.1 hAn hBn hCl hD).2 ⟨B, hBn, hB⟩

end Parallelogram

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  Introduction rule for `def:parallelogram` from one witness pair of
lines per clause; with Axiom 1 the ∀-form follows. -/
theorem parallelogram_intro {A B C D : P} {lab lcd lad lbc : Line P}
    (h₁₂ : A ≠ B) (h₁₃ : A ≠ C) (h₁₄ : A ≠ D) (h₂₃ : B ≠ C) (h₂₄ : B ≠ D) (h₃₄ : C ≠ D)
    (hAab : On A lab) (hBab : On B lab) (hCcd : On C lcd) (hDcd : On D lcd)
    (hAad : On A lad) (hDad : On D lad) (hBbc : On B lbc) (hCbc : On C lbc)
    (hp₁ : Parallel lab lcd) (hp₂ : Parallel lad lbc) : Parallelogram A B C D := by
  refine ⟨⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩, ?_, ?_⟩
  · intro l m hAl hBl hCm hDm
    rw [line_unique h₁₂ hAl hBl hAab hBab, line_unique h₃₄ hCm hDm hCcd hDcd]
    exact hp₁
  · intro l m hAl hDl hBm hCm
    rw [line_unique h₁₄ hAl hDl hAad hDad, line_unique h₂₃ hBm hCm hBbc hCbc]
    exact hp₂

/-- AUXILIARY (no label).  **The diagonal separates the other two vertices** — `B` and `D` on
a line means `A` and `C` on opposite sides of it.  This is unmarked appeal **U-1** of
REPORT-T4.md ("calling `∠ABD` and `∠CDB` *alternate* angles at `BD` presupposes that `A` and
`C` lie on opposite sides of line `BD`"), **derived** here from `ray_trichotomy`, crossbar and
plane separation — no assumption was added for it. -/
theorem parallelogram_sep_diag {A B C D : P} (h : Parallelogram A B C D) {lbd : Line P}
    (hB : On B lbd) (hD : On D lbd) : Sep lbd A C := by
  obtain ⟨hAoff, hCoff⟩ := h.off_diag hB hD
  rcases sameSide_or_sep hAoff hCoff with hside | hsep
  · exfalso
    obtain ⟨E₀, hE₀⟩ := NeutralPlane.btw_extend (Ne.symm' h.ne₂₄)
    obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₂
    obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₃₄
    obtain ⟨lad, ⟨hAlad, hDlad⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₄
    obtain ⟨lbc, ⟨hBlbc, hClbc⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₂₃
    rcases ray_trichotomy hD hB hE₀ hAoff hCoff hside.symm with hray | hint | hint
    · -- `C` on the ray `BA` puts `C` on the line `AB`
      exact (h.off_side hAlab hBlab).1 (on_line_of_onRay hBlab hAlab hray)
    · -- `C` interior to `∠DBA`: crossbar makes `BC` meet the side `DA`
      obtain ⟨X, hbX, hrayX⟩ := OrderedPlane.crossbar hint
      have hXlad : On X lad := by
        obtain ⟨n, hDn, hXn, hAn⟩ := NeutralPlane.btw_collinear hbX
        exact on_of_on_line_of_ne (Ne.symm' h.ne₁₄) hDlad hAlad hDn hAn hXn
      exact (h.2.2 hAlad hDlad hBlbc hClbc).2
        ⟨X, hXlad, on_line_of_onRay hBlbc hClbc hrayX⟩
    · -- `C` interior to `∠ABE₀`: but `C` and `E₀` are on opposite sides of `AB`
      have hSS : SameSide lab C E₀ := hint.1 lab hBlab hAlab
      have hE₀lbd : On E₀ lbd := on₃_of_btw hE₀ hD hB
      have hE₀off : ¬ On E₀ lab := by
        intro hx
        exact hAoff (on_of_on_line_of_ne (ne₂₃_of_btw hE₀) hB hE₀lbd hBlab hx hAlab)
      have hCD : SameSide lab C D :=
        parallel_same_side (h.2.1 hAlab hBlab hClcd hDlcd) hClcd hDlcd
      have hsepCE : Sep lab C E₀ :=
        sep_of_sameSide_sep hAlab hBlab h.ne₁₂ hCD.symm (sep_of_btw hBlab hE₀) hE₀off
      exact hSS.2.2 hsepCE
  · exact hsep

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  **The diagonal `BD` runs inside the angle at `B`** (and, by
relabelling, inside each vertex angle).  This is the chapter's `GAP-T4` marks in the proof of `thm:parallelogram_diagonal`
("nothing in `01-axioms.tex` provides this"), **derived** from `parallel_same_side` alone. -/
theorem parallelogram_interiorAngle_diag {A B C D : P} (h : Parallelogram A B C D) :
    InteriorAngle A B C D := by
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₃₄
  obtain ⟨lad, ⟨hAlad, hDlad⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₄
  constructor
  · intro l hBl hAl
    exact (parallel_same_side (h.2.1 hAl hBl hClcd hDlcd) hClcd hDlcd).symm
  · intro m hBm hCm
    exact parallel_same_side (Parallel.symm (h.2.2 hAlad hDlad hBm hCm)) hDlad hAlad

omit [OrderedPlane P] [EuclidPlane P] in
/-- AUXILIARY (no label).  Cyclic relabelling of `def:congruent_triangles`. -/
theorem CongruentTriangles.rotate {A B C D E F : P} (h : CongruentTriangles A B C D E F) :
    CongruentTriangles C A B F D E := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨?_, h₁, ?_, ?_, ?_, h₅⟩
  · rw [NeutralPlane.dist_comm C A, NeutralPlane.dist_comm F D]; exact h₃
  · rw [NeutralPlane.dist_comm C B, NeutralPlane.dist_comm F E]; exact h₂
  · rw [NeutralPlane.angle_symm A C B, NeutralPlane.angle_symm D F E]; exact h₆
  · rw [NeutralPlane.angle_symm C A B, NeutralPlane.angle_symm F D E]; exact h₄

variable [ContinuityPlane P] [CongruencePlane P]

/-- AUXILIARY (no label).  One half of `thm:parallelogram_diagonal`: the diagonal `BD` yields
the congruent triangles `ABD`, `CDB`, and the vertex angles at `B` and at `D` are equal.  The
labelled theorem below applies this twice (once to `ABCD`, once to `BCDA`). -/
theorem parallelogram_diagonal_half (hPP : ParallelPostulate P) {A B C D : P}
    (h : Parallelogram A B C D) :
    CongruentTriangles A B D C D B ∧ angle A B C = angle A D C := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₂
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₃₄
  obtain ⟨lad, ⟨hAlad, hDlad⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₁₄
  obtain ⟨lbc, ⟨hBlbc, hClbc⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₂₃
  obtain ⟨lbd, ⟨hBlbd, hDlbd⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₂₄
  obtain ⟨hAoff, hCoff⟩ := h.off_diag hBlbd hDlbd
  have hsep : Sep lbd A C := parallelogram_sep_diag h hBlbd hDlbd
  -- the alternate-angle pair at the transversal `BD` w.r.t. the parallels `AB`, `CD`
  obtain ⟨b₀, hb₀⟩ := NeutralPlane.btw_extend h.ne₃₄
  have hb₀lcd : On b₀ lcd := on₃_of_btw hb₀ hClcd hDlcd
  have hb₀off : ¬ On b₀ lbd := by
    intro hx
    exact (h.rev.off_side hDlcd hClcd).1
      (on_of_on_line_of_ne (ne₂₃_of_btw hb₀) hDlcd hb₀lcd hDlbd hx hBlbd)
  have hsideAb₀ : SameSide lbd A b₀ :=
    (sameSide_of_sep_sep hCoff hb₀off hAoff (sep_of_btw hDlbd hb₀) hsep.symm).symm
  obtain ⟨a₀, ha₀⟩ := NeutralPlane.btw_extend h.ne₁₂
  obtain ⟨p₀, hp₀⟩ := NeutralPlane.btw_extend h.ne₂₄
  have hβ : angle A B D = angle C D B :=
    (parallel_transversal_angles hPP hρ (h.2.1 hAlab hBlab hClcd hDlcd)
      ⟨hBlab, hBlbd, hDlcd, hDlbd, h.ne₂₄⟩ hAlab hb₀lcd hsideAb₀
      ha₀ (NeutralPlane.btw_symm hb₀) hp₀).2.1
  -- the alternate-angle pair at `BD` w.r.t. the parallels `AD`, `BC`
  obtain ⟨c₀, hc₀⟩ := NeutralPlane.btw_extend (Ne.symm' h.ne₂₃)
  have hc₀lbc : On c₀ lbc := on₃_of_btw hc₀ hClbc hBlbc
  have hc₀off : ¬ On c₀ lbd := by
    intro hx
    have he : lbc = lbd := line_unique (ne₂₃_of_btw hc₀) hBlbc hc₀lbc hBlbd hx
    exact hCoff (by rw [← he]; exact hClbc)
  have hsideAc₀ : SameSide lbd A c₀ :=
    (sameSide_of_sep_sep hCoff hc₀off hAoff (sep_of_btw hBlbd hc₀) hsep.symm).symm
  obtain ⟨a₁, ha₁⟩ := NeutralPlane.btw_extend h.ne₁₄
  obtain ⟨p₁, hp₁⟩ := NeutralPlane.btw_extend (Ne.symm' h.ne₂₄)
  have hγ : angle A D B = angle C B D :=
    (parallel_transversal_angles hPP hρ (h.2.2 hAlad hDlad hBlbc hClbc)
      ⟨hDlad, hDlbd, hBlbc, hBlbd, Ne.symm' h.ne₂₄⟩ hAlad hc₀lbc hsideAc₀
      ha₁ (NeutralPlane.btw_symm hc₀) hp₁).2.1
  -- ASA on the two half-triangles
  have hT₁ : Triangle A B D := by
    rintro ⟨n, hAn, hBn, hDn⟩
    exact hAoff (on_of_on_line_of_ne h.ne₂₄ hBlbd hDlbd hBn hDn hAn)
  have hT₂ : Triangle C D B := by
    rintro ⟨n, hCn, hDn, hBn⟩
    exact hCoff (on_of_on_line_of_ne h.ne₂₄ hBlbd hDlbd hBn hDn hCn)
  obtain ⟨e₁, e₂, e₃, e₄⟩ :=
    asa_congruence hT₁ hT₂ hβ hγ (Or.inr (Or.inl (NeutralPlane.dist_comm B D)))
  refine ⟨⟨e₁, e₂, e₃, e₄, hβ, ?_⟩, ?_⟩
  · rw [NeutralPlane.angle_symm B D A, NeutralPlane.angle_symm D B C]
    exact hγ
  · -- the vertex angles at `B` and at `D`
    have hadd₁ : angle A B D + angle D B C = angle A B C :=
      OrderedPlane.angle_add (parallelogram_interiorAngle_diag h)
    have hadd₂ : angle A D B + angle B D C = angle A D C :=
      OrderedPlane.angle_add (parallelogram_interiorAngle_diag h.swap)
    rw [← hadd₁, ← hadd₂, hβ, NeutralPlane.angle_symm C D B, NeutralPlane.angle_symm D B C,
      ← hγ, Magnitude.add_comm (angle B D C) (angle A D B)]

/--
**`thm:parallelogram_diagonal`.**

> "Let `ABCD` be a parallelogram.  Then `|AB| = |CD|` and `|BC| = |AD|`, and `∠ABC = ∠ADC`
> and `∠BAD = ∠BCD`.  Moreover each diagonal divides the parallelogram into two
> correspondingly equal triangles."

**DISCLOSED NARROWING.**  (FIX-L23-F11: prose-only disclosure, now flagged with the standard
token of DESIGN.md §5.7.)
"Each diagonal divides … into two correspondingly equal triangles" is rendered *metrically*:
`CongruentTriangles A B D C D B` (diagonal `BD`) and `CongruentTriangles A B C C D A`
(diagonal `AC`), exactly the six-equation congruence of `def:congruent_triangles`.  The
*area-decomposition* content of "divides" is deliberately not part of this statement — it is
the (A2) producer discussed in the file header, consumed later against `DiagonalDivides`.

The proof is the book's: alternate angles at the diagonal (`prop:parallel_transversal_angles`),
then `thm:asa_congruence`; the vertex-angle equation adds the two alternate pairs across the
diagonal, using the derived interiority `parallelogram_interiorAngle_diag`.  The second
diagonal is the first applied to the relabelled parallelogram `BCDA`, with the plane-separation
appeals (U-1) discharged by `parallelogram_sep_diag`.
-/
theorem parallelogram_diagonal (hPP : ParallelPostulate P) {A B C D : P}
    (h : Parallelogram A B C D) :
    dist A B = dist C D ∧ dist B C = dist A D ∧
    angle A B C = angle A D C ∧ angle B A D = angle B C D ∧
    CongruentTriangles A B D C D B ∧ CongruentTriangles A B C C D A := by
  obtain ⟨hc₁, hang₁⟩ := parallelogram_diagonal_half hPP h
  obtain ⟨hc₂, hang₂⟩ := parallelogram_diagonal_half hPP h.cycle
  refine ⟨hc₁.1, ?_, hang₁, hang₂.symm, hc₁, CongruentTriangles.rotate hc₂⟩
  have := hc₂.1
  rw [NeutralPlane.dist_comm D A] at this
  exact this

end Parallelograms

/-! ############################################################################
    # `def:square`
    #
    # Stated here, before the book's `sec:squares`, because the two square-shaped
    # decomposition producers below quantify over it.  The label's section
    # material (`thm:square_construction` etc.) follows further down in the
    # book's order.
    ############################################################################ -/

section SquareDef

variable {P : Type u} [NeutralPlane P]

/--
**`def:square`.**

> "A *square* is a parallelogram `ABCD` in which all four sides have the same length, that is
> `|AB| = |BC| = |CD| = |DA|`, and in which all four angles are right angles."

The four angles of the parallelogram `ABCD` are `∠DAB`, `∠ABC`, `∠BCD`, `∠CDA`.
-/
def Square (A B C D : P) : Prop :=
  Parallelogram A B C D ∧
  (dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A) ∧
  (IsRight D A B ∧ IsRight A B C ∧ IsRight B C D ∧ IsRight C D A)

end SquareDef

/-! ############################################################################
    # THE MISSING AREA ASSUMPTIONS — named, NOT added to the base
    #
    # See the file header.  Each `def` below is a `Prop` in the style of stage
    # L2's `ParallelPostulate`: theorems that need it take it as an explicit
    # hypothesis, so the dependence is visible in every signature.  None of
    # them is derivable from the axiom base (`Divides := fun _ _ => False` and
    # `farea := fun _ => 0` are models of `FigurePlane`), and none is asserted
    # anywhere in this development.  `lean/REPORT-L3.md` states the axioms they
    # should become.
    ############################################################################ -/

section MissingAreaAssumptions

variable (P : Type u) [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [EuclidAreaPlane P] [FigurePlane P]

/--
**PROPOSED AXIOM (i) — `REPORT-T4.md` A-14, DESIGN.md §9.3 (i).  NOT ASSUMED HERE.**

A diagonal of a parallelogram divides it into its two triangles: the pieces of `ABCD` under
the diagonal `BD` are `ABD` and `CDB`, and under the diagonal `AC` they are `ABC` and `CDA`.
Consumed (via `ax:area_addition` (A2)) in the proofs of `thm:triangles_same_base_equal_area` and `thm:square_construction`, and through
`prop:parallelogram_double_triangle` by the Pythagoras proof.
-/
def DiagonalDivides : Prop :=
  ∀ {A B C D : P}, Parallelogram A B C D →
    FigurePlane.Divides ([A, B, C, D] : Fig P) [[A, B, D], [C, D, B]] ∧
    FigurePlane.Divides ([A, B, C, D] : Fig P) [[A, B, C], [C, D, A]]

/--
**PROPOSED AXIOM (ii) — `REPORT-T4.md` A-14, DESIGN.md §9.3 (ii).  NOT ASSUMED HERE.**

The decomposition instance of `prop:parallelograms_same_base_equal_area` (the decomposition step of its proof): with
`ABCD` and `EBCF` parallelograms over the base `BC` whose top sides lie on one line, and `E`
on the ray `AD`, the quadrilateral `ABCF` is divided by the segment `DC` into `ABCD` and the
triangle `DCF`, and by the segment `EB` into the triangle `ABE` and `EBCF`.

The premises deliberately include the *whole* configuration (both parallelograms, the common
top line, the base line, and the direction fact `OnRay A D E`) — a stronger premise makes the
proposed axiom weaker, which is the safe direction.
-/
def FlankDivides : Prop :=
  ∀ {A B C D E F : P} {l lbc : Line P},
    Parallelogram A B C D → Parallelogram E B C F →
    On A l → On D l → On E l → On F l → On B lbc → On C lbc →
    OnRay A D E → E ≠ A →
    FigurePlane.Divides ([A, B, C, F] : Fig P) [[A, B, C, D], [D, C, F]] ∧
    FigurePlane.Divides ([A, B, C, F] : Fig P) [[A, B, E], [E, B, C, F]]

/--
**PROPOSED AXIOM (iii) — `REPORT-T4.md` A-14/A-15, DESIGN.md §9.3 (iii).  NOT ASSUMED HERE.**

The corner-square decomposition of `lem:square_area_monotone` (the corner-square step of its proof): a square `OUTV`
erected inside the corner `O` of a larger square `OQRS` (with `U` strictly inside the side
`OQ` and `V` strictly inside the side `OS`) divides it into the corner square and the
L-shaped remainder.  The remainder is delivered **triangulated** — as the four triangles of
the fan from `T` — rather than as the L-shaped hexagon, for two reasons: (a) it is exactly
what the lemma's strictness step needs, since the positivity assumption
(`NondegenerateAreas`) is only statable for triangles; (b) it implies the hexagon reading by
(A2) itself, so it is not weaker.  A-15 ("the remainder is a figure with an area") is free in
the vertex-list representation, as `Area.lean`'s header records.
-/
def CornerSquareDivides : Prop :=
  ∀ {O U T V Q R S : P}, Square O U T V → Square O Q R S →
    Btw O U Q → Btw O V S →
    FigurePlane.Divides ([O, Q, R, S] : Fig P)
      [[O, U, T, V], [T, U, Q], [T, Q, R], [T, R, S], [T, S, V]]

/--
**PROPOSED AXIOM (iv) — `REPORT-T4.md` A-14, DESIGN.md §9.3 (iv).  NOT ASSUMED HERE.**

The transversal decomposition of the proof of `thm:pythagoras` (GAP #13): with `BDEC` a
square, `M` strictly inside the side `BC` and `L` strictly inside the opposite side `DE`, the
segment `ML` divides the square into the two parallelograms `MBDL` and `LECM`.  The pieces
are listed in the vertex order in which `prop:parallelogram_double_triangle` consumes them.
-/
def SquareTransversalDivides : Prop :=
  ∀ {B D E C M L : P}, Square B D E C → Btw B M C → Btw D L E →
    FigurePlane.Divides ([B, D, E, C] : Fig P) [[M, B, D, L], [L, E, C, M]]

/--
**PROPOSED AXIOM (v) — the POSITIVITY gap; see the file header.  NOT ASSUMED HERE.**

A genuine (non-degenerate) triangle has nonzero area.  Nothing in `EuclidAreaPlane` or
`FigurePlane` implies this — the all-zero interpretation satisfies every area axiom — yet
`lem:square_area_monotone` is false without it, and with it the converse half of
`thm:pythagoras`.  This is the area analogue of `OrderedPlane.angle_ne_zero`, which the base
*does* assume for angles.
-/
def NondegenerateAreas : Prop :=
  ∀ {A B C : P}, ¬ Collinear A B C → EuclidAreaPlane.triArea A B C ≠ 0

end MissingAreaAssumptions

/-! ############################################################################
    # `prop:parallelograms_same_base_equal_area` — the shear invariance
    #
    # The book's proof rests on an unproved direction appeal (GAP-T4 in the proof of `thm:parallelogram_diagonal`:
    # the order of `A, D, E, F` on the common line, "recorded and proceeded
    # with") and on the uniqueness of segment transfer (U-5).  Both are
    # DERIVED here: the configuration lemmas below settle the positions of `E`
    # and `F` from the parallelisms alone, using Pasch, `two_sides` and the
    # metric betweenness criterion.  The Lean statement is therefore *stronger*
    # than the printed proof: no order hypothesis is taken.
    ############################################################################ -/

section Shear

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  A point on the ray opposite to `AD` sees `A` between itself
and `D`. -/
theorem btw_of_opp_rays {l : Line P} {A D d₀ E : P}
    (hAl : On A l) (hDl : On D l) (hEl : On E l)
    (hb : Btw D A d₀) (hE : OnRay A d₀ E) (hEA : E ≠ A) : Btw E A D := by
  have hd₀l : On d₀ l := on₃_of_btw hb hDl hAl
  have hDA : D ≠ A := ne₁₂_of_btw hb
  have hd₀A : d₀ ≠ A := Ne.symm' (ne₂₃_of_btw hb)
  have hDray : ¬ OnRay A d₀ D := fun hD =>
    not_btw_of_onRay_pair hD (onRay_self A d₀) hDA hd₀A hb
  have hED : E ≠ D := fun he => hDray (he ▸ hE)
  obtain ⟨Q, hQ⟩ := exists_off_line l
  have hAQ : A ≠ Q := fun he => hQ (he ▸ hAl)
  obtain ⟨m, ⟨hAm, hQm⟩, -⟩ := EuclidPlane.line_through_two_points hAQ
  have hd₀m : ¬ On d₀ m := not_on_of_other_line hAl hAm hQm hQ hd₀l hd₀A
  have hDm : ¬ On D m := not_on_of_other_line hAl hAm hQm hQ hDl hDA
  have hsE : SameSide m d₀ E := sameSide_of_onRay_vertex hAm hd₀m hE hEA
  have hsepED : Sep m E D :=
    sep_of_sameSide_sep hAm hQm hAQ hsE (Sep.symm ⟨A, hAm, hb⟩) hDm
  obtain ⟨X, hXm, hXb⟩ := hsepED
  have hXl : On X l := by
    obtain ⟨n, hEn, hXn, hDn⟩ := NeutralPlane.btw_collinear hXb
    exact on_of_on_line_of_ne hED hEl hDl hEn hDn hXn
  have hXA : X = A := by
    by_contra hne
    exact hQ (by rw [line_unique hne hXl hAl hXm hAm]; exact hQm)
  rw [hXA] at hXb
  exact hXb

omit [OrderedPlane P] in
/-- AUXILIARY (no label).  **The key side fact of the overlapping configuration**: when `E`
is not beyond `D` (seen from `A`), the vertices `C` and `D` lie on the same side of the line
`EB`.  This is what forces the second parallelogram's fourth vertex `F` to the far side of
`E`/`D`, replacing the book's unproved direction appeal.  (Note it needs only the *first*
parallelogram: `E` is just a point of the top line distinct from `A` and `D` and not beyond
`D`.) -/
theorem flank_sameSide {A B C D E : P} {l lbc lEB : Line P}
    (h₁ : Parallelogram A B C D)
    (hAl : On A l) (hDl : On D l) (hEl : On E l)
    (hBlbc : On B lbc) (hClbc : On C lbc)
    (hElEB : On E lEB) (hBlEB : On B lEB)
    (hEA : E ≠ A) (hED : E ≠ D) (hnb : ¬ Btw E D A) : SameSide lEB C D := by
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₂
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₃₄
  have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
  have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
  have hCl : ¬ On C l := fun hx => hpar.2 ⟨C, hx, hClbc⟩
  have hClEB : ¬ On C lEB := by
    intro hx
    have he : lEB = lbc := line_unique h₁.ne₂₃ hBlEB hx hBlbc hClbc
    exact hpar.2 ⟨E, hEl, by rw [← he]; exact hElEB⟩
  have hDlEB : ¬ On D lEB := by
    intro hx
    have he : lEB = l := line_unique (Ne.symm' hED) hx hElEB hDl hEl
    exact hBl (by rw [← he]; exact hBlEB)
  rcases sameSide_or_sep hClEB hDlEB with hs | hsep
  · exact hs
  exfalso
  obtain ⟨X, hXlEB, hXb⟩ := hsep
  have hXlcd : On X lcd := by
    obtain ⟨n, hCn, hXn, hDn⟩ := NeutralPlane.btw_collinear hXb
    exact on_of_on_line_of_ne h₁.ne₃₄ hClcd hDlcd hCn hDn hXn
  have hlcdl : lcd ≠ l := by
    intro he
    exact hCl (by rw [← he]; exact hClcd)
  have hXl : ¬ On X l := by
    intro hx
    have hXE : X = E := by
      by_contra hne
      exact hBl (by rw [line_unique hne hx hEl hXlEB hElEB]; exact hBlEB)
    exact hlcdl (line_unique hED (hXE ▸ hXlcd) hDlcd hEl hDl)
  have hsXC : SameSide l X C := sameSide_of_btw_vertex hDl hXl (NeutralPlane.btw_symm hXb)
  have hsCB : SameSide l C B := parallel_same_side hpar hClbc hBlbc
  have hsBX : SameSide l B X :=
    (sameSide_trans' hAl hDl h₁.ne₁₄ hsXC hsCB).symm
  have hray : OnRay E B X := onRay_of_sameSide hEl hElEB hBlEB hXlEB hBl hXl hsBX
  have hXE : X ≠ E := fun he => hXl (he ▸ hEl)
  rcases hray with he | he | hEXB | hEBX
  · exact hXE he
  · exact (h₁.rev.off_side hDlcd hClcd).1 (he ▸ hXlcd)
  · -- `X` strictly between `E` and `B` — but `E` and `B` are on the same side of `CD`
    have hElcd : ¬ On E lcd := fun hx => hlcdl (line_unique hED hx hDlcd hEl hDl)
    have hsEA : SameSide lcd E A := by
      refine ⟨hElcd, (h₁.rev.off_side hDlcd hClcd).2, ?_⟩
      rintro ⟨W, hWlcd, hWb⟩
      obtain ⟨n, hEn, hWn, hAn⟩ := NeutralPlane.btw_collinear hWb
      have hWl : On W l := on_of_on_line_of_ne hEA hEl hAl hEn hAn hWn
      by_cases hWD : W = D
      · exact hnb (hWD ▸ hWb)
      · exact hlcdl (line_unique hWD hWlcd hDlcd hWl hDl)
    have hsAB : SameSide lcd A B :=
      parallel_same_side (h₁.2.1 hAlab hBlab hClcd hDlcd).symm hAlab hBlab
    have hsEB : SameSide lcd E B :=
      sameSide_trans' hClcd hDlcd h₁.ne₃₄ hsEA hsAB
    exact hsEB.2.2 ⟨X, hXlcd, hEXB⟩
  · -- `X` beyond `B` — but `X` and `E` are on the same side of `BC`
    have hXlbc : ¬ On X lbc := by
      intro hx
      have he : lbc = lcd :=
        line_unique (Ne.symm' (ne₁₂_of_btw hXb)) hx hClbc hXlcd hClcd
      exact hpar.2 ⟨D, hDl, by rw [he]; exact hDlcd⟩
    have hsXD : SameSide lbc X D := sameSide_of_btw_vertex hClbc hXlbc hXb
    have hsDE : SameSide lbc D E := parallel_same_side hpar.symm hDl hEl
    have hsXE : SameSide lbc X E :=
      sameSide_trans' hBlbc hClbc h₁.ne₂₃ hsXD hsDE
    exact hsXE.2.2 ⟨B, hBlbc, NeutralPlane.btw_symm hEBX⟩

variable [ContinuityPlane P] [CongruencePlane P]

/-- AUXILIARY (no label).  In the shear configuration the fourth vertices cannot coincide
unless the second ones do: `D ≠ F` whenever `E ≠ A`.  (Two distinct parallels to `CD`/`CF`
through `B` would otherwise exist.) -/
theorem flank_DF_ne (hPP : ParallelPostulate P) {A B C D E F : P} {l lbc : Line P}
    (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAl : On A l) (hDl : On D l) (hEl : On E l)
    (hBlbc : On B lbc) (hClbc : On C lbc) (hEA : E ≠ A) : D ≠ F := by
  intro heq
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₂
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₃₄
  have hEB : E ≠ B := by
    intro he
    exact (h₁.2.2 hAl hDl hBlbc hClbc).2 ⟨E, hEl, he ▸ hBlbc⟩
  obtain ⟨lEB, ⟨hElEB, hBlEB⟩, -⟩ := EuclidPlane.line_through_two_points hEB
  have hFlcd : On F lcd := heq ▸ hDlcd
  have hp₁ : Parallel lab lcd := h₁.2.1 hAlab hBlab hClcd hDlcd
  have hp₂ : Parallel lEB lcd := h₂.2.1 hElEB hBlEB hClcd hFlcd
  by_cases hle : lab = lEB
  · have hElab : On E lab := by rw [hle]; exact hElEB
    have hll : lab = l := line_unique hEA hElab hAlab hEl hAl
    exact (h₁.2.2 hAl hDl hBlbc hClbc).2 ⟨B, by rw [← hll]; exact hBlab, hBlbc⟩
  · exact (parallel_transitive hPP hρ hClcd hp₁ hp₂.symm hle).2 ⟨B, hBlab, hBlEB⟩

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  **Case "E beyond D"** of the shear proof: `Btw A D E` forces
`Btw D E F`.  Pasch on the triangle `AEB` with the line `CD` produces the crossing point `Z`
of the segment `EB` with `CD`; `Z` is shown to lie strictly between `D` and `C`, so `CD`
separates `D` from `C`… from which `EB` separates `D` from `F`, and the crossing point of
`DF` with `EB` is `E`. -/
theorem flank_beyond {A B C D E F : P} {l lbc : Line P}
    (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAl : On A l) (hDl : On D l) (hEl : On E l) (hFl : On F l)
    (hBlbc : On B lbc) (hClbc : On C lbc)
    (hDF : D ≠ F) (hADE : Btw A D E) : Btw D E F := by
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₂
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₃₄
  obtain ⟨lcf, ⟨hClcf, hFlcf⟩, -⟩ := EuclidPlane.line_through_two_points h₂.ne₃₄
  have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
  have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
  have hCl : ¬ On C l := fun hx => hpar.2 ⟨C, hx, hClbc⟩
  have hEB : E ≠ B := fun he => hBl (he ▸ hEl)
  obtain ⟨lEB, ⟨hElEB, hBlEB⟩, -⟩ := EuclidPlane.line_through_two_points hEB
  have hAE : A ≠ E := ne₁₃_of_btw hADE
  have hDE : D ≠ E := ne₂₃_of_btw hADE
  have hlcdl : lcd ≠ l := fun he => hCl (by rw [← he]; exact hClcd)
  have hElcd : ¬ On E lcd := fun hx => hlcdl (line_unique (Ne.symm' hDE) hx hDlcd hEl hDl)
  -- Pasch: the line `CD` enters the triangle `AEB` through the side `AE` (at `D`)
  have hncol : ¬ ∃ n : Line P, On A n ∧ On E n ∧ On B n := by
    rintro ⟨n, hAn, hEn, hBn⟩
    exact hBl (on_of_on_line_of_ne hAE hAl hEl hAn hEn hBn)
  have hAlcd : ¬ On A lcd := (h₁.rev.off_side hDlcd hClcd).2
  have hBlcd : ¬ On B lcd := (h₁.rev.off_side hDlcd hClcd).1
  have hp₁ : Parallel lab lcd := h₁.2.1 hAlab hBlab hClcd hDlcd
  have hpasch := NeutralPlane.pasch hncol hAlcd hElcd hBlcd ⟨D, hDlcd, hADE⟩
  have hZ : ∃ Z : P, On Z lcd ∧ Btw E Z B := by
    rcases hpasch with ⟨Y, hYlcd, hYb⟩ | hZ
    · exfalso
      obtain ⟨n, hAn, hYn, hBn⟩ := NeutralPlane.btw_collinear hYb
      exact hp₁.2 ⟨Y, on_of_on_line_of_ne h₁.ne₁₂ hAlab hBlab hAn hBn hYn, hYlcd⟩
    · exact hZ
  obtain ⟨Z, hZlcd, hZb⟩ := hZ
  have hZD : Z ≠ D := by
    rintro rfl
    obtain ⟨n, hEn, hZn, hBn⟩ := NeutralPlane.btw_collinear hZb
    exact hBl (on_of_on_line_of_ne hDE hDl hEl hZn hEn hBn)
  have hZC : Z ≠ C := by
    rintro rfl
    obtain ⟨n, hEn, hZn, hBn⟩ := NeutralPlane.btw_collinear hZb
    exact hpar.2 ⟨E, hEl, on_of_on_line_of_ne (Ne.symm' h₁.ne₂₃) hClbc hBlbc hZn hBn hEn⟩
  have hZoffl : ¬ On Z l := by
    intro hx
    exact hlcdl (line_unique hZD hZlcd hDlcd hx hDl)
  -- `Z` lies strictly between `D` and `C`
  have hsZB : SameSide l Z B := sameSide_of_btw_vertex hEl hZoffl hZb
  have hsBC : SameSide l B C := parallel_same_side hpar hBlbc hClbc
  have hsZC : SameSide l Z C := sameSide_trans' hAl hDl h₁.ne₁₄ hsZB hsBC
  have hZoffbc : ¬ On Z lbc := by
    intro hx
    have he : lbc = lcd := line_unique hZC hx hClbc hZlcd hClcd
    exact hpar.2 ⟨D, hDl, by rw [he]; exact hDlcd⟩
  have hDZC : Btw D Z C := by
    rcases NeutralPlane.btw_total hDlcd hZlcd hClcd (Ne.symm' hZD) hZC
        (Ne.symm' h₁.ne₃₄) with hb | hb | hb
    · exact hb
    · exact absurd ⟨D, hDl, hb⟩ hsZC.2.2
    · exfalso
      have hsZE : SameSide lbc Z E :=
        sameSide_of_btw_vertex hBlbc hZoffbc (NeutralPlane.btw_symm hZb)
      have hsDE : SameSide lbc D E := parallel_same_side hpar.symm hDl hEl
      have hsDZ : SameSide lbc D Z :=
        sameSide_trans' hBlbc hClbc h₁.ne₂₃ hsDE hsZE.symm
      exact hsDZ.2.2 ⟨C, hClbc, hb⟩
  -- hence `EB` separates `D` from `C`, hence from `F`; the crossing point is `E`
  have hZlEB : On Z lEB := by
    obtain ⟨n, hEn, hZn, hBn⟩ := NeutralPlane.btw_collinear hZb
    exact on_of_on_line_of_ne hEB hElEB hBlEB hEn hBn hZn
  have hDoffEB : ¬ On D lEB := by
    intro hx
    have he : lEB = l := line_unique hDE hx hElEB hDl hEl
    exact hBl (by rw [← he]; exact hBlEB)
  have hsCF : SameSide lEB C F :=
    parallel_same_side (h₂.2.1 hElEB hBlEB hClcf hFlcf) hClcf hFlcf
  have hsepDF : Sep lEB D F :=
    (sep_of_sameSide_sep hElEB hBlEB hEB hsCF (Sep.symm ⟨Z, hZlEB, hDZC⟩) hDoffEB).symm
  obtain ⟨X, hXlEB, hXb⟩ := hsepDF
  have hXl : On X l := by
    obtain ⟨n, hDn, hXn, hFn⟩ := NeutralPlane.btw_collinear hXb
    exact on_of_on_line_of_ne hDF hDl hFl hDn hFn hXn
  have hXE : X = E := by
    by_contra hne
    exact hBl (by rw [line_unique hne hXl hEl hXlEB hElEB]; exact hBlEB)
  rw [hXE] at hXb
  exact hXb

/-- AUXILIARY (no label).  **Case "E inside AD"** of the shear proof: `Btw A E D` forces
`Btw E D F`.  The side fact `flank_sameSide` puts `D` (hence `F`) on the far side of the line
`EB`; the position `Btw D E F` then contradicts the separation `Btw A E D`, and `Btw E F D`
is refuted metrically (`|EF| = |AD| > |ED|`). -/
theorem flank_between (hPP : ParallelPostulate P) {A B C D E F : P} {l lbc : Line P}
    (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAl : On A l) (hDl : On D l) (hEl : On E l) (hFl : On F l)
    (hBlbc : On B lbc) (hClbc : On C lbc)
    (hDF : D ≠ F) (hAED : Btw A E D) : Btw E D F := by
  obtain ⟨lcf, ⟨hClcf, hFlcf⟩, -⟩ := EuclidPlane.line_through_two_points h₂.ne₃₄
  have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
  have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
  have hEB : E ≠ B := fun he => hBl (he ▸ hEl)
  obtain ⟨lEB, ⟨hElEB, hBlEB⟩, -⟩ := EuclidPlane.line_through_two_points hEB
  have hEA : E ≠ A := Ne.symm' (ne₁₂_of_btw hAED)
  have hED : E ≠ D := ne₂₃_of_btw hAED
  have hEF : E ≠ F := h₂.ne₁₄
  have hnb : ¬ Btw E D A := fun hb =>
    Magnitude.lt_asymm (dist_lt_of_btw hAED) (dist_lt_of_btw (NeutralPlane.btw_symm hb))
  have hsCD : SameSide lEB C D :=
    flank_sameSide h₁ hAl hDl hEl hBlbc hClbc hElEB hBlEB hEA hED hnb
  have htop : dist E F = dist A D := by
    have p₁ := (parallelogram_diagonal hPP h₁).2.1
    have p₂ := (parallelogram_diagonal hPP h₂).2.1
    exact p₂.symm.trans p₁
  have hFoffEB : ¬ On F lEB := by
    intro hx
    have he : lEB = l := line_unique (Ne.symm' hEF) hx hElEB hFl hEl
    exact hBl (by rw [← he]; exact hBlEB)
  have hsCF : SameSide lEB C F :=
    parallel_same_side (h₂.2.1 hElEB hBlEB hClcf hFlcf) hClcf hFlcf
  have hsFD : SameSide lEB F D :=
    sameSide_trans' hElEB hBlEB hEB hsCF.symm hsCD
  rcases NeutralPlane.btw_total hEl hDl hFl hED hDF hEF with hb | hb | hb
  · exact hb
  · -- `Btw D E F`: then `F` lies on the ray `EA`, and `A`, `D` end up on one side of `EB`
    exfalso
    have hrayFA : OnRay E F A :=
      sameRay_of_btw_btw hb (NeutralPlane.btw_symm hAED)
    have hsFA : SameSide lEB F A :=
      sameSide_of_onRay_vertex hElEB hFoffEB hrayFA (Ne.symm' hEA)
    have hsAD : SameSide lEB A D :=
      sameSide_trans' hElEB hBlEB hEB hsFA.symm hsFD
    exact hsAD.2.2 ⟨E, hElEB, hAED⟩
  · -- `Btw E F D`: metrically impossible, `|EF| = |AD| > |ED| > |EF|`
    exfalso
    have k₁ : dist E F < dist E D := dist_lt_of_btw hb
    have k₂ : dist D E < dist D A := dist_lt_of_btw (NeutralPlane.btw_symm hAED)
    rw [NeutralPlane.dist_comm D E, NeutralPlane.dist_comm D A] at k₂
    have k₃ : dist E F < dist A D := Magnitude.lt_trans k₁ k₂
    rw [htop] at k₃
    exact Magnitude.lt_irrefl _ k₃

end Shear

section ShearArea

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P] [EuclidAreaPlane P] [FigurePlane P]

/-- AUXILIARY (no label).  `prop:parallelograms_same_base_equal_area` in the normalized
configuration `E` on the ray `AD`.  The labelled theorem below derives the normalization. -/
theorem pgram_area_aux (hPP : ParallelPostulate P) (hdiv : FlankDivides P)
    {A B C D E F : P} {l lbc : Line P}
    (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAl : On A l) (hDl : On D l) (hEl : On E l) (hFl : On F l)
    (hBlbc : On B lbc) (hClbc : On C lbc)
    (hray : OnRay A D E) (hEA : E ≠ A) :
    FigurePlane.farea ([A, B, C, D] : Fig P) = FigurePlane.farea ([E, B, C, F] : Fig P) := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₂
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₃₄
  have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
  have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
  have hCl : ¬ On C l := fun hx => hpar.2 ⟨C, hx, hClbc⟩
  have hsBC : SameSide l B C := parallel_same_side hpar hBlbc hClbc
  have hDF : D ≠ F := flank_DF_ne hPP h₁ h₂ hAl hDl hEl hBlbc hClbc hEA
  have htop : dist A D = dist E F := by
    have p₁ := (parallelogram_diagonal hPP h₁).2.1
    have p₂ := (parallelogram_diagonal hPP h₂).2.1
    exact p₁.symm.trans p₂
  -- the two facts the flank-triangle comparison needs, per configuration
  have key : dist A E = dist D F ∧ angle B A E = angle C D F := by
    rcases hray with rfl | rfl | hAED | hADE
    · exact absurd rfl hEA
    · -- `E = D`: the fourth vertex `F` lies beyond `D`
      obtain ⟨lbd, ⟨hBlbd, hDlbd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₂₄
      obtain ⟨hAoff, hCoff⟩ := h₁.off_diag hBlbd hDlbd
      have hsep : Sep lbd A C := parallelogram_sep_diag h₁ hBlbd hDlbd
      have hFA : F ≠ A := by
        rintro rfl
        obtain ⟨lac, ⟨hAlac, hClac⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₃
        obtain ⟨X, hXlbd, hXb⟩ := hsep
        obtain ⟨n, hAn, hXn, hCn⟩ := NeutralPlane.btw_collinear hXb
        exact (h₂.2.1 hDlbd hBlbd hClac hAlac).2
          ⟨X, hXlbd, on_of_on_line_of_ne h₁.ne₁₃ hAlac hClac hAn hCn hXn⟩
      have hFoff : ¬ On F lbd := by
        intro hx
        have he : lbd = l := line_unique hDF hDlbd hx hDl hFl
        exact hBl (by rw [← he]; exact hBlbd)
      have hsFC : SameSide lbd F C := by
        obtain ⟨lcf, ⟨hClcf, hFlcf⟩, -⟩ := EuclidPlane.line_through_two_points h₂.ne₃₄
        exact (parallel_same_side (h₂.2.1 hDlbd hBlbd hClcf hFlcf) hClcf hFlcf).symm
      have hADF : Btw A E F := by
        rcases sameSide_or_sep hAoff hFoff with hs | hsep'
        · exact absurd (sep_of_sameSide_sep hBlbd hDlbd h₁.ne₂₄ hs hsep hCoff) hsFC.2.2
        · obtain ⟨X, hXlbd, hXb⟩ := hsep'
          have hXl : On X l := by
            obtain ⟨n, hAn, hXn, hFn⟩ := NeutralPlane.btw_collinear hXb
            exact on_of_on_line_of_ne (Ne.symm' hFA) hAl hFl hAn hFn hXn
          have hXD : X = E := by
            by_contra hne
            have he : l = lbd := line_unique hne hXl hDl hXlbd hDlbd
            exact hBl (by rw [he]; exact hBlbd)
          rw [hXD] at hXb
          exact hXb
      refine ⟨htop, ?_⟩
      obtain ⟨b₁, hb₁⟩ := NeutralPlane.btw_extend (Ne.symm' h₁.ne₁₂)
      obtain ⟨c₁, hc₁⟩ := NeutralPlane.btw_extend h₁.ne₃₄
      exact (parallel_transversal_angles hPP hρ (h₁.2.1 hAlab hBlab hClcd hDlcd)
        ⟨hAlab, hAl, hDlcd, hDl, h₁.ne₁₄⟩ hBlab hClcd hsBC hb₁ hc₁ hADF).2.2
    · -- `Btw A E D` (the overlapping configuration)
      have hEDF : Btw E D F :=
        flank_between hPP h₁ h₂ hAl hDl hEl hFl hBlbc hClbc hDF hAED
      have hlen : dist A E = dist D F := by
        refine Magnitude.add_right_cancel (z := dist E D) ?_
        rw [NeutralPlane.dist_add hAED, htop, ← NeutralPlane.dist_add hEDF,
          Magnitude.add_comm (dist E D) (dist D F)]
      have hang : angle B A E = angle C D F := by
        obtain ⟨p₀, hp₀⟩ := NeutralPlane.btw_extend h₁.ne₁₄
        obtain ⟨b₁, hb₁⟩ := NeutralPlane.btw_extend (Ne.symm' h₁.ne₁₂)
        obtain ⟨c₁, hc₁⟩ := NeutralPlane.btw_extend h₁.ne₃₄
        have hcorr : angle B A D = angle C D p₀ :=
          (parallel_transversal_angles hPP hρ (h₁.2.1 hAlab hBlab hClcd hDlcd)
            ⟨hAlab, hAl, hDlcd, hDl, h₁.ne₁₄⟩ hBlab hClcd hsBC hb₁ hc₁ hp₀).2.2
        have hrayF : OnRay D p₀ F := by
          rcases half_line hDl hAl hFl hp₀ (Ne.symm' hDF) with hr | hr
          · exact absurd hEDF (not_btw_of_onRay_pair
              (onRay_of_btw_mid (NeutralPlane.btw_symm hAED)) hr
              (ne₂₃_of_btw hAED) (Ne.symm' hDF))
          · exact hr
        rw [angle_of_ray (onRay_of_btw_mid hAED) hEA, hcorr]
        exact (angle_of_ray hrayF (Ne.symm' hDF)).symm
      exact ⟨hlen, hang⟩
    · -- `Btw A D E` (the disjoint configuration)
      have hDEF : Btw D E F :=
        flank_beyond h₁ h₂ hAl hDl hEl hFl hBlbc hClbc hDF hADE
      have hlen : dist A E = dist D F := by
        rw [← NeutralPlane.dist_add hADE, ← NeutralPlane.dist_add hDEF, htop,
          Magnitude.add_comm (dist E F) (dist D E)]
      have hang : angle B A E = angle C D F := by
        obtain ⟨b₁, hb₁⟩ := NeutralPlane.btw_extend (Ne.symm' h₁.ne₁₂)
        obtain ⟨c₁, hc₁⟩ := NeutralPlane.btw_extend h₁.ne₃₄
        have hcorr : angle B A D = angle C D E :=
          (parallel_transversal_angles hPP hρ (h₁.2.1 hAlab hBlab hClcd hDlcd)
            ⟨hAlab, hAl, hDlcd, hDl, h₁.ne₁₄⟩ hBlab hClcd hsBC hb₁ hc₁ hADE).2.2
        rw [angle_of_ray (onRay_of_btw hADE) hEA, hcorr]
        exact (angle_of_ray (onRay_of_btw hDEF) (Ne.symm' hDF)).symm
      exact ⟨hlen, hang⟩
  obtain ⟨hlen, hang⟩ := key
  -- (A1) on the congruent flank triangles, then (A2) on the two decompositions of `ABCF`
  have hT₁ : Triangle B A E := by
    rintro ⟨n, hBn, hAn, hEn⟩
    exact hBl (on_of_on_line_of_ne hEA hEl hAl hEn hAn hBn)
  have hT₂ : Triangle C D F := by
    rintro ⟨n, hCn, hDn, hFn⟩
    exact hCl (on_of_on_line_of_ne hDF hDl hFl hDn hFn hCn)
  have hBA_CD : dist B A = dist C D := by
    rw [NeutralPlane.dist_comm B A]
    exact (parallelogram_diagonal hPP h₁).1
  obtain ⟨hBE_CF, -, -⟩ := sas_congruence hT₁ hT₂ hBA_CD hlen hang
  have hcong : FigCongruent ([A, B, E] : Fig P) [D, C, F] :=
    figCongruent_triangle
      (by rw [NeutralPlane.dist_comm A B, NeutralPlane.dist_comm D C]; exact hBA_CD)
      hlen hBE_CF
  have hfe : FigurePlane.farea ([A, B, E] : Fig P) = FigurePlane.farea ([D, C, F] : Fig P) :=
    FigurePlane.farea_congr hcong
  obtain ⟨hd₁, hd₂⟩ := hdiv h₁ h₂ hAl hDl hEl hFl hBlbc hClbc hray hEA
  have e₁ := farea_split_two hd₁
  have e₂ := farea_split_two hd₂
  have hstep : FigurePlane.farea ([A, B, C, D] : Fig P)
        + FigurePlane.farea ([D, C, F] : Fig P)
      = FigurePlane.farea ([E, B, C, F] : Fig P)
        + FigurePlane.farea ([D, C, F] : Fig P) := by
    rw [e₁, ← e₂, ← hfe,
      Magnitude.add_comm (FigurePlane.farea ([A, B, E] : Fig P))
        (FigurePlane.farea ([E, B, C, F] : Fig P))]
  exact Magnitude.add_right_cancel hstep

/--
**`prop:parallelograms_same_base_equal_area`.**

> "Let `ABCD` and `EBCF` be two parallelograms over the same segment `BC`, and suppose
> moreover that the lines `AD` and `EF` are the same line.  Then `ABCD` and `EBCF` have the
> same area."

The common line is the hypothesis `l` carrying `A`, `D`, `E`, `F`.

**Hypotheses beyond the book's:** `hdiv : FlankDivides P` — the (A2) decomposition producer
of the file header, disclosed there and in `REPORT-L3.md`.

**Stronger than the book's proof in two respects.**  The printed proof (i) *assumes* the
direction fact ("the segments `AD` and `EF` point in the same direction", GAP-T4 in the proof of `thm:parallelogram_diagonal`) and
(ii) uses the *uniqueness of segment transfer* in its case (i) (U-5).  Here both are
**derived**: the case `E = A` forces `F = D` by parallel uniqueness (no transfer axiom), and
the general position of `E` and `F` is settled by `flank_sameSide` / `flank_beyond` /
`flank_between` from Pasch, plane separation and the metric betweenness criterion.  The
case list of the printed proof — (i) `A = E`, (ii) order `A, D, E, F`, (iii) order
`A, E, D, F`, "after interchanging the names if necessary" — appears here as the four-way
`OnRay`/opposite-ray split, with the interchange realized by applying the normalized lemma to
`(EBCF, ABCD)`.
-/
theorem parallelograms_same_base_equal_area (hPP : ParallelPostulate P)
    (hdiv : FlankDivides P) {A B C D E F : P} {l : Line P}
    (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAl : On A l) (hDl : On D l) (hEl : On E l) (hFl : On F l) :
    FigurePlane.farea ([A, B, C, D] : Fig P) = FigurePlane.farea ([E, B, C, F] : Fig P) := by
  obtain ⟨lbc, ⟨hBlbc, hClbc⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₂₃
  by_cases hEA : E = A
  · -- `E = A` forces `F = D`: the two parallelograms coincide
    subst hEA
    obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
    obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₁₂
    obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.ne₃₄
    obtain ⟨lcf, ⟨hClcf, hFlcf⟩, -⟩ := EuclidPlane.line_through_two_points h₂.ne₃₄
    have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
    have hCl : ¬ On C l := fun hx => hpar.2 ⟨C, hx, hClbc⟩
    have hp₁ : Parallel lab lcd := h₁.2.1 hAlab hBlab hClcd hDlcd
    have hp₂ : Parallel lab lcf := h₂.2.1 hAlab hBlab hClcf hFlcf
    have hcdcf : lcd = lcf := by
      by_contra hne
      exact (parallel_transitive hPP hρ hAlab hp₁.symm hp₂ hne).2 ⟨C, hClcd, hClcf⟩
    have hFD : F = D := by
      by_contra hne
      have hFlcd : On F lcd := by rw [hcdcf]; exact hFlcf
      have he : l = lcd := line_unique (Ne.symm' hne) hDl hFl hDlcd hFlcd
      exact hCl (by rw [he]; exact hClcd)
    subst hFD
    rfl
  · obtain ⟨d₀, hd₀⟩ := NeutralPlane.btw_extend (Ne.symm' h₁.ne₁₄)
    rcases half_line hAl hDl hEl hd₀ hEA with hr | hr
    · exact pgram_area_aux hPP hdiv h₁ h₂ hAl hDl hEl hFl hBlbc hClbc hr hEA
    · -- `E` on the opposite ray: interchange the names of the two parallelograms
      have hEAD : Btw E A D := btw_of_opp_rays hAl hDl hEl hd₀ hr hEA
      have hpar : Parallel l lbc := h₁.2.2 hAl hDl hBlbc hClbc
      have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
      have hEB : E ≠ B := fun he => hBl (he ▸ hEl)
      obtain ⟨lEB, ⟨hElEB, hBlEB⟩, -⟩ := EuclidPlane.line_through_two_points hEB
      obtain ⟨lcf, ⟨hClcf, hFlcf⟩, -⟩ := EuclidPlane.line_through_two_points h₂.ne₃₄
      have hED : E ≠ D := ne₁₃_of_btw hEAD
      have hnb : ¬ Btw E D A := fun hb =>
        Magnitude.lt_asymm (dist_lt_of_btw hEAD) (dist_lt_of_btw hb)
      have hsCD : SameSide lEB C D :=
        flank_sameSide h₁ hAl hDl hEl hBlbc hClbc hElEB hBlEB hEA hED hnb
      have hDoffEB : ¬ On D lEB := hsCD.2.1
      have hAoffEB : ¬ On A lEB := by
        intro hx
        have he : lEB = l := line_unique hEA hElEB hx hEl hAl
        exact hBl (by rw [← he]; exact hBlEB)
      have hFoffEB : ¬ On F lEB := by
        intro hx
        have he : lEB = l := line_unique (Ne.symm' h₂.ne₁₄) hx hElEB hFl hEl
        exact hBl (by rw [← he]; exact hBlEB)
      have hsDA : SameSide lEB D A :=
        sameSide_of_onRay_vertex hElEB hDoffEB (onRay_of_btw_mid hEAD) (Ne.symm' hEA)
      have hsCF : SameSide lEB C F :=
        parallel_same_side (h₂.2.1 hElEB hBlEB hClcf hFlcf) hClcf hFlcf
      have hsAF : SameSide lEB F A := by
        have hFD : SameSide lEB F D := sameSide_trans' hElEB hBlEB hEB hsCF.symm hsCD
        exact sameSide_trans' hElEB hBlEB hEB hFD hsDA
      have hrayEFA : OnRay E F A :=
        onRay_of_sameSide hElEB hEl hFl hAl hFoffEB hAoffEB hsAF
      exact (pgram_area_aux hPP hdiv h₂ h₁ hEl hFl hAl hDl hBlbc hClbc hrayEFA
        (Ne.symm' hEA)).symm

end ShearArea

/-! ############################################################################
    # `sec:parallelograms_and_triangles`
    ############################################################################ -/

section TrianglesArea

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P] [EuclidAreaPlane P] [FigurePlane P]

/--
**`thm:triangles_same_base_equal_area`.**

> "Let `ABC` and `DBC` be two triangles such that the lines `AD` and `BC` are parallel.  Then
> `ABC` and `DBC` have the same area."

The line `AD` is the hypothesis line `l`, and `lbc` the line `BC`; the parallelism is `hpar`.
That `ABC` and `DBC` really are triangles is *derived* (their apexes are on `l`, which misses
`lbc`), so it is not a hypothesis.  `A ≠ D` — which the phrase "the line `AD`" presupposes —
turned out not to be needed either (for `A = D` the statement is trivial), so the Lean form is
marginally *stronger* than the printed one.

**Hypotheses beyond the book's:** the decomposition producers `hdiag : DiagonalDivides P`
(for "the diagonal divides the parallelogram into two non-overlapping pieces", the chapter's
GAP-T4 in the proof of `thm:triangles_same_base_equal_area`) and `hdiv : FlankDivides P` (inherited from
`prop:parallelograms_same_base_equal_area`).

The proof is the book's: erect the parallelograms `EBCA` and `DBCF` (the two Playfair
applications, with the book's `% ADDED-T4` meeting argument), apply the shear invariance, and
halve with `lem:doubling_cancellation`.
-/
theorem triangles_same_base_equal_area (hPP : ParallelPostulate P)
    (hdiag : DiagonalDivides P) (hdiv : FlankDivides P)
    {A B C D : P} {l lbc : Line P}
    (hAl : On A l) (hDl : On D l)
    (hBC : B ≠ C) (hBlbc : On B lbc) (hClbc : On C lbc)
    (hpar : Parallel l lbc) :
    triArea A B C = triArea D B C := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  have hAbc : ¬ On A lbc := fun hx => hpar.2 ⟨A, hAl, hx⟩
  have hDbc : ¬ On D lbc := fun hx => hpar.2 ⟨D, hDl, hx⟩
  have hBl : ¬ On B l := fun hx => hpar.2 ⟨B, hx, hBlbc⟩
  have hCl : ¬ On C l := fun hx => hpar.2 ⟨C, hx, hClbc⟩
  have hAB : A ≠ B := fun he => hAbc (he ▸ hBlbc)
  have hAC : A ≠ C := fun he => hAbc (he ▸ hClbc)
  have hDB : D ≠ B := fun he => hDbc (he ▸ hBlbc)
  have hDC : D ≠ C := fun he => hDbc (he ▸ hClbc)
  obtain ⟨lac, ⟨hAlac, hClac⟩, -⟩ := EuclidPlane.line_through_two_points hAC
  obtain ⟨lbd, ⟨hBlbd, hDlbd⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hDB)
  -- the parallel to `AC` through `B` meets `l`, at `E`
  have hBlac : ¬ On B lac := by
    intro hx
    have he : lac = lbc := line_unique hBC hx hClac hBlbc hClbc
    exact hAbc (by rw [← he]; exact hAlac)
  obtain ⟨p, hBp, hplac⟩ := playfair_parallel_postulate_existence hBlac  -- FIX-L23-F2: narrowed signature
  have hpl : p ≠ l := fun he => hBl (he ▸ hBp)
  have hnpl : ¬ Parallel p l := by
    intro hpp
    have hlac : l ≠ lac := fun he => hCl (he ▸ hClac)
    exact (parallel_transitive hPP hρ hBp hpp.symm hplac hlac).2 ⟨A, hAl, hAlac⟩
  obtain ⟨E, ⟨hEp, hEl⟩, -⟩ := two_lines_meet_in_one_point hpl hnpl
  have hEA : E ≠ A := by
    intro he
    exact hplac.2 ⟨A, he ▸ hEp, hAlac⟩
  have hEB : E ≠ B := fun he => hBl (he ▸ hEl)
  have hEC : E ≠ C := fun he => hCl (he ▸ hEl)
  have hpgram₁ : Parallelogram E B C A :=
    parallelogram_intro hEB hEC hEA hBC (Ne.symm' hAB) (Ne.symm' hAC)
      hEp hBp hClac hAlac hEl hAl hBlbc hClbc hplac hpar
  -- the parallel to `BD` through `C` meets `l`, at `F`
  have hClbd : ¬ On C lbd := by
    intro hx
    have he : lbd = lbc := line_unique hBC hBlbd hx hBlbc hClbc
    exact hDbc (by rw [← he]; exact hDlbd)
  obtain ⟨q, hCq, hqlbd⟩ :=
    playfair_parallel_postulate_existence hClbd  -- FIX-L23-F2: narrowed signature
  have hql : q ≠ l := fun he => hCl (he ▸ hCq)
  have hnql : ¬ Parallel q l := by
    intro hpp
    have hlbd : l ≠ lbd := fun he => hBl (he ▸ hBlbd)
    exact (parallel_transitive hPP hρ hCq hpp.symm hqlbd hlbd).2 ⟨D, hDl, hDlbd⟩
  obtain ⟨F, ⟨hFq, hFl⟩, -⟩ := two_lines_meet_in_one_point hql hnql
  have hFD : F ≠ D := fun he => hqlbd.2 ⟨D, he ▸ hFq, hDlbd⟩
  have hFB : F ≠ B := fun he => hBl (he ▸ hFl)
  have hFC : F ≠ C := fun he => hCl (he ▸ hFl)
  have hpgram₂ : Parallelogram D B C F :=
    parallelogram_intro hDB hDC (Ne.symm' hFD) hBC (Ne.symm' hFB) (Ne.symm' hFC)
      hDlbd hBlbd hCq hFq hDl hFl hBlbc hClbc hqlbd.symm hpar
  -- shear invariance, then halving
  have hshear := parallelograms_same_base_equal_area hPP hdiv hpgram₁ hpgram₂
    hEl hAl hDl hFl
  have hs₁ := farea_split_two (hdiag hpgram₁).1
  have c₁ := (parallelogram_diagonal hPP hpgram₁).2.2.2.2.1
  have hf₁ : FigurePlane.farea ([E, B, A] : Fig P) = FigurePlane.farea ([C, A, B] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle c₁.1 c₁.2.2.1 c₁.2.1)
  have hs₂ := farea_split_two (hdiag hpgram₂).2
  have c₂ := (parallelogram_diagonal hPP hpgram₂).2.2.2.2.2
  have hf₂ : FigurePlane.farea ([D, B, C] : Fig P) = FigurePlane.farea ([C, F, D] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle c₂.1 c₂.2.2.1 c₂.2.1)
  rw [hf₁] at hs₁
  rw [← hf₂] at hs₂
  have h2 : FigurePlane.farea ([C, A, B] : Fig P) + FigurePlane.farea ([C, A, B] : Fig P)
      = FigurePlane.farea ([D, B, C] : Fig P) + FigurePlane.farea ([D, B, C] : Fig P) :=
    hs₁.trans (hshear.trans hs₂.symm)
  have h3 : triArea C A B = triArea D B C := by
    rw [← FigurePlane.farea_triangle, ← FigurePlane.farea_triangle]
    exact double_cancel h2
  rw [← EuclidAreaPlane.triArea_rotate C A B]
  exact h3

/--
**`prop:parallelogram_double_triangle`.**

> "Let `ABC` be a triangle and `FBCD` a parallelogram such that `A` lies on the line `DF`.
> Then the area of `FBCD` is twice the area of `ABC`."

`2 · area(ABC)` is (M6) repetition: `triArea A B C + triArea A B C`.  That `ABC` is a triangle
is derived from `A` lying on `DF ∥ BC` and is not a hypothesis.

**Hypotheses beyond the book's:** the producers `hdiag`, `hdiv` (see the file header).

PROVED including the case `A = D`, which the original leaves open in a footnote
(`rem:parallelogram_double_open_case`): as the book's chosen repair prescribes, that case uses
the *other* diagonal `CF`, and `REPORT-T4.md` §2 verified the repair step by step — the
formalization follows it exactly.
-/
theorem parallelogram_double_triangle (hPP : ParallelPostulate P)
    (hdiag : DiagonalDivides P) (hdiv : FlankDivides P)
    {A B C D F : P} {ldf : Line P}
    (h : Parallelogram F B C D) (hFldf : On F ldf) (hDldf : On D ldf) (hAldf : On A ldf) :
    FigurePlane.farea ([F, B, C, D] : Fig P) = triArea A B C + triArea A B C := by
  obtain ⟨lbc, ⟨hBlbc, hClbc⟩, -⟩ := EuclidPlane.line_through_two_points h.ne₂₃
  have hpar : Parallel ldf lbc := h.2.2 hFldf hDldf hBlbc hClbc
  by_cases hAD : A = D
  · -- the open case of the original: use the diagonal `CF`
    subst hAD
    have hs := farea_split_two (hdiag h).2
    have c := (parallelogram_diagonal hPP h).2.2.2.2.2
    have hf : FigurePlane.farea ([F, B, C] : Fig P) = FigurePlane.farea ([C, A, F] : Fig P) :=
      FigurePlane.farea_congr (figCongruent_triangle c.1 c.2.2.1 c.2.1)
    rw [← hf] at hs
    rw [← hs, FigurePlane.farea_triangle]
    have hFA : triArea F B C = triArea A B C :=
      triangles_same_base_equal_area hPP hdiag hdiv hFldf hDldf h.ne₂₃
        hBlbc hClbc hpar
    rw [hFA]
  · -- the book's main case, diagonal `BD`
    have hs := farea_split_two (hdiag h).1
    have c := (parallelogram_diagonal hPP h).2.2.2.2.1
    have hf : FigurePlane.farea ([F, B, D] : Fig P) = FigurePlane.farea ([C, D, B] : Fig P) :=
      FigurePlane.farea_congr (figCongruent_triangle c.1 c.2.2.1 c.2.1)
    rw [hf] at hs
    rw [← hs, FigurePlane.farea_triangle]
    have h1 : triArea C D B = triArea D B C := EuclidAreaPlane.triArea_rotate C D B
    have h2 : triArea D B C = triArea A B C :=
      triangles_same_base_equal_area hPP hdiag hdiv
        hDldf hAldf h.ne₂₃ hBlbc hClbc hpar
    rw [h1, h2]

end TrianglesArea

/-! ############################################################################
    # `sec:squares` — `thm:square_construction`, `def:square_area_notation`,
    #                 `lem:square_area_monotone`
    ############################################################################ -/

section Squares

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/-- AUXILIARY (no label).  **Completing a right corner to a square**: two perpendicular
segments of equal length at `A` extend to a square `ABCD`.  This is the core of the book's
construction in `thm:square_construction` (from "Let `q` be the parallel …" onward), factored
out because `lem:square_area_monotone` runs the same completion on the corner `P P' P''` and
needs the fourth vertex to be exactly the laid-off point `P''`. -/
theorem square_completion (hPP : ParallelPostulate P) {A B D : P}
    (hncol : ¬ Collinear B A D) (hr : IsRight B A D) (hlen : dist A B = dist A D) :
    ∃ C : P, Square A B C D := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨hBA, hAD, hBD⟩ := ne_of_not_collinear hncol
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hBA)
  obtain ⟨lad, ⟨hAlad, hDlad⟩, -⟩ := EuclidPlane.line_through_two_points hAD
  have hBlad : ¬ On B lad := fun hx => hncol ⟨lad, hx, hAlad, hDlad⟩
  have hDlab : ¬ On D lab := fun hx => hncol ⟨lab, hBlab, hAlab, hx⟩
  obtain ⟨q, hBq, hqlad⟩ := playfair_parallel_postulate_existence hBlad  -- FIX-L23-F2: narrowed signature
  obtain ⟨r, hDr, hrlab⟩ :=
    playfair_parallel_postulate_existence hDlab  -- FIX-L23-F2: narrowed signature
  -- `q` and `r` meet (the book's `% ADDED-T4` argument)
  have hqr : q ≠ r := fun he => hrlab.2 ⟨B, he ▸ hBq, hBlab⟩
  have hnqr : ¬ Parallel q r := by
    intro hpp
    have hrlad : lad ≠ r := fun he => hrlab.2 ⟨A, by rw [← he]; exact hAlad, hAlab⟩
    have h₁ : Parallel lad r := parallel_transitive hPP hρ hBq hqlad.symm hpp hrlad
    have h₂ : lad ≠ lab := fun he => hDlab (he ▸ hDlad)
    exact (parallel_transitive hPP hρ hDr h₁ hrlab h₂).2 ⟨A, hAlad, hAlab⟩
  obtain ⟨C, ⟨hCq, hCr⟩, -⟩ := two_lines_meet_in_one_point hqr hnqr
  have hCA : C ≠ A := fun he => hqlad.2 ⟨A, he ▸ hCq, hAlad⟩
  have hCB : C ≠ B := fun he => hrlab.2 ⟨B, he ▸ hCr, hBlab⟩
  have hCD : C ≠ D := fun he => hqlad.2 ⟨D, he ▸ hCq, hDlad⟩
  have hpgram : Parallelogram A B C D :=
    parallelogram_intro (Ne.symm' hBA) (Ne.symm' hCA) hAD (Ne.symm' hCB) hBD hCD
      hAlab hBlab hCr hDr hAlad hDlad hBq hCq hrlab.symm hqlad.symm
  have pd := parallelogram_diagonal hPP hpgram
  -- all four sides equal
  have hside₁ : dist A B = dist B C := hlen.trans pd.2.1.symm
  have hside₂ : dist B C = dist C D := pd.2.1.trans (hlen.symm.trans pd.1)
  have hside₃ : dist C D = dist D A := by
    rw [NeutralPlane.dist_comm D A]
    exact pd.1.symm.trans hlen
  -- all four angles right
  have hρBAD : angle B A D = ρ := right_value_unique (rightValue_angle hr) hρ
  have hDAB : IsRight D A B := isRight_of_angle_eq hρ (fun hc => hncol hc.reverse)
    (by rw [NeutralPlane.angle_symm D A B]; exact hρBAD)
  have hClab : ¬ On C lab := fun hx => hrlab.2 ⟨C, hCr, hx⟩
  have hncolABC : ¬ Collinear A B C := fun ⟨n, hAn, hBn, hCn⟩ =>
    hClab (on_of_on_line_of_ne (Ne.symm' hBA) hAlab hBlab hAn hBn hCn)
  have hsum₁ : angle D A B + angle C B A = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hqlad.symm hAlad hAlab hBq hBlab
      (Ne.symm' hBA) hDlad hCq (parallel_same_side hrlab.symm hDr hCr)
  have hABC : angle A B C = ρ := by
    rw [NeutralPlane.angle_symm D A B, hρBAD] at hsum₁
    rw [NeutralPlane.angle_symm A B C]
    exact Magnitude.add_left_cancel hsum₁
  have hrABC : IsRight A B C := isRight_of_angle_eq hρ hncolABC hABC
  have hDq : ¬ On D q := fun hx => hqlad.2 ⟨D, hx, hDlad⟩
  have hncolBCD : ¬ Collinear B C D := fun ⟨n, hBn, hCn, hDn⟩ =>
    hDq (on_of_on_line_of_ne (Ne.symm' hCB) hBq hCq hBn hCn hDn)
  have hsum₂ : angle A B C + angle D C B = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hrlab.symm hBlab hBq hCr hCq
      (Ne.symm' hCB) hAlab hDr (parallel_same_side hqlad hAlad hDlad)
  have hBCD : angle B C D = ρ := by
    rw [hABC] at hsum₂
    rw [NeutralPlane.angle_symm B C D]
    exact Magnitude.add_left_cancel hsum₂
  have hrBCD : IsRight B C D := isRight_of_angle_eq hρ hncolBCD hBCD
  have hAr : ¬ On A r := fun hx => hrlab.2 ⟨A, hx, hAlab⟩
  have hncolCDA : ¬ Collinear C D A := fun ⟨n, hCn, hDn, hAn⟩ =>
    hAr (on_of_on_line_of_ne hCD hCr hDr hCn hDn hAn)
  have hsum₃ : angle A D C + angle B C D = ρ + ρ :=
    interior_angles_sum_of_parallel hPP hρ hqlad.symm hDlad hDr hCq hCr
      (Ne.symm' hCD) hAlad hBq (parallel_same_side hrlab hAlab hBlab)
  have hADC : angle A D C = ρ := by
    rw [hBCD] at hsum₃
    exact Magnitude.add_right_cancel hsum₃
  have hrCDA : IsRight C D A := isRight_of_angle_eq hρ hncolCDA
    (by rw [NeutralPlane.angle_symm C D A]; exact hADC)
  exact ⟨C, hpgram, ⟨hside₁, hside₂, hside₃⟩, hDAB, hrABC, hrBCD, hrCDA⟩

/-- AUXILIARY (no label).  **The side-controlled square construction** — a square over `AB`
erected on the side of the line `AB` *away* from a given reference point `W`.  This is
ledger item **A-16** (`REPORT-T4.md`): `thm:square_construction` alone does not determine the
side, and the Pythagoras proof needs the three squares *outward*.  The side condition is
discharged here once, from plane separation, so the Pythagoras proof can simply ask for it —
no assumption is added. -/
theorem square_on_far_side (hPP : ParallelPostulate P) {A B W : P} {lab : Line P}
    (hAB : A ≠ B) (hAlab : On A lab) (hBlab : On B lab) (hW : ¬ On W lab) :
    ∃ C D : P, Square A B C D ∧ Sep lab C W ∧ Sep lab D W := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨U, hsideWU, hrU⟩ := exists_right_angle_point hBlab hAlab (Ne.symm' hAB) hW
  have hUlab : ¬ On U lab := hsideWU.2.1
  have hUA : U ≠ A := fun he => hUlab (he ▸ hAlab)
  obtain ⟨U', hU'⟩ := NeutralPlane.btw_extend hUA
  have hncolUAB : ¬ Collinear U A B := fun ⟨n, hUn, hAn, hBn⟩ =>
    hUlab (on_of_on_line_of_ne hAB hAlab hBlab hAn hBn hUn)
  have hρBAU : angle B A U = ρ := right_value_unique (rightValue_angle hrU) hρ
  have hadj : angle U A B + angle B A U' = ρ + ρ :=
    adjacent_angles_two_right hρ hU' hncolUAB
  have hBAU' : angle B A U' = ρ := by
    rw [NeutralPlane.angle_symm U A B, hρBAU] at hadj
    exact Magnitude.add_left_cancel hadj
  have hAU' : A ≠ U' := ne₂₃_of_btw hU'
  have hU'lab : ¬ On U' lab := by
    intro hx
    obtain ⟨n, hUn, hAn, hU'n⟩ := NeutralPlane.btw_collinear hU'
    exact hUlab (on_of_on_line_of_ne hAU' hAlab hx hAn hU'n hUn)
  obtain ⟨lau, ⟨hAlau, hU'lau⟩, -⟩ := EuclidPlane.line_through_two_points hAU'
  obtain ⟨D, ⟨hDray, hDdist⟩, -⟩ :=
    OrderedPlane.segment_construction (dist A B) hAU' (dist_ne_zero hAB)
  have hDA : D ≠ A := by
    intro he
    rw [he, dist_self] at hDdist
    exact (dist_ne_zero hAB) hDdist.symm
  have hDlab : ¬ On D lab := by
    intro hx
    have hDlau : On D lau := on_line_of_onRay hAlau hU'lau hDray
    have he : lab = lau := line_unique hDA hx hAlab hDlau hAlau
    exact hU'lab (by rw [he]; exact hU'lau)
  have hBAD : angle B A D = ρ := by
    rw [angle_of_ray hDray hDA]
    exact hBAU'
  have hncolBAD : ¬ Collinear B A D := fun ⟨n, hBn, hAn, hDn⟩ =>
    hDlab (on_of_on_line_of_ne (Ne.symm' hAB) hBlab hAlab hBn hAn hDn)
  have hrBAD : IsRight B A D := isRight_of_angle_eq hρ hncolBAD hBAD
  obtain ⟨C, hsq⟩ := square_completion hPP hncolBAD hrBAD hDdist.symm
  -- the side conditions
  have hsepWU' : Sep lab W U' :=
    sep_of_sameSide_sep hAlab hBlab hAB hsideWU.symm ⟨A, hAlab, hU'⟩ hU'lab
  have hsDU' : SameSide lab U' D := sameSide_of_onRay_vertex hAlab hU'lab hDray hDA
  have hsepDW : Sep lab D W :=
    sep_of_sameSide_sep hAlab hBlab hAB hsDU' hsepWU'.symm hW
  have hsCD : SameSide lab C D := by
    obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points hsq.1.ne₃₄
    exact parallel_same_side (hsq.1.2.1 hAlab hBlab hClcd hDlcd) hClcd hDlcd
  have hsepCW : Sep lab C W :=
    sep_of_sameSide_sep hAlab hBlab hAB hsCD.symm hsepDW hW
  exact ⟨C, D, hsq, hsepCW, hsepDW⟩

/--
**`thm:square_construction`, first half.**

> "Over every given segment `AB` a square `ABCD` can be constructed."

PROVED, by the book's construction (`prop:perpendicular_through_point` + laying off `|AB|` +
the two Playfair parallels + `thm:parallelogram_diagonal` + the interior-angle argument for
the four right angles, including the plane-separation appeal the final audit marked inside the
proof of `thm:square_construction`, which is discharged by `parallel_same_side`).  The
laying-off is `OrderedPlane.segment_construction` — the chapter's `GAP-T4` in the same proof
("no axiom guarantees that a circle meets a line") is thereby consumed as segment transfer, not
as circle–line continuity.  The second half — the area of a square depends on the side length
alone — is `square_area_unique` below; the two declarations together carry the label.

**DISCLOSED NARROWING.**  `hAB : A ≠ B`.  FIX-L23-F6: the printed statement is "over **every
given segment** `AB`", and `def:segment` in `01-axioms.tex` *explicitly permits* the degenerate
segment `A = B`, so the printed statement is literally false at `A = B`: `Square A B C D`
requires four pairwise-distinct vertices (`Parallelogram.ne₁₂` and friends), and no square has
a vertex repeated.  The narrowing is therefore **forced**, not a convenience, and it is the
same degenerate case `square_area_monotone` flags.  Every consumer in this file has `A ≠ B` to
hand, so nothing downstream is weakened by it.
-/
theorem square_construction (hPP : ParallelPostulate P) {A B : P} (hAB : A ≠ B) :
    ∃ C D : P, Square A B C D := by
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points hAB
  obtain ⟨W, hW⟩ := exists_off_line lab
  obtain ⟨C, D, hsq, -, -⟩ := square_on_far_side hPP hAB hAlab hBlab hW
  exact ⟨C, D, hsq⟩

variable [EuclidAreaPlane P] [FigurePlane P]

omit [ContinuityPlane P] in
/--
**`thm:square_construction`, second half.**

> "The area of a square depends only on its side length `|AB|`."

Two squares with equal sides have equal `farea`.  PROVED by the book's argument: each square
is halved by a diagonal (`thm:parallelogram_diagonal` + (A2) via the producer `hdiag`), the
half-triangles are congruent across the two squares by SAS and `ax:right_angles_equal`, and
(A1) — `FigurePlane.farea_congr` — transfers the area.  Both diagonal halves are compared, so
no rotation invariance of `farea` is needed.

**Hypothesis beyond the book's:** `hdiag : DiagonalDivides P` (file header).
-/
theorem square_area_unique (hdiag : DiagonalDivides P)
    {A B C D E F G H : P} (h₁ : Square A B C D) (h₂ : Square E F G H)
    (hlen : dist A B = dist E F) :
    FigurePlane.farea ([A, B, C, D] : Fig P) = FigurePlane.farea ([E, F, G, H] : Fig P) := by
  have hs₁ := farea_split_two (hdiag h₁.1).2
  have hs₂ := farea_split_two (hdiag h₂.1).2
  have hBC_FG : dist B C = dist F G := by
    rw [← h₁.2.1.1, ← h₂.2.1.1]
    exact hlen
  have hang : angle A B C = angle E F G :=
    EuclidPlane.right_angles_equal h₁.2.2.2.1 h₂.2.2.2.1
  obtain ⟨lab, ⟨hAlab, hBlab⟩, -⟩ := EuclidPlane.line_through_two_points h₁.1.ne₁₂
  obtain ⟨lef, ⟨hElef, hFlef⟩, -⟩ := EuclidPlane.line_through_two_points h₂.1.ne₁₂
  have hT₁ : Triangle A B C := fun ⟨n, hAn, hBn, hCn⟩ =>
    (h₁.1.off_side hAlab hBlab).1 (on_of_on_line_of_ne h₁.1.ne₁₂ hAlab hBlab hAn hBn hCn)
  have hT₂ : Triangle E F G := fun ⟨n, hEn, hFn, hGn⟩ =>
    (h₂.1.off_side hElef hFlef).1 (on_of_on_line_of_ne h₂.1.ne₁₂ hElef hFlef hEn hFn hGn)
  obtain ⟨hAC_EG, -, -⟩ := sas_congruence hT₁ hT₂ hlen hBC_FG hang
  have hf₁ : FigurePlane.farea ([A, B, C] : Fig P) = FigurePlane.farea ([E, F, G] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle hlen hAC_EG hBC_FG)
  have hCD_GH : dist C D = dist G H := by
    rw [← h₁.2.1.2.1, ← h₂.2.1.2.1]
    exact hBC_FG
  have hDA_HE : dist D A = dist H E := by
    rw [← h₁.2.1.2.2, ← h₂.2.1.2.2]
    exact hCD_GH
  have hang₂ : angle C D A = angle G H E :=
    EuclidPlane.right_angles_equal h₁.2.2.2.2.2 h₂.2.2.2.2.2
  obtain ⟨lcd, ⟨hClcd, hDlcd⟩, -⟩ := EuclidPlane.line_through_two_points h₁.1.ne₃₄
  obtain ⟨lgh, ⟨hGlgh, hHlgh⟩, -⟩ := EuclidPlane.line_through_two_points h₂.1.ne₃₄
  have hT₃ : Triangle C D A := fun ⟨n, hCn, hDn, hAn⟩ =>
    (h₁.1.rev.off_side hDlcd hClcd).2
      (on_of_on_line_of_ne h₁.1.ne₃₄ hClcd hDlcd hCn hDn hAn)
  have hT₄ : Triangle G H E := fun ⟨n, hGn, hHn, hEn⟩ =>
    (h₂.1.rev.off_side hHlgh hGlgh).2
      (on_of_on_line_of_ne h₂.1.ne₃₄ hGlgh hHlgh hGn hHn hEn)
  obtain ⟨hCA_GE, -, -⟩ := sas_congruence hT₃ hT₄ hCD_GH hDA_HE hang₂
  have hf₂ : FigurePlane.farea ([C, D, A] : Fig P) = FigurePlane.farea ([G, H, E] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle hCD_GH hCA_GE hDA_HE)
  rw [← hs₁, ← hs₂, hf₁, hf₂]

open Classical in
/--
**`def:square_area_notation`.**

> "The area of a square of side length `|AB|` is denoted `⟨AB⟩²`."

`sqAreaOf s` is the area of *a chosen* square of side `s` (`Classical.choose`), and `0` when
no square of side `s` exists (only `s = 0`, see `sqAreaOf_zero`).  `farea_square` below shows
the choice does not matter — which is `thm:square_construction`'s second half, exactly the
result the book itself says "makes `def:square_area_notation` legitimate".

**DISCLOSED DEVIATION.**  (FIX-L23-F11: was the non-standard token `**DISCLOSED.**`.)
The primitive `EuclidAreaPlane.sqArea` of `Axioms.lean` was *not* used: it had
no defining axiom — nothing in the base connected it to the area of any figure — so no theorem
about it was provable.  The notation is *defined* here instead, from `farea` and the
construction theorem, which is faithfully the book's own account of what `⟨AB⟩²` means.  The
vestigial primitive was reported in `REPORT-L3.md`, and has since been **deleted**
(FIX-FINAL-1: zero consumers anywhere in the project) rather than kept dead — this doc-comment
is unaffected either way, since `sqAreaOf` never went through it.
-/
noncomputable def sqAreaOf (s : Len P) : Area P :=
  if h : ∃ F : Fig P, ∃ A B C D : P, F = [A, B, C, D] ∧ Square A B C D ∧ dist A B = s then
    FigurePlane.farea (Classical.choose h)
  else 0

omit [ContinuityPlane P] in
/-- AUXILIARY (no label).  The characterizing property of `def:square_area_notation`: any
square of side `s` has area `sqAreaOf s`. -/
theorem farea_square (hdiag : DiagonalDivides P)
    {A B C D : P} (hsq : Square A B C D) :
    FigurePlane.farea ([A, B, C, D] : Fig P) = sqAreaOf (dist A B) := by
  have hex : ∃ F : Fig P, ∃ A' B' C' D' : P, F = [A', B', C', D'] ∧ Square A' B' C' D' ∧
      dist A' B' = dist A B := ⟨[A, B, C, D], A, B, C, D, rfl, hsq, rfl⟩
  unfold sqAreaOf
  rw [dif_pos hex]
  obtain ⟨A', B', C', D', hFeq, hsq', hlen'⟩ := Classical.choose_spec hex
  rw [hFeq]
  exact square_area_unique hdiag hsq hsq' hlen'.symm

omit [OrderedPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  There is no square of side `0`, so the notation defaults to the
zero magnitude there. -/
theorem sqAreaOf_zero : sqAreaOf (0 : Len P) = 0 := by
  unfold sqAreaOf
  rw [dif_neg]
  rintro ⟨F, A, B, C, D, -, hsq, hlen⟩
  exact hsq.1.ne₁₂ ((NeutralPlane.dist_eq_zero_iff A B).mp hlen)

/-- AUXILIARY (no label).  A square of a nonzero side has nonzero area — **modulo the
positivity assumption** `NondegenerateAreas` (file header), without which this is false. -/
theorem sqAreaOf_ne_zero (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hpos : NondegenerateAreas P) {t : Len P} (ht : t ≠ 0) : sqAreaOf (P := P) t ≠ 0 := by
  obtain ⟨A₀, B₀, hne⟩ := exists_two_distinct_points (P := P)
  obtain ⟨Q, hQray, hQdist⟩ := exists_point_at_distance hne ht
  have hA₀Q : A₀ ≠ Q := by
    intro he
    rw [he, dist_self] at hQdist
    exact ht hQdist.symm
  obtain ⟨R, S, hbig⟩ := square_construction hPP hA₀Q
  have hfs := farea_split_two (hdiag hbig.1).1
  obtain ⟨lq, ⟨hA₀lq, hQlq⟩, -⟩ := EuclidPlane.line_through_two_points hA₀Q
  have hSoff : ¬ On S lq := (hbig.1.off_side hA₀lq hQlq).2
  have hnc : ¬ Collinear A₀ Q S := fun ⟨n, h1, h2, h3⟩ =>
    hSoff (on_of_on_line_of_ne hA₀Q hA₀lq hQlq h1 h2 h3)
  have ht₁ : FigurePlane.farea ([A₀, Q, S] : Fig P) ≠ 0 := by
    rw [FigurePlane.farea_triangle]
    exact hpos hnc
  have hbigne : FigurePlane.farea ([A₀, Q, R, S] : Fig P) ≠ 0 := by
    rw [← hfs]
    exact add_ne_zero_left ht₁
  rw [← hQdist, ← farea_square hdiag hbig]
  exact hbigne

/--
**`lem:square_area_monotone` (Squares grow with their sides; not in the original), first
clause.**

> "Let `AB` and `CD` be segments.  If `|AB| < |CD|` then `⟨AB⟩² < ⟨CD⟩²`."

Stated over the length magnitudes `s = |AB|`, `t = |CD|` — `not:basic_notation` makes `|AB|`
and "the segment `AB`" interchangeable, and the degenerate segment (`s = 0`, permitted by
`def:segment`) is covered via `sqAreaOf_zero` instead of being excluded.

**Hypotheses beyond the book's:** `hdiag` and `hcorner` (the (A2) producers, file header) and
— decisively — `hpos : NondegenerateAreas P`.  **Without `hpos` this lemma is FALSE on the
axiom base**: the all-zero interpretation of `farea`/`triArea` satisfies every area axiom and
makes all `sqAreaOf` values equal.  The book's own proof step "the area of the remaining,
non-empty part" (feeding (M5′), "a magnitude is greater than any part of it") is exactly this
assumption; the base provides it for angles (`OrderedPlane.angle_ne_zero`) but not for areas.
See `REPORT-L3.md` §9, and — FIX-L23-F9 — `rem:pythagoras_area_inventory`, the chapter's own
inventory of the area facts `thm:pythagoras` consumes, whose item (P4) names (M5′) *"a magnitude
is greater than any part of it"* as the step **this lemma** uses and on which the second half of
`thm:pythagoras` depends.  `hpos` is the assumption that turns (M5′) into a statement about
areas at all.
-/
theorem square_area_monotone (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hcorner : CornerSquareDivides P) (hpos : NondegenerateAreas P)
    {s t : Len P} (hst : s < t) : sqAreaOf (P := P) s < sqAreaOf t := by
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    by_cases hs : s = (0 : Len P)
    · subst hs
      exact Magnitude.lt_irrefl _ hst
    · exact Magnitude.lt_irrefl _ (Magnitude.lt_trans (Magnitude.zero_lt s hs) hst)
  obtain ⟨A₀, B₀, hne⟩ := exists_two_distinct_points (P := P)
  obtain ⟨Q, hQray, hQdist⟩ := exists_point_at_distance hne ht
  have hOQ : A₀ ≠ Q := by
    intro he
    rw [he, dist_self] at hQdist
    exact ht hQdist.symm
  obtain ⟨R, S, hbig⟩ := square_construction hPP hOQ
  by_cases hs0 : s = (0 : Len P)
  · subst hs0
    rw [sqAreaOf_zero]
    exact Magnitude.zero_lt _ (sqAreaOf_ne_zero hPP hdiag hpos ht)
  -- lay off `s` inside the sides `A₀Q` and `A₀S`
  have hslt : s < dist A₀ Q := by rw [hQdist]; exact hst
  obtain ⟨U, hUb, hUdist⟩ := exists_btw_of_dist_lt hOQ hs0 hslt
  have hOS : A₀ ≠ S := hbig.1.ne₁₄
  have hOSdist : dist A₀ S = t := by
    rw [NeutralPlane.dist_comm A₀ S, ← hbig.2.1.2.2, ← hbig.2.1.2.1, ← hbig.2.1.1]
    exact hQdist
  obtain ⟨V, hVb, hVdist⟩ := exists_btw_of_dist_lt hOS hs0 (by rw [hOSdist]; exact hst)
  -- the corner square `A₀ U T V`
  obtain ⟨lq, ⟨hOlq, hQlq⟩, -⟩ := EuclidPlane.line_through_two_points hOQ
  obtain ⟨ls, ⟨hOls, hSls⟩, -⟩ := EuclidPlane.line_through_two_points hOS
  have hUlq : On U lq := on₂_of_btw hUb hOlq hQlq
  have hVls : On V ls := on₂_of_btw hVb hOls hSls
  have hUO : U ≠ A₀ := Ne.symm' (ne₁₂_of_btw hUb)
  have hVO : V ≠ A₀ := Ne.symm' (ne₁₂_of_btw hVb)
  have hSlq : ¬ On S lq := (hbig.1.off_side hOlq hQlq).2
  have hncolUOV : ¬ Collinear U A₀ V := by
    rintro ⟨n, hUn, hOn, hVn⟩
    have hVlq : On V lq := on_of_on_line_of_ne hUO hUlq hOlq hUn hOn hVn
    have he : lq = ls := line_unique hVO hVlq hOlq hVls hOls
    exact hSlq (by rw [he]; exact hSls)
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  have hρcorner : angle S A₀ Q = ρ := right_value_unique (rightValue_angle hbig.2.2.1) hρ
  have hUOV : angle U A₀ V = ρ := by
    rw [angle_of_ray_left (onRay_of_btw_mid hUb) hUO,
      angle_of_ray (onRay_of_btw_mid hVb) hVO, NeutralPlane.angle_symm Q A₀ S]
    exact hρcorner
  have hrUOV : IsRight U A₀ V := isRight_of_angle_eq hρ hncolUOV hUOV
  obtain ⟨T, hsmall⟩ := square_completion hPP hncolUOV hrUOV (hUdist.trans hVdist.symm)
  -- the corner decomposition, and the positivity of the remainder
  have h5 := FigurePlane.farea_divides (hcorner hsmall hbig hUb hVb)
  simp only [List.map, List.foldr] at h5
  rw [Magnitude.add_zero] at h5
  obtain ⟨lTV, ⟨hTlTV, hVlTV⟩, -⟩ := EuclidPlane.line_through_two_points hsmall.1.ne₃₄
  obtain ⟨lUT, ⟨hUlUT, hTlUT⟩, -⟩ := EuclidPlane.line_through_two_points hsmall.1.ne₂₃
  obtain ⟨lQR, ⟨hQlQR, hRlQR⟩, -⟩ := EuclidPlane.line_through_two_points hbig.1.ne₂₃
  obtain ⟨lRS, ⟨hRlRS, hSlRS⟩, -⟩ := EuclidPlane.line_through_two_points hbig.1.ne₃₄
  have hTlq : ¬ On T lq := fun hx =>
    (hsmall.1.2.1 hOlq hUlq hTlTV hVlTV).2 ⟨T, hx, hTlTV⟩
  have hUQ : U ≠ Q := ne₂₃_of_btw hUb
  have hnc₁ : ¬ Collinear T U Q := by
    rintro ⟨n, hTn, hUn, hQn⟩
    exact hTlq (on_of_on_line_of_ne hUQ hUlq hQlq hUn hQn hTn)
  have ht₁ : FigurePlane.farea ([T, U, Q] : Fig P) ≠ 0 := by
    rw [FigurePlane.farea_triangle]
    exact hpos hnc₁
  have hrest : FigurePlane.farea ([T, U, Q] : Fig P) +
      (FigurePlane.farea ([T, Q, R] : Fig P) +
        (FigurePlane.farea ([T, R, S] : Fig P) + FigurePlane.farea ([T, S, V] : Fig P))) ≠ 0 :=
    add_ne_zero_left ht₁
  have hlt : FigurePlane.farea ([A₀, U, T, V] : Fig P)
      < FigurePlane.farea ([A₀, Q, R, S] : Fig P) := by
    rw [← h5]
    exact Magnitude.lt_add_of_ne_zero _ hrest
  rw [← hUdist, ← hQdist, ← farea_square hdiag hsmall, ← farea_square hdiag hbig]
  exact hlt

/--
**`lem:square_area_monotone`, second clause.**

> "Consequently, if `⟨AB⟩² = ⟨CD⟩²` then `|AB| = |CD|`."

By trichotomy from the first clause, exactly as in the book.  This is the fact the second
half of `thm:pythagoras` consumes at the original's bare "Deshalb".
-/
theorem square_area_monotone_eq (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hcorner : CornerSquareDivides P) (hpos : NondegenerateAreas P)
    {s t : Len P} (h : sqAreaOf (P := P) s = sqAreaOf t) : s = t := by
  rcases Magnitude.lt_trichotomy s t with hlt | he | hgt
  · exact absurd h (Magnitude.ne_of_lt (square_area_monotone hPP hdiag hcorner hpos hlt))
  · exact he
  · exact absurd h.symm
      (Magnitude.ne_of_lt (square_area_monotone hPP hdiag hcorner hpos hgt))

end Squares

/-! ############################################################################
    # `sec:pythagoras` — `thm:pythagoras`, `eq:pythagorean_identity`
    ############################################################################ -/

section Pythagoras

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

omit [OrderedPlane P] [EuclidPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  Cyclic relabelling of `def:square`. -/
theorem Square.cycle {A B C D : P} (h : Square A B C D) : Square B C D A := by
  obtain ⟨hp, ⟨s₁, s₂, s₃⟩, r₁, r₂, r₃, r₄⟩ := h
  exact ⟨hp.cycle, ⟨s₂, s₃, (s₁.trans (s₂.trans s₃)).symm⟩, r₂, r₃, r₄, r₁⟩

omit [OrderedPlane P] [EuclidPlane P] [ContinuityPlane P] [CongruencePlane P] in
/-- AUXILIARY (no label).  `FigCongruent` for four-vertex figures from the six pairwise
distances (the analogue of `figCongruent_triangle`). -/
theorem figCongruent_quad {A B C D A' B' C' D' : P}
    (h12 : dist A B = dist A' B') (h13 : dist A C = dist A' C') (h14 : dist A D = dist A' D')
    (h23 : dist B C = dist B' C') (h24 : dist B D = dist B' D')
    (h34 : dist C D = dist C' D') :
    FigCongruent ([A, B, C, D] : Fig P) [A', B', C', D'] := by
  have h21 : dist B A = dist B' A' := by
    rw [NeutralPlane.dist_comm B A, NeutralPlane.dist_comm B' A']; exact h12
  have h31 : dist C A = dist C' A' := by
    rw [NeutralPlane.dist_comm C A, NeutralPlane.dist_comm C' A']; exact h13
  have h41 : dist D A = dist D' A' := by
    rw [NeutralPlane.dist_comm D A, NeutralPlane.dist_comm D' A']; exact h14
  have h32 : dist C B = dist C' B' := by
    rw [NeutralPlane.dist_comm C B, NeutralPlane.dist_comm C' B']; exact h23
  have h42 : dist D B = dist D' B' := by
    rw [NeutralPlane.dist_comm D B, NeutralPlane.dist_comm D' B']; exact h24
  have h43 : dist D C = dist D' C' := by
    rw [NeutralPlane.dist_comm D C, NeutralPlane.dist_comm D' C']; exact h34
  have hAA : dist A A = dist A' A' := by rw [dist_self, dist_self]
  have hBB : dist B B = dist B' B' := by rw [dist_self, dist_self]
  have hCC : dist C C = dist C' C' := by rw [dist_self, dist_self]
  have hDD : dist D D = dist D' D' := by rw [dist_self, dist_self]
  refine ⟨rfl, ?_⟩
  intro p hp q hq
  simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  -- FIX-L23-F12: a bare `simp only []` (beta-normalisation only) stood between the two
  -- `rcases` and the `first` block, fragile against any change to `Fig`/`FigCongruent`.
  -- `exact` beta-reduces on its own, so it is not needed.
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
      | exact hAA | exact h12 | exact h13 | exact h14
      | exact h21 | exact hBB | exact h23 | exact h24
      | exact h31 | exact h32 | exact hCC | exact h34
      | exact h41 | exact h42 | exact h43 | exact hDD

variable [EuclidAreaPlane P] [FigurePlane P]

/-- AUXILIARY (no label).  **The area of a parallelogram does not depend on which of the two
opposite start vertices lists it**: `farea [A,B,C,D] = farea [C,D,A,B]`.  This is an instance
of (A1): the half-turn correspondence `A↔C`, `B↔D` preserves all six pairwise distances
(opposite sides equal, by `thm:parallelogram_diagonal`; the diagonals map to themselves).
Needed because `prop:parallelogram_double_triangle` consumes the square `BAGF` in the listing
`GFBA`. -/
theorem farea_parallelogram_half_turn (hPP : ParallelPostulate P) {A B C D : P}
    (h : Parallelogram A B C D) :
    FigurePlane.farea ([A, B, C, D] : Fig P) = FigurePlane.farea ([C, D, A, B] : Fig P) := by
  have pd := parallelogram_diagonal hPP h
  refine FigurePlane.farea_congr (figCongruent_quad pd.1 (NeutralPlane.dist_comm A C) ?_ ?_
    (NeutralPlane.dist_comm B D) pd.1.symm)
  · rw [NeutralPlane.dist_comm C B]
    exact pd.2.1.symm
  · rw [NeutralPlane.dist_comm D A]
    exact pd.2.1

-- FIX-L23-F11: bound by the section, not shadowed; the two area classes are not used here.
omit [EuclidAreaPlane P] [FigurePlane P] in
/-- AUXILIARY (no label).  **The flank-side lemma, first shape.**  At a vertex `V` of the
triangle, with `P₀` a second point of an auxiliary line `la`, `Z` the apex off `la`, and `W` a
square vertex off `la` on the far side from `Z` (`Sep la W Z`), making a *right* angle
`∠P₀VW` while `∠P₀VZ` is *acute*: then `P₀` and `Z` are on the same side of the line `VW`.

This is the derivation of the chapter's `GAP-T4` marks in `thm:pythagoras` and its proof ("no axiom of
`01-axioms.tex` governs the position of a ray relative to an angle"): four of the eight
plane-separation facts the Pythagoras figure needs are instances of this lemma, and the other
four of `sameSide_of_flank'` below.  Both are **derived** — nothing was assumed. -/
theorem sameSide_of_flank {la lw : Line P} {V P₀ Z W : P} {ρ : Ang P}
    (hρ : RightValue ρ)
    (hVla : On V la) (hP₀la : On P₀ la) (hP₀V : P₀ ≠ V)
    (hZla : ¬ On Z la) (hWla : ¬ On W la)
    (hVlw : On V lw) (hWlw : On W lw)
    (hsepWZ : Sep la W Z)
    (hacute : angle P₀ V Z < ρ) (hrt : angle P₀ V W = ρ) :
    SameSide lw P₀ Z := by
  have hWV : W ≠ V := fun he => hWla (he ▸ hVla)
  have hZV : Z ≠ V := fun he => hZla (he ▸ hVla)
  have hncolP₀VZ : ¬ Collinear P₀ V Z := fun ⟨n, h1, h2, h3⟩ =>
    hZla (on_of_on_line_of_ne hP₀V hP₀la hVla h1 h2 h3)
  have hncolP₀VW : ¬ Collinear P₀ V W := fun ⟨n, h1, h2, h3⟩ =>
    hWla (on_of_on_line_of_ne hP₀V hP₀la hVla h1 h2 h3)
  have hP₀lw : ¬ On P₀ lw := by
    intro hx
    have he : lw = la := line_unique hP₀V hx hVlw hP₀la hVla
    exact hWla (by rw [← he]; exact hWlw)
  have hZlw : ¬ On Z lw := by
    intro hx
    obtain ⟨W₂, hW₂⟩ := NeutralPlane.btw_extend hWV
    rcases half_line hVlw hWlw hx hW₂ hZV with hr | hr
    · have h1 : angle P₀ V Z = angle P₀ V W := angle_of_ray hr hZV
      rw [hrt] at h1
      exact Magnitude.lt_irrefl _ (h1 ▸ hacute)
    · have h1 : angle P₀ V Z = angle P₀ V W₂ := angle_of_ray hr hZV
      have hadj : angle W V P₀ + angle P₀ V W₂ = ρ + ρ :=
        adjacent_angles_two_right hρ hW₂ (fun hc => hncolP₀VW hc.reverse)
      rw [NeutralPlane.angle_symm W V P₀, hrt] at hadj
      have h2 : angle P₀ V W₂ = ρ := Magnitude.add_left_cancel hadj
      rw [h1, h2] at hacute
      exact Magnitude.lt_irrefl _ hacute
  rcases sameSide_or_sep hP₀lw hZlw with hs | hsep
  · exact hs
  exfalso
  obtain ⟨X, hXlw, hXb⟩ := hsep
  have hXla : ¬ On X la := by
    intro hx
    by_cases hXV : X = V
    · subst hXV
      obtain ⟨n, hP₀n, hXn, hZn⟩ := NeutralPlane.btw_collinear hXb
      exact hZla (on_of_on_line_of_ne hP₀V hP₀la hVla hP₀n hXn hZn)
    · have he : lw = la := line_unique hXV hXlw hVlw hx hVla
      exact hWla (by rw [← he]; exact hWlw)
  have hsXZ : SameSide la X Z := sameSide_of_btw_vertex hP₀la hXla hXb
  have hsepXW : Sep la X W :=
    sep_of_sameSide_sep hVla hP₀la (Ne.symm' hP₀V) hsXZ.symm hsepWZ.symm hWla
  obtain ⟨Y, hYla, hYb⟩ := hsepXW
  have hXW : X ≠ W := (NeutralPlane.btw_ne hYb).2.2
  have hYV : Y = V := by
    by_contra hne
    have hYlw : On Y lw := by
      obtain ⟨n, hXn, hYn, hWn⟩ := NeutralPlane.btw_collinear hYb
      exact on_of_on_line_of_ne hXW hXlw hWlw hXn hWn hYn
    have he : lw = la := line_unique hne hYlw hVlw hYla hVla
    exact hWla (by rw [← he]; exact hWlw)
  rw [hYV] at hYb
  have hint : InteriorAngle P₀ V Z X := interiorAngle_of_btw hncolP₀VZ hXb
  have hlt : angle P₀ V X < angle P₀ V Z :=
    angle_lt_of_interior (Ne.symm' hZV) hint
  have hadj : angle W V P₀ + angle P₀ V X = ρ + ρ :=
    adjacent_angles_two_right hρ (NeutralPlane.btw_symm hYb)
      (fun hc => hncolP₀VW hc.reverse)
  rw [NeutralPlane.angle_symm W V P₀, hrt] at hadj
  have h2 : angle P₀ V X = ρ := Magnitude.add_left_cancel hadj
  rw [h2] at hlt
  exact Magnitude.lt_asymm hacute hlt

-- FIX-L23-F11: bound by the section, not shadowed; the two area classes are not used here.
omit [EuclidAreaPlane P] [FigurePlane P] in
/-- AUXILIARY (no label).  **The flank-side lemma, second shape**: with the apex `Z` *on* the
auxiliary line `la` and `P₀` off it, the square vertex `W` (off `la`, separated from `P₀` by
`la`, right angle `∠ZVW`) is on the same side of the line `VP₀` as `Z`. -/
theorem sameSide_of_flank' {la l₀ : Line P} {V P₀ Z W : P} {ρ : Ang P}
    (hρ : RightValue ρ)
    (hVla : On V la) (hZla : On Z la) (hZV : Z ≠ V)
    (hP₀la : ¬ On P₀ la) (hWla : ¬ On W la)
    (hVl₀ : On V l₀) (hP₀l₀ : On P₀ l₀)
    (hsepWP₀ : Sep la W P₀)
    (hacute : angle P₀ V Z < ρ) (hrt : angle Z V W = ρ) :
    SameSide l₀ Z W := by
  have hP₀V : P₀ ≠ V := fun he => hP₀la (he ▸ hVla)
  have hncolZVW : ¬ Collinear Z V W := fun ⟨n, h1, h2, h3⟩ =>
    hWla (on_of_on_line_of_ne hZV hZla hVla h1 h2 h3)
  have hncolP₀VZ : ¬ Collinear P₀ V Z := fun ⟨n, h1, h2, h3⟩ =>
    hP₀la (on_of_on_line_of_ne (Ne.symm' hZV) hVla hZla h2 h3 h1)
  have hZl₀ : ¬ On Z l₀ := by
    intro hx
    have he : l₀ = la := line_unique hZV hx hVl₀ hZla hVla
    exact hP₀la (by rw [← he]; exact hP₀l₀)
  have hWl₀ : ¬ On W l₀ := by
    intro hx
    -- `W` on the line `VP₀` puts the right angle `∠ZVW` on the line of the acute `∠ZVP₀`
    have hWV : W ≠ V := fun he => hWla (he ▸ hVla)
    obtain ⟨P₂, hP₂⟩ := NeutralPlane.btw_extend hP₀V
    rcases half_line hVl₀ hP₀l₀ hx hP₂ hWV with hr | hr
    · have h1 : angle Z V W = angle Z V P₀ := angle_of_ray hr hWV
      rw [hrt, NeutralPlane.angle_symm Z V P₀] at h1
      exact Magnitude.ne_of_lt hacute h1.symm
    · have h1 : angle Z V W = angle Z V P₂ := angle_of_ray hr hWV
      have hadj : angle P₀ V Z + angle Z V P₂ = ρ + ρ :=
        adjacent_angles_two_right hρ hP₂ hncolP₀VZ
      rw [← h1, hrt] at hadj
      have h2 : angle P₀ V Z = ρ := Magnitude.add_right_cancel hadj
      exact Magnitude.ne_of_lt hacute h2
  rcases sameSide_or_sep hZl₀ hWl₀ with hs | hsep
  · exact hs
  exfalso
  obtain ⟨X, hXl₀, hXb⟩ := hsep
  have hXla : ¬ On X la := by
    intro hx
    by_cases hXV : X = V
    · subst hXV
      obtain ⟨n, hZn, hXn, hWn⟩ := NeutralPlane.btw_collinear hXb
      exact hWla (on_of_on_line_of_ne hZV hZla hVla hZn hXn hWn)
    · have he : l₀ = la := line_unique hXV hXl₀ hVl₀ hx hVla
      exact hP₀la (by rw [← he]; exact hP₀l₀)
  have hsXW : SameSide la X W := sameSide_of_btw_vertex hZla hXla hXb
  have hsepXP₀ : Sep la X P₀ :=
    sep_of_sameSide_sep hVla hZla (Ne.symm' hZV) hsXW.symm hsepWP₀ hP₀la
  obtain ⟨Y, hYla, hYb⟩ := hsepXP₀
  have hXP₀ : X ≠ P₀ := (NeutralPlane.btw_ne hYb).2.2
  have hYV : Y = V := by
    by_contra hne
    have hYl₀ : On Y l₀ := by
      obtain ⟨n, hXn, hYn, hP₀n⟩ := NeutralPlane.btw_collinear hYb
      exact on_of_on_line_of_ne hXP₀ hXl₀ hP₀l₀ hXn hP₀n hYn
    have he : l₀ = la := line_unique hne hYl₀ hVl₀ hYla hVla
    exact hP₀la (by rw [← he]; exact hP₀l₀)
  rw [hYV] at hYb
  have hint : InteriorAngle Z V W X := interiorAngle_of_btw hncolZVW hXb
  have hlt : angle Z V X < angle Z V W := by
    have hWV : W ≠ V := fun he => hWla (he ▸ hVla)
    exact angle_lt_of_interior (Ne.symm' hWV) hint
  rw [hrt] at hlt
  have hadj : angle P₀ V Z + angle Z V X = ρ + ρ :=
    adjacent_angles_two_right hρ (NeutralPlane.btw_symm hYb) hncolP₀VZ
  have hgt : ρ < angle Z V X := lt_of_add_eq_add hadj hacute
  exact Magnitude.lt_asymm hlt hgt

/-- AUXILIARY (no label).  The first direction of `thm:pythagoras`: a right angle at `A`
yields `⟨AB⟩² + ⟨AC⟩² = ⟨BC⟩²`.  See `pythagoras` for the labelled statement and the list of
disclosed hypotheses. -/
theorem pythagoras_forward
    (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hdiv : FlankDivides P) (htrans : SquareTransversalDivides P)
    {A B C : P} (htri : Triangle A B C) (hright : IsRight B A C) :
    sqAreaOf (P := P) (dist A B) + sqAreaOf (dist A C) = sqAreaOf (dist B C) := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨lAB, ⟨hAlAB, hBlAB⟩, -⟩ := EuclidPlane.line_through_two_points hAB
  obtain ⟨lAC, ⟨hAlAC, hClAC⟩, -⟩ := EuclidPlane.line_through_two_points hAC
  obtain ⟨lBC, ⟨hBlBC, hClBC⟩, -⟩ := EuclidPlane.line_through_two_points hBC
  have hCoffAB : ¬ On C lAB := fun hx => htri ⟨lAB, hAlAB, hBlAB, hx⟩
  have hBoffAC : ¬ On B lAC := fun hx => htri ⟨lAC, hAlAC, hx, hClAC⟩
  have hAoffBC : ¬ On A lBC := fun hx => htri ⟨lBC, hx, hBlBC, hClBC⟩
  -- the three squares, erected outward (A-16, discharged by `square_on_far_side`)
  obtain ⟨G, F, hsqBAGF, hsepGC, hsepFC⟩ :=
    square_on_far_side hPP (Ne.symm' hAB) hBlAB hAlAB hCoffAB
  obtain ⟨K, H, hsqACKH, hsepKB, hsepHB⟩ :=
    square_on_far_side hPP hAC hAlAC hClAC hBoffAC
  obtain ⟨D, E, hsqCBDE, hsepDA, hsepEA⟩ :=
    square_on_far_side hPP (Ne.symm' hBC) hClBC hBlBC hAoffBC
  -- angles of the triangle
  have hρBAC : angle B A C = ρ := right_value_unique (rightValue_angle hright) hρ
  have hsum := triangle_angle_sum hPP hρ htri
  have hβγ : angle A B C + angle A C B = ρ := by
    rw [hρBAC, Magnitude.add_assoc] at hsum
    exact Magnitude.add_left_cancel hsum
  have hβne : angle A B C ≠ 0 := OrderedPlane.angle_ne_zero htri
  have hγne : angle A C B ≠ 0 := OrderedPlane.angle_ne_zero (fun hc => htri hc.perm₂₃)
  have hβlt : angle A B C < ρ := by
    rw [← hβγ]
    exact Magnitude.lt_add_of_ne_zero _ hγne
  have hγlt : angle A C B < ρ := by
    rw [← hβγ, Magnitude.add_comm]
    exact Magnitude.lt_add_of_ne_zero _ hβne
  -- the right angles of the squares, as magnitudes
  have hρCBD : angle C B D = ρ := right_value_unique (rightValue_angle hsqCBDE.2.2.2.1) hρ
  have hρFBA : angle F B A = ρ := right_value_unique (rightValue_angle hsqBAGF.2.2.1) hρ
  have hρECB : angle E C B = ρ := right_value_unique (rightValue_angle hsqCBDE.2.2.1) hρ
  have hρACK : angle A C K = ρ := right_value_unique (rightValue_angle hsqACKH.2.2.2.1) hρ
  -- off-line facts for the square vertices
  have hGoffAB : ¬ On G lAB := (hsqBAGF.1.off_side hBlAB hAlAB).1
  have hFoffAB : ¬ On F lAB := (hsqBAGF.1.off_side hBlAB hAlAB).2
  have hKoffAC : ¬ On K lAC := (hsqACKH.1.off_side hAlAC hClAC).1
  have hHoffAC : ¬ On H lAC := (hsqACKH.1.off_side hAlAC hClAC).2
  have hDoffBC : ¬ On D lBC := (hsqCBDE.1.off_side hClBC hBlBC).1
  have hEoffBC : ¬ On E lBC := (hsqCBDE.1.off_side hClBC hBlBC).2
  have hBD : B ≠ D := fun he => hDoffBC (he ▸ hBlBC)
  have hBF : B ≠ F := fun he => hFoffAB (he ▸ hBlAB)
  have hCE : C ≠ E := fun he => hEoffBC (he ▸ hClBC)
  have hCK : C ≠ K := fun he => hKoffAC (he ▸ hClAC)
  obtain ⟨lBD, ⟨hBlBD, hDlBD⟩, -⟩ := EuclidPlane.line_through_two_points hBD
  obtain ⟨lBF, ⟨hBlBF, hFlBF⟩, -⟩ := EuclidPlane.line_through_two_points hBF
  obtain ⟨lCE, ⟨hClCE, hElCE⟩, -⟩ := EuclidPlane.line_through_two_points hCE
  obtain ⟨lCK, ⟨hClCK, hKlCK⟩, -⟩ := EuclidPlane.line_through_two_points hCK
  -- the eight side facts, by the two flank lemmas
  have hsCA_BD : SameSide lBD C A :=
    sameSide_of_flank hρ hBlBC hClBC (Ne.symm' hBC) hAoffBC hDoffBC hBlBD hDlBD hsepDA
      (by rw [NeutralPlane.angle_symm C B A]; exact hβlt) hρCBD
  have hsAC_BF : SameSide lBF A C :=
    sameSide_of_flank hρ hBlAB hAlAB hAB hCoffAB hFoffAB hBlBF hFlBF hsepFC hβlt
      (by rw [NeutralPlane.angle_symm A B F]; exact hρFBA)
  have hsBA_CE : SameSide lCE B A :=
    sameSide_of_flank hρ hClBC hBlBC hBC hAoffBC hEoffBC hClCE hElCE hsepEA
      (by rw [NeutralPlane.angle_symm B C A]; exact hγlt)
      (by rw [NeutralPlane.angle_symm B C E]; exact hρECB)
  have hsAB_CK : SameSide lCK A B :=
    sameSide_of_flank hρ hClAC hAlAC hAC hBoffAC hKoffAC hClCK hKlCK hsepKB hγlt hρACK
  have hsCD_AB : SameSide lAB C D :=
    sameSide_of_flank' hρ hBlBC hClBC (Ne.symm' hBC) hAoffBC hDoffBC hBlAB hAlAB hsepDA
      hβlt hρCBD
  have hsAF_BC : SameSide lBC A F :=
    sameSide_of_flank' hρ hBlAB hAlAB hAB hCoffAB hFoffAB hBlBC hClBC hsepFC
      (by rw [NeutralPlane.angle_symm C B A]; exact hβlt)
      (by rw [NeutralPlane.angle_symm A B F]; exact hρFBA)
  have hsBE_AC : SameSide lAC B E :=
    sameSide_of_flank' hρ hClBC hBlBC hBC hAoffBC hEoffBC hClAC hAlAC hsepEA
      hγlt (by rw [NeutralPlane.angle_symm B C E]; exact hρECB)
  have hsAK_BC : SameSide lBC A K :=
    sameSide_of_flank' hρ hClAC hAlAC hAC hBoffAC hKoffAC hClBC hBlBC hsepKB
      (by rw [NeutralPlane.angle_symm B C A]; exact hγlt) hρACK
  -- the two angle additions at `B`, and `∠DBA = ∠FBC`  (GAP-T4 04:963)
  have hintDBA : InteriorAngle D B A C := by
    constructor
    · intro l hBl hDl
      rw [line_unique hBD hBl hDl hBlBD hDlBD]
      exact hsCA_BD
    · intro m hBm hAm
      rw [line_unique (Ne.symm' hAB) hBm hAm hBlAB hAlAB]
      exact hsCD_AB
  have hintFBC : InteriorAngle F B C A := by
    constructor
    · intro l hBl hFl
      rw [line_unique hBF hBl hFl hBlBF hFlBF]
      exact hsAC_BF
    · intro m hBm hCm
      rw [line_unique hBC hBm hCm hBlBC hClBC]
      exact hsAF_BC
  have hadd₁ : angle D B C + angle C B A = angle D B A := OrderedPlane.angle_add hintDBA
  have hadd₂ : angle F B A + angle A B C = angle F B C := OrderedPlane.angle_add hintFBC
  have e_B : angle D B A = angle C B F := by
    rw [← hadd₁, NeutralPlane.angle_symm C B F, ← hadd₂, NeutralPlane.angle_symm D B C,
      hρCBD, hρFBA, NeutralPlane.angle_symm C B A]
  -- the two angle additions at `C`, and `∠ECA = ∠BCK`  (GAP-T4 04:1011)
  have hintECA : InteriorAngle E C A B := by
    constructor
    · intro l hCl hEl
      rw [line_unique hCE hCl hEl hClCE hElCE]
      exact hsBA_CE
    · intro m hCm hAm
      rw [line_unique (Ne.symm' hAC) hCm hAm hClAC hAlAC]
      exact hsBE_AC
  have hintKCB : InteriorAngle K C B A := by
    constructor
    · intro l hCl hKl
      rw [line_unique hCK hCl hKl hClCK hKlCK]
      exact hsAB_CK
    · intro m hCm hBm
      rw [line_unique (Ne.symm' hBC) hCm hBm hClBC hBlBC]
      exact hsAK_BC
  have hadd₃ : angle E C B + angle B C A = angle E C A := OrderedPlane.angle_add hintECA
  have hadd₄ : angle K C A + angle A C B = angle K C B := OrderedPlane.angle_add hintKCB
  have e_C : angle E C A = angle B C K := by
    rw [← hadd₃, NeutralPlane.angle_symm B C K, ← hadd₄, hρECB,
      NeutralPlane.angle_symm K C A, hρACK, NeutralPlane.angle_symm B C A]
  -- SAS at `B`: triangles `DBA` and `CBF`
  have hT₁ : Triangle D B A := fun ⟨n, hDn, hBn, hAn⟩ =>
    hsCD_AB.2.1 (on_of_on_line_of_ne (Ne.symm' hAB) hBlAB hAlAB hBn hAn hDn)
  have hT₂ : Triangle C B F := fun ⟨n, hCn, hBn, hFn⟩ =>
    hsAF_BC.2.1 (on_of_on_line_of_ne hBC hBlBC hClBC hBn hCn hFn)
  have sd₁ : dist D B = dist C B := by
    rw [NeutralPlane.dist_comm D B]
    exact hsqCBDE.2.1.1.symm
  have sd₂ : dist B A = dist B F := by
    rw [NeutralPlane.dist_comm B F]
    exact hsqBAGF.2.1.1.trans (hsqBAGF.2.1.2.1.trans hsqBAGF.2.1.2.2)
  obtain ⟨sd₃, -, -⟩ := sas_congruence hT₁ hT₂ sd₁ sd₂ e_B
  have hfB : FigurePlane.farea ([D, B, A] : Fig P) = FigurePlane.farea ([C, B, F] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle sd₁ sd₃ sd₂)
  -- SAS at `C`: triangles `ECA` and `BCK`
  have hT₃ : Triangle E C A := fun ⟨n, hEn, hCn, hAn⟩ =>
    hsBA_CE.2.1 (on_of_on_line_of_ne hCE hClCE hElCE hCn hEn hAn)
  have hT₄ : Triangle B C K := fun ⟨n, hBn, hCn, hKn⟩ =>
    hsAK_BC.2.1 (on_of_on_line_of_ne hBC hBlBC hClBC hBn hCn hKn)
  have sd₄ : dist E C = dist B C := by
    rw [NeutralPlane.dist_comm B C]
    exact (hsqCBDE.2.1.1.trans (hsqCBDE.2.1.2.1.trans hsqCBDE.2.1.2.2)).symm
  have sd₅ : dist C A = dist C K := by
    rw [NeutralPlane.dist_comm C A]
    exact hsqACKH.2.1.1
  obtain ⟨sd₆, -, -⟩ := sas_congruence hT₃ hT₄ sd₄ sd₅ e_C
  have hfC : FigurePlane.farea ([E, C, A] : Fig P) = FigurePlane.farea ([B, C, K] : Fig P) :=
    FigurePlane.farea_congr (figCongruent_triangle sd₄ sd₆ sd₅)
  -- `C` lies on the line `AG`, `B` on the line `AH`  (`cor:perpendicular_unique`)
  have hGA : G ≠ A := fun he => hGoffAB (he ▸ hAlAB)
  obtain ⟨lAG, ⟨hAlAG, hGlAG⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hGA)
  obtain ⟨G₂, hG₂⟩ := NeutralPlane.btw_extend hGA
  have hG₂lAG : On G₂ lAG := on₃_of_btw hG₂ hGlAG hAlAG
  have hncolGAB : ¬ Collinear G A B := fun ⟨n, hGn, hAn, hBn⟩ =>
    hGoffAB (on_of_on_line_of_ne hAB hAlAB hBlAB hAn hBn hGn)
  have hρBAG : angle B A G = ρ := right_value_unique (rightValue_angle hsqBAGF.2.2.2.1) hρ
  have hG₂offAB : ¬ On G₂ lAB := by
    intro hx
    obtain ⟨n, hGn, hAn, hG₂n⟩ := NeutralPlane.btw_collinear hG₂
    exact hGoffAB (on_of_on_line_of_ne (ne₂₃_of_btw hG₂) hAlAB hx hAn hG₂n hGn)
  have hρBAG₂ : angle B A G₂ = ρ := by
    have hadj : angle G A B + angle B A G₂ = ρ + ρ :=
      adjacent_angles_two_right hρ hG₂ hncolGAB
    rw [NeutralPlane.angle_symm G A B, hρBAG] at hadj
    exact Magnitude.add_left_cancel hadj
  have hncolBAG₂ : ¬ Collinear B A G₂ := fun ⟨n, hBn, hAn, hG₂n⟩ =>
    hG₂offAB (on_of_on_line_of_ne (Ne.symm' hAB) hBlAB hAlAB hBn hAn hG₂n)
  have hrBAG₂ : IsRight B A G₂ := isRight_of_angle_eq hρ hncolBAG₂ hρBAG₂
  have hsG₂C : SameSide lAB G₂ C :=
    sameSide_of_sep_sep hGoffAB hG₂offAB hCoffAB ⟨A, hAlAB, hG₂⟩ hsepGC
  have hlAGAC : lAG = lAC :=
    perpendicular_unique hAlAB hBlAB (Ne.symm' hAB) hsG₂C hrBAG₂ hright hAlAG hG₂lAG
      hAlAC hClAC
  have hClAG : On C lAG := by rw [hlAGAC]; exact hClAC
  have hHA : H ≠ A := fun he => hHoffAC (he ▸ hAlAC)
  obtain ⟨lAH, ⟨hAlAH, hHlAH⟩, -⟩ := EuclidPlane.line_through_two_points (Ne.symm' hHA)
  obtain ⟨H₂, hH₂⟩ := NeutralPlane.btw_extend hHA
  have hH₂lAH : On H₂ lAH := on₃_of_btw hH₂ hHlAH hAlAH
  have hncolHAC : ¬ Collinear H A C := fun ⟨n, hHn, hAn, hCn⟩ =>
    hHoffAC (on_of_on_line_of_ne hAC hAlAC hClAC hAn hCn hHn)
  have hρHAC : angle H A C = ρ := right_value_unique (rightValue_angle hsqACKH.2.2.1) hρ
  have hH₂offAC : ¬ On H₂ lAC := by
    intro hx
    obtain ⟨n, hHn, hAn, hH₂n⟩ := NeutralPlane.btw_collinear hH₂
    exact hHoffAC (on_of_on_line_of_ne (ne₂₃_of_btw hH₂) hAlAC hx hAn hH₂n hHn)
  have hρCAH₂ : angle C A H₂ = ρ := by
    have hadj : angle H A C + angle C A H₂ = ρ + ρ :=
      adjacent_angles_two_right hρ hH₂ hncolHAC
    rw [hρHAC] at hadj
    exact Magnitude.add_left_cancel hadj
  have hncolCAH₂ : ¬ Collinear C A H₂ := fun ⟨n, hCn, hAn, hH₂n⟩ =>
    hH₂offAC (on_of_on_line_of_ne hAC hAlAC hClAC hAn hCn hH₂n)
  have hrCAH₂ : IsRight C A H₂ := isRight_of_angle_eq hρ hncolCAH₂ hρCAH₂
  have hrCAB : IsRight C A B := isRight_of_angle_eq hρ
    (fun hc => htri hc.reverse.perm₁₂)
    (by rw [NeutralPlane.angle_symm C A B]; exact hρBAC)
  have hsH₂B : SameSide lAC H₂ B :=
    sameSide_of_sep_sep hHoffAC hH₂offAC hBoffAC ⟨A, hAlAC, hH₂⟩ hsepHB
  have hlAHAB : lAH = lAB :=
    perpendicular_unique hAlAC hClAC (Ne.symm' hAC) hsH₂B hrCAH₂ hrCAB hAlAH hH₂lAH
      hAlAB hBlAB
  have hBlAH : On B lAH := by rw [hlAHAB]; exact hBlAB
  -- the transversal `m` through `A` parallel to `BD`, and the points `L`, `M`
  have hAoffBD : ¬ On A lBD := hsCA_BD.2.1
  obtain ⟨m, hAm, hmpar⟩ :=
    playfair_parallel_postulate_existence hAoffBD  -- FIX-L23-F2: narrowed signature
  have hDE : D ≠ E := hsqCBDE.1.ne₃₄
  obtain ⟨lDE, ⟨hDlDE, hElDE⟩, -⟩ := EuclidPlane.line_through_two_points hDE
  have hpBCDE : Parallel lBC lDE := hsqCBDE.1.2.1 hClBC hBlBC hDlDE hElDE
  have hpCEBD : Parallel lCE lBD := hsqCBDE.1.2.2 hClCE hElCE hBlBD hDlBD
  have hEoffBD : ¬ On E lBD := fun hx => hpCEBD.2 ⟨E, hElCE, hx⟩
  have hlBDDE : lBD ≠ lDE := fun he => hEoffBD (by rw [he]; exact hElDE)
  have hmDE : m ≠ lDE := by
    intro he
    exact hmpar.2 ⟨D, by rw [he]; exact hDlDE, hDlBD⟩
  have hnmDE : ¬ Parallel m lDE := by
    intro hpp
    exact (parallel_transitive hPP hρ hAm hmpar.symm hpp hlBDDE).2 ⟨D, hDlBD, hDlDE⟩
  obtain ⟨L, ⟨hLm, hLlDE⟩, -⟩ := two_lines_meet_in_one_point hmDE hnmDE
  have hmBC : m ≠ lBC := by
    intro he
    exact hmpar.2 ⟨B, by rw [he]; exact hBlBC, hBlBD⟩
  have hlBDBC : lBD ≠ lBC := fun he => hDoffBC (by rw [← he]; exact hDlBD)
  have hnmBC : ¬ Parallel m lBC := by
    intro hpp
    exact (parallel_transitive hPP hρ hAm hmpar.symm hpp hlBDBC).2 ⟨B, hBlBD, hBlBC⟩
  obtain ⟨M, ⟨hMm, hMlBC⟩, -⟩ := two_lines_meet_in_one_point hmBC hnmBC
  -- `C` is not on `m` (else `m = AC ∥ BD` and `γ` would be a right angle)
  have hncolDBC : ¬ Collinear D B C := fun ⟨n, hDn, hBn, hCn⟩ =>
    hDoffBC (on_of_on_line_of_ne hBC hBlBC hClBC hBn hCn hDn)
  have hCoffm : ¬ On C m := by
    intro hx
    have hmAC : m = lAC := line_unique hAC hAm hx hAlAC hClAC
    obtain ⟨D₂, hD₂⟩ := NeutralPlane.btw_extend (Ne.symm' hBD)
    have hD₂lBD : On D₂ lBD := on₃_of_btw hD₂ hDlBD hBlBD
    have hD₂offBC : ¬ On D₂ lBC := by
      intro hy
      have he : lBC = lBD :=
        line_unique (Ne.symm' (ne₂₃_of_btw hD₂)) hy hBlBC hD₂lBD hBlBD
      exact hDoffBC (by rw [he]; exact hDlBD)
    have hside : SameSide lBC A D₂ :=
      sameSide_of_sep_sep hDoffBC hAoffBC hD₂offBC hsepDA ⟨B, hBlBC, hD₂⟩
    have hsum₂ : angle A C B + angle D₂ B C = ρ + ρ :=
      interior_angles_sum_of_parallel hPP hρ (by rw [← hmAC]; exact hmpar) hClAC hClBC
        hBlBD hBlBC (Ne.symm' hBC) hAlAC hD₂lBD hside
    have hρD₂BC : angle D₂ B C = ρ := by
      have hadj : angle D B C + angle C B D₂ = ρ + ρ :=
        adjacent_angles_two_right hρ hD₂ hncolDBC
      rw [NeutralPlane.angle_symm D B C, hρCBD] at hadj
      rw [NeutralPlane.angle_symm D₂ B C]
      exact Magnitude.add_left_cancel hadj
    rw [hρD₂BC] at hsum₂
    exact Magnitude.ne_of_lt hγlt (Magnitude.add_right_cancel hsum₂)
  -- `m ∥ CE` as well
  have hmCE : m ≠ lCE := fun he => hCoffm (by rw [he]; exact hClCE)
  have hpmCE : Parallel m lCE :=
    parallel_transitive hPP hρ hBlBD hmpar hpCEBD.symm hmCE
  -- `Btw B M C`  (GAP-T4 04:1031, first half)
  have hCoffBD : ¬ On C lBD := hsCA_BD.1
  have hsMA_BD : SameSide lBD M A := parallel_same_side hmpar.symm hMm hAm
  have hMB : M ≠ B := fun he => hmpar.2 ⟨B, he ▸ hMm, hBlBD⟩
  have hMC : M ≠ C := fun he => hCoffm (he ▸ hMm)
  have hBoffCE : ¬ On B lCE := hsBA_CE.1
  have hsMA_CE : SameSide lCE M A := parallel_same_side hpmCE.symm hMm hAm
  have hBMC : Btw B M C := by
    rcases NeutralPlane.btw_total hBlBC hMlBC hClBC (Ne.symm' hMB) hMC hBC
      with hb | hb | hb
    · exact hb
    · -- `Btw M B C` separates `A` from `C` across `BD`
      exfalso
      have hsep' : Sep lBD A C :=
        sep_of_sameSide_sep hBlBD hDlBD hBD hsMA_BD ⟨B, hBlBD, hb⟩ hCoffBD
      exact hsCA_BD.2.2 hsep'.symm
    · -- `Btw B C M` separates `A` from `B` across `CE`
      exfalso
      have hsep' : Sep lCE A B :=
        sep_of_sameSide_sep hClCE hElCE hCE hsMA_CE ⟨C, hClCE, NeutralPlane.btw_symm hb⟩
          hBoffCE
      exact hsBA_CE.2.2 hsep'.symm
  -- `Btw D L E`  (GAP-T4 04:1031, second half)
  have hLD : L ≠ D := fun he => hmpar.2 ⟨D, he ▸ hLm, hDlBD⟩
  have hLE : L ≠ E := fun he => hpmCE.2 ⟨E, he ▸ hLm, hElCE⟩
  have hsLA_BD : SameSide lBD L A := parallel_same_side hmpar.symm hLm hAm
  have hsLA_CE : SameSide lCE L A := parallel_same_side hpmCE.symm hLm hAm
  have hsEC_BD : SameSide lBD E C := parallel_same_side hpCEBD.symm hElCE hClCE
  have hsDB_CE : SameSide lCE D B := parallel_same_side hpCEBD hDlBD hBlBD
  have hDLE : Btw D L E := by
    rcases NeutralPlane.btw_total hDlDE hLlDE hElDE (Ne.symm' hLD) hLE hDE
      with hb | hb | hb
    · exact hb
    · -- `Btw L D E` contradicts `L`, `E` on one side of `BD`
      exfalso
      have hsLE : SameSide lBD L E := by
        have h₁ : SameSide lBD L C :=
          sameSide_trans' hBlBD hDlBD hBD hsLA_BD hsCA_BD.symm
        exact sameSide_trans' hBlBD hDlBD hBD h₁ hsEC_BD.symm
      exact hsLE.2.2 ⟨D, hDlBD, hb⟩
    · -- `Btw D E L` contradicts `L`, `D` on one side of `CE`
      exfalso
      have hsLD : SameSide lCE L D := by
        have h₁ : SameSide lCE L B :=
          sameSide_trans' hClCE hElCE hCE hsLA_CE hsBA_CE.symm
        exact sameSide_trans' hClCE hElCE hCE h₁ hsDB_CE.symm
      exact hsLD.2.2 ⟨E, hElCE, NeutralPlane.btw_symm hb⟩
  -- the two parallelograms `MBDL` and `LECM`
  have hMD : M ≠ D := fun he => hDoffBC (he ▸ hMlBC)
  have hML : M ≠ L := fun he => hpBCDE.2 ⟨M, hMlBC, by rw [he]; exact hLlDE⟩
  have hBL : B ≠ L := fun he => hpBCDE.2 ⟨B, hBlBC, by rw [he]; exact hLlDE⟩
  have hpgramMBDL : Parallelogram M B D L :=
    parallelogram_intro hMB hMD hML hBD hBL (Ne.symm' hLD)
      hMlBC hBlBC hDlDE hLlDE hMm hLm hBlBD hDlBD hpBCDE hmpar
  have hEM : E ≠ M := fun he => hEoffBC (he ▸ hMlBC)
  have hLC : L ≠ C := fun he => hpBCDE.2 ⟨C, hClBC, by rw [← he]; exact hLlDE⟩
  have hpgramLECM : Parallelogram L E C M :=
    parallelogram_intro hLE hLC (Ne.symm' hML) (Ne.symm' hCE) hEM (Ne.symm' hMC)
      hLlDE hElDE hClBC hMlBC hLm hMm hElCE hClCE hpBCDE.symm hpmCE
  -- the four applications of `prop:parallelogram_double_triangle`
  have hdt₁ : FigurePlane.farea ([M, B, D, L] : Fig P) = triArea A B D + triArea A B D :=
    parallelogram_double_triangle hPP hdiag hdiv hpgramMBDL hMm hLm hAm
  have hpgramGFBA : Parallelogram G F B A := hsqBAGF.1.cycle.cycle
  have hdt₂ : FigurePlane.farea ([G, F, B, A] : Fig P) = triArea C F B + triArea C F B :=
    parallelogram_double_triangle hPP hdiag hdiv hpgramGFBA hGlAG hAlAG hClAG
  have hdt₃ : FigurePlane.farea ([L, E, C, M] : Fig P) = triArea A E C + triArea A E C :=
    parallelogram_double_triangle hPP hdiag hdiv hpgramLECM hLm hMm hAm
  have hdt₄ : FigurePlane.farea ([A, C, K, H] : Fig P) = triArea B C K + triArea B C K :=
    parallelogram_double_triangle hPP hdiag hdiv hsqACKH.1 hAlAH hHlAH hBlAH
  -- `area MBDL = area GFBA` and `area LECM = area ACKH`
  have htriB : triArea A B D = triArea C F B := by
    have h₁ : triArea A B D = triArea D B A :=
      (EuclidAreaPlane.triArea_swap A B D).trans (EuclidAreaPlane.triArea_rotate A D B)
    have h₂ : triArea D B A = triArea C B F := by
      rw [← FigurePlane.farea_triangle, ← FigurePlane.farea_triangle]
      exact hfB
    exact h₁.trans (h₂.trans (EuclidAreaPlane.triArea_swap C B F))
  have hAreaB : FigurePlane.farea ([M, B, D, L] : Fig P)
      = FigurePlane.farea ([G, F, B, A] : Fig P) := by
    rw [hdt₁, hdt₂, htriB]
  have htriC : triArea A E C = triArea B C K := by
    have h₂ : triArea E C A = triArea B C K := by
      rw [← FigurePlane.farea_triangle, ← FigurePlane.farea_triangle]
      exact hfC
    exact (EuclidAreaPlane.triArea_rotate A E C).trans h₂
  have hAreaC : FigurePlane.farea ([L, E, C, M] : Fig P)
      = FigurePlane.farea ([A, C, K, H] : Fig P) := by
    rw [hdt₃, hdt₄, htriC]
  -- the square `BDEC` splits into the two parallelograms  (producer (iv))
  have hsqBDEC : Square B D E C := hsqCBDE.cycle
  have hsplit := farea_split_two (htrans hsqBDEC hBMC hDLE)
  -- convert to `⟨·⟩²` and conclude
  have hfin₁ : FigurePlane.farea ([G, F, B, A] : Fig P) = sqAreaOf (dist A B) := by
    have h₁ := farea_parallelogram_half_turn hPP hsqBAGF.1
    rw [← h₁, farea_square hdiag hsqBAGF]
    exact congrArg sqAreaOf (NeutralPlane.dist_comm B A)
  have hfin₂ : FigurePlane.farea ([A, C, K, H] : Fig P) = sqAreaOf (dist A C) :=
    farea_square hdiag hsqACKH
  have hfin₃ : FigurePlane.farea ([B, D, E, C] : Fig P) = sqAreaOf (dist B C) := by
    rw [farea_square hdiag hsqBDEC]
    refine congrArg sqAreaOf ?_
    rw [NeutralPlane.dist_comm B C]
    exact hsqCBDE.2.1.1.symm
  rw [← hfin₁, ← hfin₂, ← hfin₃, ← hAreaB, ← hAreaC]
  exact hsplit

-- FIX-L23-F11: this section already binds `{P : Type u}` and all seven instances via the
-- `section Pythagoras` header above; the duplicate `variable` block that stood here re-declared
-- `P` inside the same section and was doing nothing but shadowing.
-- FIX-FINAL-8: the line-number citation this comment used to carry (":1758, :1759, :1802")
-- had already drifted from the section header's actual location — a self-referential instance
-- of the exact citation-rot the project's own §5.8 rule exists to prevent. Replaced with the
-- section-name pointer above, which cannot drift the way a line number does.

/--
**`thm:pythagoras` (The Pythagorean theorem)** and, as the equation of its statement,
**`eq:pythagorean_identity`**.

> "Let `ABC` be a triangle.  Then the angle at `A` is a right angle *if and only if* the two
> squares over the sides `AB` and `AC` together are as large as the square over the side
> `BC`; as a formula, `⟨AB⟩² + ⟨AC⟩² = ⟨BC⟩²`."

`⟨AB⟩²` is `sqAreaOf (dist A B)`; see `def:square_area_notation`/`sqAreaOf` for why the
notation is a definition here.

**Hypotheses beyond the book's — DISCLOSED (see the file header and `REPORT-L3.md`):**
* `hdiag`, `hdiv`, `htrans` — the three (A2) decomposition producers the forward proof
  consumes (`REPORT-T4.md` A-14; the fourth, `hcorner`, enters only through
  `lem:square_area_monotone` in the converse);
* `hpos : NondegenerateAreas P` — the positivity of genuine triangle areas, without which the
  **converse direction is false on the axiom base** (the all-zero area interpretation).

The forward proof is the book's, step for step: the three squares erected *outward*
(`square_on_far_side`, discharging A-16), `cor:perpendicular_unique` for `C ∈ AG` and
`B ∈ AH`, the two angle additions at `B` and `C` (GAP in `thm:pythagoras` and its proof, derived by the
flank lemmas), SAS twice, `prop:parallelogram_double_triangle` four times — with every role
substitution exactly as the audit verified it — and the final (A2) split of `BDEC` by `ML`
(GAP in the proof of `thm:pythagoras`, with `Btw B M C` and `Btw D L E` derived).  The converse is the book's:
the auxiliary right triangle `ADC` with `|AD| = |AB|`, part one applied to it,
`lem:square_area_monotone` at the original's bare "Deshalb", and `thm:sss_congruence`.
-/
theorem pythagoras (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hdiv : FlankDivides P) (htrans : SquareTransversalDivides P)
    (hcorner : CornerSquareDivides P) (hpos : NondegenerateAreas P)
    {A B C : P} (htri : Triangle A B C) :
    IsRight B A C ↔
      sqAreaOf (P := P) (dist A B) + sqAreaOf (dist A C) = sqAreaOf (dist B C) := by
  constructor
  · exact pythagoras_forward hPP hdiag hdiv htrans htri
  · intro hyp
    obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
    obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
    obtain ⟨lAC, ⟨hAlAC, hClAC⟩, -⟩ := EuclidPlane.line_through_two_points hAC
    have hBoffAC : ¬ On B lAC := fun hx => htri ⟨lAC, hAlAC, hx, hClAC⟩
    obtain ⟨U, hsideBU, hrCAU⟩ :=
      exists_right_angle_point hClAC hAlAC (Ne.symm' hAC) hBoffAC
    have hUoffAC : ¬ On U lAC := hsideBU.2.1
    have hAU : A ≠ U := fun he => hUoffAC (he ▸ hAlAC)
    obtain ⟨D, ⟨hDray, hDdist⟩, -⟩ :=
      OrderedPlane.segment_construction (dist A B) hAU (dist_ne_zero hAB)
    have hDA : D ≠ A := by
      intro he
      rw [he, dist_self] at hDdist
      exact (dist_ne_zero hAB) hDdist.symm
    have hDoffAC : ¬ On D lAC := by
      intro hx
      obtain ⟨lAU, ⟨hAlAU, hUlAU⟩, -⟩ := EuclidPlane.line_through_two_points hAU
      have hDlAU : On D lAU := on_line_of_onRay hAlAU hUlAU hDray
      have he : lAC = lAU := line_unique hDA hx hAlAC hDlAU hAlAU
      exact hUoffAC (by rw [he]; exact hUlAU)
    have hρCAU : angle C A U = ρ := right_value_unique (rightValue_angle hrCAU) hρ
    have hρDAC : angle D A C = ρ := by
      rw [angle_of_ray_left hDray hDA, NeutralPlane.angle_symm U A C]
      exact hρCAU
    have hncolDAC : ¬ Collinear D A C := fun ⟨n, hDn, hAn, hCn⟩ =>
      hDoffAC (on_of_on_line_of_ne hAC hAlAC hClAC hAn hCn hDn)
    have hrDAC : IsRight D A C := isRight_of_angle_eq hρ hncolDAC hρDAC
    have htriADC : Triangle A D C := fun hc => hncolDAC hc.perm₁₂
    have hpyth₁ := pythagoras_forward hPP hdiag hdiv htrans htriADC hrDAC
    rw [hDdist] at hpyth₁
    have hDC_BC : dist D C = dist B C :=
      square_area_monotone_eq hPP hdiag hcorner hpos (hpyth₁.symm.trans hyp)
    obtain ⟨hang, -, -⟩ := sss_congruence htri htriADC hDdist.symm rfl hDC_BC.symm
    exact isRight_of_angle_eq hρ (fun hc => htri hc.perm₁₂) (hang.trans hρDAC)

/--
**`eq:pythagorean_identity`.**

> "`⟨AB⟩² + ⟨AC⟩² = ⟨BC⟩²`"

The forward direction of `thm:pythagoras`, under the label of its displayed equation.
-/
theorem pythagorean_identity (hPP : ParallelPostulate P) (hdiag : DiagonalDivides P)
    (hdiv : FlankDivides P) (htrans : SquareTransversalDivides P)
    {A B C : P} (htri : Triangle A B C) (hright : IsRight B A C) :
    sqAreaOf (P := P) (dist A B) + sqAreaOf (dist A C) = sqAreaOf (dist B C) :=
  pythagoras_forward hPP hdiag hdiv htrans htri hright

end Pythagoras

/-! ############################################################################
    # `sec:thales` — `thm:thales`, `cor:thales_circle`
    #
    # Placed after the Pythagoras material only because the file follows the
    # dependency order of the Lean proofs; in the book the section comes first.
    ############################################################################ -/

section Thales

variable {P : Type u} [NeutralPlane P] [OrderedPlane P] [EuclidPlane P]
variable [ContinuityPlane P] [CongruencePlane P]

/-- AUXILIARY (no label).  **The apex angle grows as the apex moves toward the base**: if `A`
lies between `A'` and `D`, with `D` on the segment `BC`, then `∠BA'C < ∠BAC`.  Two
applications of `prop:exterior_angle_greater` plus the ordered angle additions.  This is the
engine of the second direction of `thm:thales` as proved here. -/
theorem apex_angle_lt {A A' B C D : P} (hbtw : Btw A' A D) (hD : Btw B D C)
    (htri : Triangle A B C) (htri' : Triangle A' B C) :
    angle B A' C < angle B A C := by
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨lBC, ⟨hBlBC, hClBC⟩, -⟩ := EuclidPlane.line_through_two_points hBC
  have hAoffBC : ¬ On A lBC := fun hx => htri ⟨lBC, hx, hBlBC, hClBC⟩
  have hDlBC : On D lBC := on₂_of_btw hD hBlBC hClBC
  have hA'A : A' ≠ A := ne₁₂_of_btw hbtw
  obtain ⟨n, hA'n, hAn, hDn⟩ := NeutralPlane.btw_collinear hbtw
  have hBD : B ≠ D := ne₁₂_of_btw hD
  have hBn : ¬ On B n := by
    intro hx
    have he : n = lBC := line_unique hBD hx hDn hBlBC hDlBC
    exact hAoffBC (by rw [← he]; exact hAn)
  have hCn : ¬ On C n := by
    intro hx
    have he : n = lBC := line_unique (Ne.symm' (ne₂₃_of_btw hD)) hx hDn hClBC hDlBC
    exact hAoffBC (by rw [← he]; exact hAn)
  have hTB : Triangle B A' A := fun ⟨n', hBn', hA'n', hAn'⟩ =>
    hBn (on_of_on_line_of_ne hA'A hA'n hAn hA'n' hAn' hBn')
  have hTC : Triangle C A' A := fun ⟨n', hCn', hA'n', hAn'⟩ =>
    hCn (on_of_on_line_of_ne hA'A hA'n hAn hA'n' hAn' hCn')
  have hint' : InteriorAngle B A' C D :=
    interiorAngle_of_btw (fun hc => htri' hc.perm₁₂) hD
  have hint : InteriorAngle B A C D :=
    interiorAngle_of_btw (fun hc => htri hc.perm₁₂) hD
  have hadd' : angle B A' D + angle D A' C = angle B A' C := OrderedPlane.angle_add hint'
  have hadd : angle B A D + angle D A C = angle B A C := OrderedPlane.angle_add hint
  have hAA' : A ≠ A' := Ne.symm' hA'A
  have k₁ : angle B A' D < angle B A D := by
    have := (exterior_angle_greater hTB hbtw).2
    rw [angle_of_ray (onRay_of_btw_mid hbtw) hAA'] at this
    exact this
  have k₂ : angle C A' D < angle C A D := by
    have := (exterior_angle_greater hTC hbtw).2
    rw [angle_of_ray (onRay_of_btw_mid hbtw) hAA'] at this
    exact this
  rw [← hadd', ← hadd, NeutralPlane.angle_symm D A' C, NeutralPlane.angle_symm D A C]
  exact add_lt_add_of_lt_of_lt k₁ k₂

/-- AUXILIARY (no label).  The first direction of `thm:thales`: `|AD| = |BD|` at the midpoint
`D` of `BC` makes the angle at `A` right.  The book's proof, step for step: two isosceles
triangles (`thm:isosceles_base_angles`, with the misprint of `rem:thales_misprint`
corrected), the split of `∠BAC` by the ray `AD` (GAP in the proof of `thm:thales`, derived from
`interiorAngle_of_btw`), `thm:triangle_angle_sum`, and `lem:doubling_cancellation`. -/
theorem thales_of_dist (hPP : ParallelPostulate P) {A B C D : P} (htri : Triangle A B C)
    (hD : Btw B D C) (hmid : dist B D = dist D C) (hlen : dist A D = dist B D) :
    IsRight B A C := by
  obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
  obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
  obtain ⟨lBC, ⟨hBlBC, hClBC⟩, -⟩ := EuclidPlane.line_through_two_points hBC
  have hAoffBC : ¬ On A lBC := fun hx => htri ⟨lBC, hx, hBlBC, hClBC⟩
  have hDlBC : On D lBC := on₂_of_btw hD hBlBC hClBC
  have hDB : D ≠ B := Ne.symm' (ne₁₂_of_btw hD)
  have hDC : D ≠ C := ne₂₃_of_btw hD
  have hADB : Triangle A D B := fun ⟨n, hAn, hDn, hBn⟩ =>
    hAoffBC (on_of_on_line_of_ne hDB hDlBC hBlBC hDn hBn hAn)
  have hADC : Triangle A D C := fun ⟨n, hAn, hDn, hCn⟩ =>
    hAoffBC (on_of_on_line_of_ne hDC hDlBC hClBC hDn hCn hAn)
  -- the two isosceles triangles
  have hiso₁ : angle D A B = angle D B A :=
    isosceles_base_angles ⟨hADB, by rw [NeutralPlane.dist_comm D B]; exact hlen⟩
  have hiso₂ : angle D A C = angle D C A :=
    isosceles_base_angles ⟨hADC, hlen.trans hmid⟩
  -- the ray `AD` splits `∠BAC`
  have hadd : angle B A D + angle D A C = angle B A C :=
    OrderedPlane.angle_add (interiorAngle_of_btw (fun hc => htri hc.perm₁₂) hD)
  -- the angle sum, with the base angles rewritten
  have hsum := triangle_angle_sum hPP hρ htri
  have e₁ : angle A B C = angle B A D := by
    rw [← angle_of_ray (onRay_of_btw_mid hD) hDB]
    rw [NeutralPlane.angle_symm A B D, NeutralPlane.angle_symm B A D]
    exact hiso₁.symm
  have e₂ : angle A C B = angle D A C := by
    rw [← angle_of_ray (onRay_of_btw_mid (NeutralPlane.btw_symm hD)) hDC]
    rw [NeutralPlane.angle_symm A C D]
    exact hiso₂.symm
  rw [e₁, e₂, Magnitude.add_assoc, hadd] at hsum
  exact isRight_of_angle_eq hρ (fun hc => htri hc.perm₁₂) (double_cancel hsum)

/--
**`thm:thales` (Thales's theorem).**

> "Let `ABC` be an arbitrary triangle and let `D` be the point that bisects the side `BC`.
> Then the angle `∠BAC` is a right angle if and only if `|AD| = |BD|`."

"`D` bisects `BC`" is `Btw B D C ∧ |BD| = |DC|` (`prop:segment_bisection` supplies such a
`D`; the statement, as in the book, takes it as given).

**PROOF DEVIATION, DISCLOSED.**  The first direction is the book's proof exactly (see
`thales_of_dist`).  The **second direction is not proved by the book's argument**, and cannot
be on this axiom base: the book intersects the line `AC` with the circle about `D` through
`B` in a *second* point `E` — a step the chapter itself flags as unproved (GAP in the proof of `thm:thales`, the
printed footnote added by FIX-FINAL-F2), and in the configuration "`A` outside the circle"
the intersection requires a point of the line strictly inside the circle, which nothing
available before this chapter constructs (dropping a perpendicular from an external point is
Elements I.12 and is nowhere in the book).  Instead: lay off `|BD|` from `D` on the ray `DA`
(segment transfer, no continuity), giving `A'` with `∠BA'C` right by the *first* direction;
if `|AD| ≠ |BD|` then `A ≠ A'` and `apex_angle_lt` makes `∠BAC` and `∠BA'C` strictly
comparable — contradicting that both are right.  This replacement *weakens nothing* (the
statement is the book's, unchanged) and *consumes less*: no continuity field is used where
the book's route would need one (`ContinuityPlane` remains in the signature only through
`thm:triangle_angle_sum`'s toolkit).  In particular `ContinuityPlane.circle_secant`, added to
the base for this very step, went unconsumed — reported in `REPORT-L3.md`, and acted on by
FIX-L23-F8: that field has since been **removed from `ContinuityPlane`**, its statement kept as
the documented-not-assumed `Euclid.CircleSecant`.  So this deviation did not merely avoid an
assumption locally; it retired one from the class, and every theorem in the project carrying
`[ContinuityPlane P]` now advertises a smaller assumption set because of it.
-/
theorem thales (hPP : ParallelPostulate P) {A B C D : P} (htri : Triangle A B C)
    (hD : Btw B D C) (hmid : dist B D = dist D C) :
    IsRight B A C ↔ dist A D = dist B D := by
  constructor
  · intro hright
    obtain ⟨ρ, hρ⟩ := right_angles_now_exist (P := P)
    obtain ⟨hAB, hBC, hAC⟩ := ne_of_not_collinear htri
    obtain ⟨lBC, ⟨hBlBC, hClBC⟩, -⟩ := EuclidPlane.line_through_two_points hBC
    have hAoffBC : ¬ On A lBC := fun hx => htri ⟨lBC, hx, hBlBC, hClBC⟩
    have hDlBC : On D lBC := on₂_of_btw hD hBlBC hClBC
    have hDA : D ≠ A := fun he => hAoffBC (he ▸ hDlBC)
    have hBDne : dist B D ≠ 0 := dist_ne_zero (ne₁₂_of_btw hD)
    -- lay off `|BD|` from `D` towards `A`
    obtain ⟨A', ⟨hray, hdist'⟩, -⟩ := OrderedPlane.segment_construction (dist B D) hDA hBDne
    have hA'D : A' ≠ D := by
      intro he
      rw [he, dist_self] at hdist'
      exact hBDne hdist'.symm
    obtain ⟨lDA, ⟨hDlDA, hAlDA⟩, -⟩ := EuclidPlane.line_through_two_points hDA
    have hA'lDA : On A' lDA := on_line_of_onRay hDlDA hAlDA hray
    have hA'offBC : ¬ On A' lBC := by
      intro hx
      have he : lDA = lBC := line_unique hA'D hA'lDA hDlDA hx hDlBC
      exact hAoffBC (by rw [← he]; exact hAlDA)
    have htri' : Triangle A' B C := fun ⟨n, hA'n, hBn, hCn⟩ =>
      hA'offBC (on_of_on_line_of_ne hBC hBlBC hClBC hBn hCn hA'n)
    have hright' : IsRight B A' C :=
      thales_of_dist hPP htri' hD hmid (by rw [NeutralPlane.dist_comm A' D]; exact hdist')
    have hρBAC : angle B A C = ρ := right_value_unique (rightValue_angle hright) hρ
    have hρBA'C : angle B A' C = ρ := right_value_unique (rightValue_angle hright') hρ
    rcases Magnitude.lt_trichotomy (dist A D) (dist B D) with hlt | heq | hgt
    · -- `A` strictly nearer than `A'`: `∠BA'C < ∠BAC`, yet both are right — impossible
      exfalso
      have hbtw : Btw D A A' := by
        rcases hray with he | he | hb | hb
        · exact absurd he hA'D
        · exfalso
          rw [he, NeutralPlane.dist_comm D A] at hdist'
          exact Magnitude.ne_of_lt hlt hdist'
        · exfalso
          have hk := dist_lt_of_btw hb
          rw [hdist', NeutralPlane.dist_comm D A] at hk
          exact Magnitude.lt_asymm hlt hk
        · exact hb
      have hcmp := apex_angle_lt (NeutralPlane.btw_symm hbtw) hD htri htri'
      rw [hρBAC, hρBA'C] at hcmp
      exact Magnitude.lt_irrefl _ hcmp
    · exact heq
    · -- `A` strictly farther than `A'`: `∠BAC < ∠BA'C` — impossible
      exfalso
      have hbtw : Btw D A' A := btw_of_onRay_of_dist_lt hray hA'D
        (by rw [hdist', NeutralPlane.dist_comm D A]; exact hgt)
      have hcmp := apex_angle_lt (NeutralPlane.btw_symm hbtw) hD htri' htri
      rw [hρBAC, hρBA'C] at hcmp
      exact Magnitude.lt_irrefl _ hcmp
  · exact thales_of_dist hPP htri hD hmid

/--
**`cor:thales_circle` (Thales's theorem, circle form; not in the original).**

> "Let `B` and `C` be distinct points, let `D` be the midpoint of `BC` and let `K` be the
> circle with center `D` and radius `|BD|` — the circle with diameter `BC`.  Let `A` be a
> point not on the line `BC`.  Then `∠BAC` is a right angle if and only if `A` lies on `K`."

Immediate from `thm:thales` and `def:circle`, as in the book.
-/
theorem thales_circle (hPP : ParallelPostulate P) {A B C D : P} {lBC : Line P} {K : Circle P}
    (hBC : B ≠ C) (hBl : On B lBC) (hCl : On C lBC)
    (hD : Btw B D C) (hmid : dist B D = dist D C)
    (hK : K.center = D) (hKr : K.radius = dist B D)
    (hA : ¬ On A lBC) :
    IsRight B A C ↔ K.Mem A := by
  have htri : Triangle A B C := fun ⟨n, hAn, hBn, hCn⟩ =>
    hA (on_of_on_line_of_ne hBC hBl hCl hBn hCn hAn)
  rw [thales hPP htri hD hmid]
  unfold Circle.Mem
  rw [hK, hKr]
  constructor
  · intro h
    rw [NeutralPlane.dist_comm D A]
    exact h
  · intro h
    rw [NeutralPlane.dist_comm A D]
    exact h

end Thales

/-! ## Audit

`#print axioms` for the labelled theorems, `#guard_msgs`-wrapped so that any project-local
`axiom` or `sorry` reaching them turns the build red.  Only Lean's own three can appear.
Recall from DESIGN.md §4.2 what this does and does not guarantee: no `axiom`/`sorry` — it
cannot detect an unsatisfiable *class*, and the five missing-assumption `Prop`s of this file
are *hypotheses*, visible in each signature, not axioms. -/

/-- info: 'Euclid.doubling_cancellation' does not depend on any axioms -/
#guard_msgs in
#print axioms doubling_cancellation

/-- info: 'Euclid.parallelogram_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallelogram_diagonal

/-- info: 'Euclid.parallelograms_same_base_equal_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallelograms_same_base_equal_area

/-- info: 'Euclid.triangles_same_base_equal_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangles_same_base_equal_area

/-- info: 'Euclid.parallelogram_double_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallelogram_double_triangle

/-- info: 'Euclid.square_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_construction

/-- info: 'Euclid.square_area_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms square_area_unique

/-- info: 'Euclid.square_area_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_area_monotone

/-- info: 'Euclid.square_area_monotone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_area_monotone_eq

/-- info: 'Euclid.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagoras

/-- info: 'Euclid.pythagorean_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pythagorean_identity

/-- info: 'Euclid.thales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thales

/-- info: 'Euclid.thales_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thales_circle

end Euclid
