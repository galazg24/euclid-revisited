module

public import Elements.BookII.RectGrid
public import Elements.BookII.ComposedSums
public import Elements.BookII.MidpointBridge
public import Elements.BookII.RectExists
public import Elements.BookII.GridOnSquare
public import Elements.BookII.DoubleSquare

@[expose] public section


/-!
# Prop. II.5 on either side of the bisection — the source-facing family

> If a straight-line is cut into equal and unequal (pieces, then) the rectangle contained by the
> unequal pieces of the whole (straight-line), plus the square on the (difference) between the
> (equal and unequal) pieces, is equal to the square on half (of the straight-line).
> (`vendor/fitzpatrick/Book02/Book2.tex:336-338`)

**What this module is for** (finding `B2-V2-PRIMARY-F003`, design `B2-V2-PR03`, signed clause
C4, 2026-09-16).  Euclid's enunciation cuts the straight-line *"equally at `C`, and unequally at
`D`"* (`Book2.tex:343`) and says nothing about which side of `C` the point `D` falls on; the
identity `AD·DB + CD² = CB²` is symmetric in `A` and `B`.  The canonical `prop_II_5`
(`Elements/BookII/PII_05.lean`) binds `hD : Btw C D B` — Euclid's own setting-out, with the
figure of `Book2.tex:347-352` standing on `CB` — because its cell-granular conclusion names the
cells of *that* figure, and those cells are false on the other side
(`books/book-ii/repair-v2/RR08_II5Countermodel.lean`; `books/book-ii/DISCLOSED_DEVIATIONS.md`
entry 7).  So the canonical's stated domain is strictly smaller than the enunciation's: the
required-source-clause register (`books/book-ii/census/REQUIRED_SOURCE_CLAUSES.tsv`, line 20)
asks for `Btw A D B ∧ D ≠ C` and measures the canonical as not stating it (entry 8).  Until this
module the tree carried no theorem at the enunciation's own hypotheses; the derivability of the
unrestricted identity had been shown only by an external audit probe, which is not shipped
implementation.

This module states the source identity **for both unequal-cut orders at the source
assumptions**, and proves it from what the tree already has:

* `prop_II_5_mirror` — Euclid's figure drawn on `CA` instead of `CB`: the canonical's three
  conjuncts for `D` between `A` and `C`, with the two cells that are not designations of the
  enunciation named by *that* figure's straight-lines (`X : RectOn X C D D A`, `Y : SqOn Y D A`).
  It is `prop_II_5_construction` and `prop_II_5_composed` read with `A` and `B` exchanged —
  `Bisects C B A` is `Bisects C A B` backwards, the square on `CB` is the square on `CA` because
  `CB ≅ CA`, and the rectangle contained by `AD` and `DB` is the rectangle contained by `BD` and
  `DA` read from its next vertex (`rectOn_rot`) — with the one conjunct stated *of `R`* carried
  back across that rotation by `sumOf_rectOn_of_figEq` (`RectTransport.lean`), which is why the
  base is the canonical's, `[ElemAreaCN5] [ElemAreaHalves]` included.
* `prop_II_5_either_side` — **the source-facing member.**  Hypotheses exactly the register's
  rows: `Bisects C A B`, `Btw A D B`, `D ≠ C`; the three designations of the enunciation
  received as ∀-quantified figures; conclusion the enunciation's composed clause `SumOf Q [R, S]`
  (register line 21) and nothing else — no cell of either figure is named, because on each side
  the cells are different.  Proof: `unequal_cut_orientation` (`MidpointBridge.lean`) decides
  which side `D` is on; Euclid's side is `prop_II_5_composed`, the other is `prop_II_5_mirror`;
  the two auxiliary cells each route needs are *constructed* (`exists_rectOn`, `exists_sqOn`),
  never received.
* `prop_II_5_cells_either_side` — the cell-granular content with its case handling made
  explicit: on Euclid's side the canonical's two cell rows, on the other side the mirror's.
  This is the shape a general canonical would have; it is stated so that the relation between
  the oriented canonical and the enunciation is a theorem of the tree and not a prose claim.

**What is not done, and why.**  The canonical `prop_II_5` keeps `hD : Btw C D B` and its cell
rows byte-for-byte: the auditors' own ruling is that *"the asymmetric cell clauses must not
simply be generalized to the opposite order"* (they are false there, RR08), and the author's
ruling of 2026-09-12 narrowed the canonical to Euclid's figure for that reason.  What the
canonical *does* now take from this module is its third conjunct — `SumOf Q [R, S]` is
`prop_II_5_either_side` at Euclid's orientation — so the canonical's proof edges show the
source-facing member rather than merely citing it.  The 2026-09-12 ruling's rider that the
symmetric case is *"not to be attempted"* is superseded for this round by the author's
acceptance of PR03's postcondition (*"expose and justify the source identity for both
unequal-cut orders at source assumptions; reconcile the oriented canonical"*); the ruling's
ground — that the *cell* statement is false on the other side — is untouched and is what
`prop_II_5_mirror`'s different cells make visible.

**No new class, no new field, no axiom.**  Every binder below is one the canonical already
binds (`books/book-ii/repair-v2/RR02_BOUND_BASES.tsv`, row II.5); `elements-model/` carries an
instance of each.  Nothing under the Book I freeze is touched.  The audit at the foot pins every
theorem to the allowed axiom closure.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  Two readings of the same data -/

/-- A straight-line bisected at `C` is bisected at `C` read from its other end. -/
theorem bisects_symm {A B C : P} (h : Bisects C A B) : Bisects C B A :=
  ⟨ElemPlane.btw_symm h.1, segCong_flip_right (segCong_flip_left (segCong_symm h.2))⟩

/-- **Def. II.1's rectangle read from its next vertex.**  The rectangle contained by `XY` and
`ZW` is, as a figure, the rectangle contained by `ZW` and `XY`: rotate the vertex list by one.
The two lists are `Rot`-related, hence equal figures (`figEq_rot`, `Elements/Area.lean`). -/
theorem rectOn_rot {R : Fig P} {X Y Z W : P} (h : RectOn R X Y Z W) :
    ∃ R' : Fig P, RectOn R' Z W X Y ∧ Rot R R' := by
  obtain ⟨a, b, c, d, rfl, hr, hab, hbc⟩ := h
  refine ⟨[b, c, d, a], ⟨b, c, d, a, rfl, hr.rot, hbc, ?_⟩, ⟨[a], [b, c, d], rfl, rfl⟩⟩
  -- `cd ≅ ab ≅ XY`
  exact segCong_trans' (segCong_flip_left (segCong_symm hr.1)) hab

/-- The head of a sum may be replaced by an equal figure (the parts of a `SumOf` are compared
by `FigEq` already, so this is transitivity and nothing more). -/
theorem sumOf_congr_head [ElemArea P] {U p p' : Fig P} {ps : List (Fig P)}
    (h : SumOf U (p :: ps)) (hpp' : FigEq p p') : SumOf U (p' :: ps) := by
  obtain ⟨us, hd, hus⟩ := h
  match us, hus with
  | u :: us', ⟨h₁, h₂⟩ => exact ⟨u :: us', hd, figEq_trans h₁ hpp', h₂⟩

/-! ## §2  Euclid's figure drawn on the other half -/

/--
**Prop. II.5, the mirror figure: `D` between `A` and `C`.**  The canonical's three conjuncts
with the figure of `Book2.tex:347-352` described on `CA` instead of `CB`: the square on `CB`
(which is the square on `CA`, `hC`) is the four cells — the square on `DA`, the two rectangles
contained by `CD` and `DA`, the square on `CD`; the rectangle contained by `AD` and `DB` is the
gnomon's three cells; and the enunciation's composed clause.

Everything is the canonical's producers with `A` and `B` exchanged.  `R` is received as the
rectangle contained by `AD` and `DB` — the enunciation's own designation, in the same letters as
the canonical — and read from its next vertex as the rectangle contained by `BD` and `DA`
(`rectOn_rot`); the one conjunct stated *of `R`* is carried back across that rotation by
`sumOf_rectOn_of_figEq`, which is where `[ElemAreaCN5]` and `[ElemAreaHalves]` are consumed.
-/
theorem prop_II_5_mirror [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D C)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B)
    (X : Fig P) (hX : RectOn X C D D A)
    (Y : Fig P) (hY : SqOn Y D A) :
    SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X] ∧ SumOf Q [R, S] := by
  have hC' : Bisects C B A := bisects_symm hC
  have hD' : Btw C D A := ElemPlane.btw_symm hD
  -- the square on `CB` is the square on `CA`:  `CB ≅ CA`
  have hQ' : SqOn Q C A := sqOn_congr hQ (segCong_flip_right (segCong_symm hC.2))
  -- the rectangle contained by `AD` and `DB`, read from its next vertex
  obtain ⟨R', hR'₀, hrot⟩ := rectOn_rot hR
  have hR' : RectOn R' B D D A :=
    rectOn_congr hR'₀ (segCong_flip_right (segCong_refl D B)) (segCong_flip_right (segCong_refl A D))
  have hRR' : FigEq R R' := figEq_rot hrot
  have h := prop_II_5_construction B A C D hC' hD' R' hR' S hS Q hQ' X hX Y hY
  have hc := prop_II_5_composed B A C D hC' hD' R' hR' S hS Q hQ' X hX Y hY
  have hAD : A ≠ D := ne₁₂_of_btw hD
  have hDB : D ≠ B := ne₁₃_of_btw (btw_inner hD hC.1)
  exact ⟨h.1, sumOf_rectOn_of_figEq hAD hDB hR hRR' h.2, sumOf_congr_head hc (figEq_symm hRR')⟩

/-! ## §3  The enunciation at its own hypotheses -/

/--
**Prop. II.5 as enunciated — both unequal-cut orders, at the source assumptions.**

> "let any straight-line `AB` be cut---equally at `C`, and unequally at `D`.  I say that the
> rectangle contained by `AD` and `DB`, plus the square on `CD`, is equal to the square on `CB`."
> (`Book2.tex:343-345`)

Hypotheses: the register's rows for II.5 verbatim (`REQUIRED_SOURCE_CLAUSES.tsv`, lines 19-20)
— `Bisects C A B`, and `Btw A D B` with `D ≠ C`, which admits `D` on **either** side of `C`.
Conclusion: the composed clause (line 21), `SumOf Q [R, S]`.  No cell of either figure is
named: the cells are Euclid's figure's on one side and its mirror's on the other, and the
enunciation names neither.

Proof: `unequal_cut_orientation` (midpoint uniqueness, `MidpointBridge.lean`) places `D` on
`CB` or on `AC`; on `CB` this is `prop_II_5_composed`, on `AC` it is `prop_II_5_mirror`.  The two
auxiliary cells each producer needs are constructed here from the source-given points
(`exists_rectOn`, `exists_sqOn`; Props. 1.46 and 1.31), not received.
-/
theorem prop_II_5_either_side [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B) :
    SumOf Q [R, S] := by
  rcases unequal_cut_orientation hC hD hDC with hr | hl
  · -- Euclid's figure: `D` on `CB`
    obtain ⟨X, hX⟩ := exists_rectOn (ne₁₂_of_btw hr) (ne₂₃_of_btw hr)
    obtain ⟨Y, hY⟩ := exists_sqOn (ne₂₃_of_btw hr)
    exact prop_II_5_composed A B C D hC hr R hR S hS Q hQ X hX Y hY
  · -- the mirror figure: `D` on `AC`
    obtain ⟨X, hX⟩ := exists_rectOn (Ne.symm (ne₂₃_of_btw hl)) (Ne.symm (ne₁₂_of_btw hl))
    obtain ⟨Y, hY⟩ := exists_sqOn (Ne.symm (ne₁₂_of_btw hl))
    exact (prop_II_5_mirror A B C D hC hl R hR S hS Q hQ X hX Y hY).2.2

/--
**The cell-granular content with its case handling.**  At the source assumptions, `D` lies on
one side of `C` or the other (`unequal_cut_orientation`); on Euclid's side the canonical's two
cell rows hold for the cells of his figure, and on the other side the mirror's two rows hold for
the cells of the mirrored figure.  The two cell lists differ — `SqOn Y D B` against `SqOn Y D A`,
`RectOn X C D D B` against `RectOn X C D D A` — which is the exact reason the canonical could not
be stated at `Btw A D B` with one cell list (`RR08_II5Countermodel.lean`).
-/
theorem prop_II_5_cells_either_side [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemArea P]
    [ElemAreaCN5 P] [ElemAreaHalves P]
    (A B C D : P)
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)
    (R : Fig P) (hR : RectOn R A D D B)
    (S : Fig P) (hS : SqOn S C D)
    (Q : Fig P) (hQ : SqOn Q C B) :
    (Btw C D B ∨ Btw A D C) ∧
    (Btw C D B → ∀ X : Fig P, RectOn X C D D B → ∀ Y : Fig P, SqOn Y D B →
      SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X]) ∧
    (Btw A D C → ∀ X : Fig P, RectOn X C D D A → ∀ Y : Fig P, SqOn Y D A →
      SumOf Q [Y, X, X, S] ∧ SumOf R [Y, X, X]) :=
  ⟨unequal_cut_orientation hC hD hDC,
   fun hr X hX Y hY => prop_II_5_construction A B C D hC hr R hR S hS Q hQ X hX Y hY,
   fun hl X hX Y hY =>
     let h := prop_II_5_mirror A B C D hC hl R hR S hS Q hQ X hX Y hY
     ⟨h.1, h.2.1⟩⟩

/-! ## §4  Audit — every theorem above closes over the allowed axiom closure, no `sorryAx` -/

/-- info: 'Elements.BookII.bisects_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms bisects_symm

/-- info: 'Elements.BookII.rectOn_rot' does not depend on any axioms -/
#guard_msgs in
#print axioms rectOn_rot

/-- info: 'Elements.BookII.sumOf_congr_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumOf_congr_head

/-- info: 'Elements.BookII.prop_II_5_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5_mirror

/-- info: 'Elements.BookII.prop_II_5_either_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5_either_side

/-- info: 'Elements.BookII.prop_II_5_cells_either_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_II_5_cells_either_side

end BookII
end Elements
