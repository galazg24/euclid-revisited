module

public import Elements.Prelude

@[expose] public section


/-!
# The axiomatic base of the *Elements* track

This file contains **every assumption of the whole development**.  Nothing outside this file
asserts anything; every other file proves theorems *from* what is declared here.

Source: Euclid, *Elements*, Book I, in Fitzpatrick's Greek–English edition
(`vendor/fitzpatrick/Book01/Book1.tex`, pinned submodule).  Citations are by Euclid's own
numbering — `Post. 1`, `C.N. 3`, `Def. 1.15`, `Prop. 1.4` — never by line number into a
mutable file.

## The provenance blocks

Every assumption carries a block tag:

* **[BLOCK A]** — Euclid's own: a Postulate, a Common Notion, or the content of one of his
  Definitions.  Cited by number, with a concise English rendering quoted.
* **[BLOCK B]** — an assumption with **no ancestor in Euclid's text at all**: it renders no
  Postulate, Common Notion or Definition, *and* it renders no step of Euclid's own prose or
  diagram either.  It is a principle the text presupposes wholesale — here, a principle of
  magnitude comparison imported from the modern apparatus.  Per
  `workflow/08-foundation-design.md` §2 this block is **nearly empty** — Euclid, unlike the
  modern book of the `lean/` track, *states* his Common Notions.  It has exactly **two**
  members: `ElemPlane.seg_asymm` (the exclusivity half of magnitude comparison for segments),
  which the divergence report records as having "no Euclidean ancestor at all", and its angle
  analogue `ElemAngleCN5.angLt_asymm`, added at stage E6 for Prop. 1.7.  (Earlier
  text here said "at this stage … exactly one member".  That was true through stage E5; see
  the `ElemAngleCN5` doc-comment, which records the block going from one member to two.)
* **[BLOCK C]** — ours: what Lean needs where Euclid's prose or diagram *does* carry it.
  This block therefore includes every assumption that renders a **tacit step of Euclid's
  own reasoning**, whether or not an editor has already pointed the step out.  Every Block C
  field's doc-comment states **what Euclid does instead**.

**The B/C boundary, restated after the stage-E1 audit (finding F-3).**  The earlier wording
of Block B ("an addition made by an editor, *or* something Euclid uses constantly but states
nowhere, already identified as such in the literature/apparatus") was **not disjoint from
Block C**, and under it three fields tagged Block C would have qualified for Block B:
`line_unique` (Fitzpatrick's footnote at I.4: "Post. 1 implicitly assumes that the
straight-line joining two given points is unique"), `ElemSAS.sas` (his footnote at I.4: "the
application of one figure to another should be counted as an additional postulate") and
`ElemCircleCircle.circle_circle` (his footnote at I.1: "the assumption that the circles do
indeed cut one another should be counted as an additional postulate").  **It is the block
*definition* that has been corrected here, not the three placements**, because each of those
three renders a step Euclid himself performs — the tacit uniqueness inside Post. 1, his
superposition proof of I.4, his "where the circles cut one another" at I.1 — and Block C is
the block for exactly that.  An editor *observing* that a step is tacit does not make the
step someone else's assumption; Block B is for what has no such step behind it.  The
"exactly one member" count was true under the corrected criterion, and was **also** true
under the intended reading of the old one; what was not checkable was the old wording.  (The
count itself has since moved to two — see the bullet above — by the stage-E6 addition of
`angLt_asymm`, not by any change to the criterion.)
Recorded rather than quietly reworded, per the disclosure discipline.

## What is deliberately absent

* **No distance function.**  There is no `dist`, no `Len`, no map from point pairs to a
  magnitude of any kind.  Segments are compared by the four-place relation `SegCong`
  ("$AB$ is equal to $CD$") — which is literally how Euclid writes.  Angles likewise, by the
  six-place `AngCong`.  This is the entire reason this track exists; see
  `workflow/08-foundation-design.md` §1 and `elements/DESIGN.md`.
* **No segment-transfer axiom.**  Hilbert III.1 (`OrderedPlane.segment_construction` of the
  `lean/` track) is **not assumed**.  Euclid *proves* transfer (Props. 1.2, 1.3), and so does
  this track: see `Elements/BookI.lean`, theorem `segment_transfer`.  What is assumed instead
  is the strictly weaker circle-meets-ray-from-its-own-centre axiom (CR) below.
* **No ratio, no proportion, no area, no magnitude quotients.**  Book V's business; seam
  documented in `DESIGN.md`.
* **No `axiom` command anywhere.**  All assumptions are typeclass fields, so every theorem
  carries its assumptions in its own signature, and a model (an instance) can certify
  satisfiability — `#print axioms` structurally cannot; see `Elements/Model.lean`.
-/

namespace Elements

universe u

/-! ############################################################################
    # THE CORE CLASS: primitives, incidence, order, and the Common Notions
    #   for segments and angles.
    ############################################################################ -/

/--
The primitive notions of the *Elements*, with the axioms that can be stated before any
defined notion exists.  Fields are individually block-tagged; this class mixes Block A
(Post. 1, Post. 2, C.N. 1/2/3 for segments, C.N. 1 for angles), Block B (`seg_asymm`) and
Block C (order, separation, conventions), exactly as the corresponding core class of the
`lean/` track does, because the primitives all have to live in one class.

**On the primitives** (Block C, and a deliberate *anti-correspondence* with Euclid, per
doc 08 §2): Euclid's Defs. 1.1–1.7 ("a point is that of which there is no part", "a line is
a length without breadth", …) do not denote and cannot be formalized as definitions.  Point,
line, incidence, betweenness and the two congruence relations are therefore **primitive**.
Def. 1.4 (straight-line) is absorbed into `Line` itself: every `Line` of this development is
a straight-line; Euclid's curved lines (other than circles, which are defined objects here)
never occur in Book I.
-/
class ElemPlane (P : Type u) where
  /-- **[BLOCK C]** Primitive: straight-lines.  Euclid: Defs. 1.2–1.4, which do not denote;
  see the class doc-comment.  A line is *not* a set of points (that representation choice is
  what makes the Book XI plane-subtype instance possible later; doc 08 §7.3). -/
  Line : Type u
  /-- **[BLOCK C]** Primitive: "the point `A` lies on the line `l`".  Euclid never defines
  incidence; his Post. 1 and the diagrams carry it. -/
  On : P → Line → Prop
  /-- **[BLOCK C]** Primitive: `Btw A B C` — "`B` lies between `A` and `C`", strictly, so
  the three points are distinct and collinear.  **Euclid has no order axioms at all** (doc 08
  §2); he reads betweenness off the diagram.  Hilbert supplied them (his group II), and we
  take Hilbert's, below. -/
  Btw : P → P → P → Prop
  /-- **[BLOCK A]** (as a primitive; Euclid's "equality" of straight-lines).  `SegCong A B C D`
  — "the straight-line `AB` is equal to the straight-line `CD`".  Euclid's "equal" for
  segments is a primitive relation governed by the Common Notions; it is **not** derived from
  any measurement.  Congruence of segments in Hilbert's sense (his III.1–III.3 apparatus). -/
  SegCong : P → P → P → P → Prop
  /-- **[BLOCK A]** (as a primitive).  `AngCong A B C D E F` — "the angle `∠ABC` (at the
  vertex `B`) is equal to the angle `∠DEF` (at the vertex `E`)".  Euclid: Def. 1.8 (a plane
  angle is the inclination of two lines meeting one another and not lying in a straight-line)
  gives the *object*; "equal" for angles is again primitive, governed by the Common Notions.
  Indexed by three points, as Euclid's own notation `∠BAC` is.

  **Def. 1.8's non-degeneracy is NOT carried by this primitive** (stage-E1 audit, F-5, and
  deliberate).  `AngCong` is *total*: it is stated for collinear triples, for `A = B`, for
  `A = B = C`, so `angCong_rev` and `angCong_trans` do assert things about configurations
  that are not angles under Def. 1.8.  The "not lying in a straight-line" clause is carried
  instead by the `¬ Collinear` **side conditions of the consumers** (`ElemSAS.sas`,
  `IsRight`, every `prop_I_*` about angles).  No angle non-triviality field is assumed,
  because none has a consumer (lesson L15); the cost is that the two angle C.N.s are
  slightly more general than Euclid's. -/
  AngCong : P → P → P → P → P → P → Prop

  -- ================================================================ incidence
  /-- **[BLOCK A] Post. 1.**
  > "To draw a straight-line from any point to any point."
  Rendered as: for any two distinct points there is a line through both.  (Uniqueness is
  *not* in the Greek; it is the separate Block C field `line_unique` below.) -/
  post_1 : ∀ {A B : P}, A ≠ B → ∃ l : Line, On A l ∧ On B l
  /-- **[BLOCK C]** Two distinct points lie on at most one line.  Euclid does not state
  this; he *uses* it (e.g. tacitly at Prop. 1.4, "two straight-lines cannot contain an
  area"), and Fitzpatrick's own footnote at Prop. 1.1 records the cognate tacit assumption
  "that two straight-lines cannot share a common segment".  Hilbert I.2. -/
  line_unique : ∀ {A B : P} {l m : Line}, A ≠ B →
    On A l → On B l → On A m → On B m → l = m
  /-- **[BLOCK C]** Every line carries at least two distinct points (Hilbert I.3a).  Euclid
  does not state it; for him a line *is* an extended object (Def. 1.3: "the extremities of a
  line are points").  Consumed by the plane-separation toolkit (`sameSide_trans`, collinear
  case), which needs a point of a given line away from a given crossing point. -/
  line_two_points : ∀ l : Line, ∃ A B : P, A ≠ B ∧ On A l ∧ On B l

  -- ================================================================ order (Hilbert II)
  /-- **[BLOCK C]** Betweenness is symmetric in its outer arguments (Hilbert II.1).
  Euclid: diagrammatic. -/
  btw_symm : ∀ {A B C : P}, Btw A B C → Btw C B A
  /-- **[BLOCK C]** Betweenness is strict: the three points are pairwise distinct
  (Hilbert II.1).  Euclid: diagrammatic. -/
  btw_ne : ∀ {A B C : P}, Btw A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C
  /-- **[BLOCK C]** Points in a betweenness relation are collinear (Hilbert II.1).
  Euclid: diagrammatic. -/
  btw_collinear : ∀ {A B C : P}, Btw A B C → ∃ l : Line, On A l ∧ On B l ∧ On C l
  /-- **[BLOCK A] Post. 2.**
  > "To produce a finite straight-line continuously in a straight-line."
  Rendered ordinally: every segment `AB` can be produced beyond `B` (Hilbert II.2).
  **DISCLOSED DEVIATION.**  Expressed through the Block C primitive `Btw`, this is stronger
  than the Greek: on a sphere Post. 2 holds (a great circle can always be "produced") while
  strict betweenness with the Hilbert II axioms fails.  This strengthening is what makes
  Prop. 1.16 provable and is kept deliberately; cf. doc 08 §4.1's identical note on the old
  track's `ax:line_infinite` (which has no metric-free counterpart and is **dropped**; its
  role is played by this field plus the order axioms). -/
  btw_extend : ∀ {A B : P}, A ≠ B → ∃ C : P, Btw A B C
  /-- **[BLOCK C]** Of three distinct collinear points, at least one lies between the other
  two (Hilbert II.3, existence half).  Euclid: diagrammatic. -/
  btw_total : ∀ {A B C : P} {l : Line}, On A l → On B l → On C l →
    A ≠ B → B ≠ C → A ≠ C → Btw A B C ∨ Btw B A C ∨ Btw A C B
  /-- **[BLOCK C]** At most one of three points lies between the other two
  (Hilbert II.3, uniqueness half, in the form `Btw A B C → ¬ Btw B A C`). -/
  btw_asymm : ∀ {A B C : P}, Btw A B C → ¬ Btw B A C

  -- ================================================================ plane separation
  /-- **[BLOCK C]** Pasch's axiom (Hilbert II.4): a line meeting one side of a triangle,
  and none of its vertices, meets one of the other two sides.  Euclid: diagrammatic —
  whenever he says a line or circle "must" cut something.  Consumed here by the
  plane-separation toolkit (`Elements/Order.lean`). -/
  pasch : ∀ {A B C : P} {l : Line},
    ¬ (∃ m : Line, On A m ∧ On B m ∧ On C m) →
    ¬ On A l → ¬ On B l → ¬ On C l →
    (∃ X, On X l ∧ Btw A X B) →
    (∃ Y, On Y l ∧ Btw A Y C) ∨ (∃ Z, On Z l ∧ Btw B Z C)
  /-- **[BLOCK C]** A line has at most two sides: if `l` separates `A` from `B` and
  separates `A` from `C`, it does not separate `B` from `C`.  Euclid: diagrammatic ("on the
  same side").  Carried over in substance from the old track's `two_sides` (doc 08 §4.1).
  No consumer at stage E0; first expected consumers are the Prop. 1.5–1.7 configurations
  (recorded in REPORT-E0 §liveness, per lesson L3). -/
  two_sides : ∀ {l : Line} {A B C : P}, ¬ On A l → ¬ On B l → ¬ On C l →
    (∃ X, On X l ∧ Btw A X B) → (∃ Y, On Y l ∧ Btw A Y C) →
    ¬ (∃ Z, On Z l ∧ Btw B Z C)

  -- ================================================================ C.N.s for segments
  /-- **[BLOCK C]** `AB ≅ BA`: a segment does not depend on the order in which its endpoints
  are named.  Euclid never remarks it and uses it from Prop. 1.1 on ("`BC` is equal to `BA`
  … thus `CA` and `CB` are each equal to `AB`").  A convention forced by the notation, with
  C.N. 4 (things coinciding are equal) as the informal warrant — `AB` and `BA` coincide. -/
  segCong_rev : ∀ A B : P, SegCong A B B A
  /-- **[BLOCK A] C.N. 1** (for segments).
  > "Things equal to the same thing are also equal to one another."
  Stated in Euclid's own shape (two things equal to `AB` are equal to each other); with
  `segCong_rev` this makes `SegCong` an equivalence compatible with endpoint order —
  reflexivity, symmetry and transitivity are **derived** in `Elements/Basic.lean`, not
  assumed.  Hilbert III.2. -/
  segCong_trans : ∀ {A B C D E F : P},
    SegCong A B C D → SegCong A B E F → SegCong C D E F
  /-- **[BLOCK A] C.N. 2** (for segments, in the collinear form).
  > "If equal things are added to equal things then the wholes are equal."
  If `B` is on the segment `AC`, `B'` on `A'C'`, and the corresponding parts are equal, the
  wholes are equal.  This is Hilbert III.3, and it is strictly weaker than the old track's
  metric (M8) `|AB| + |BC| = |AC|`: no magnitude, no monoid (doc 08 §5.1). -/
  cn2_seg : ∀ {A B C A' B' C' : P}, Btw A B C → Btw A' B' C' →
    SegCong A B A' B' → SegCong B C B' C' → SegCong A C A' C'
  /-- **[BLOCK A] C.N. 3** (for segments, in the collinear form).
  > "If equal things are subtracted from equal things then the remainders are equal."
  Equal wholes minus equal initial parts leave equal remainders.  This is the exact step of
  Prop. 1.2: "`DL` is equal to `DG`, and within these `DA` is equal to `DB`; thus the
  remainder `AL` is equal to the remainder `BG` [C.N. 3]."  Not derivable from `cn2_seg`
  before segment transfer exists, hence a separate field — as it is a separate Common Notion. -/
  cn3_seg : ∀ {A B C A' B' C' : P}, Btw A B C → Btw A' B' C' →
    SegCong A B A' B' → SegCong A C A' C' → SegCong B C B' C'
  /-- **[BLOCK B]** *Exclusivity of segment comparison* — "less than" and "greater than"
  cannot both hold.  Reading `SegLt A B C D := ∃ E, Btw C E D ∧ SegCong A B C E`
  (Euclid's "the less is equal to a part of the greater"), this field says
  `SegLt A B C D → SegLt C D A B → False`, inlined so that it can be stated before `SegLt`
  is defined.

  **Provenance, and why Block B** (see REPORT-E0 §0.1, the headline finding of this stage):
  this is the *exclusivity half of magnitude trichotomy* — (M1) in the old track's
  numbering — which Euclid uses constantly and states nowhere, and which the divergence
  report records as having "no Euclidean ancestor at all".  Doc 08 §2 (Block B item 1)
  predicts that an (M1)/(M2) residue survives as an assumption "for the kinds where it is
  not derived"; the finding of stage E0 is that **segments themselves are such a kind at
  exactly one point**: Euclid's own proof of Prop. 1.2 needs it, to see that `A` falls
  *between* `D` and `L` (diagrammatically obvious, underivable before transfer — and
  transfer is what Prop. 1.2 is proving).  Its diagonal instance is **C.N. 5** ("the whole
  is greater than the part": no segment is congruent to a proper part of itself), and
  `SegCong → ¬ SegLt` is derived from it (`Elements/Basic.lean`), so C.N. 5 costs no
  separate field.  After Prop. 1.3, full trichotomy of segment comparison becomes derivable
  and *this* field's general form could in principle be revisited; see DESIGN.md §"Open
  questions".

  **STATED MORE GENERALLY THAN ANY CURRENT CONSUMER NEEDS — recorded, and deliberately
  NOT acted on** (stage-E1 audit, finding F-2).  The audit confirmed by machine that all
  three consumers instantiate this field at a **common origin** (`Basic.cn5_not_segLt_self`
  — the diagonal; `BookI` I.2's tacit step — origin `D`; `BookI` I.5-under-base's `Btw A B F`
  step — origin `A`), and that the restricted field
  `∀ {O X Y E F}, Btw O E Y → SegCong O X O E → Btw O F X → SegCong O Y O F → False`
  still yields `cn5_not_segLt_self`, `not_segLt_of_segCong` and the common-origin
  `segLt_asymm` — i.e. everything Props. I.1–I.5 use.  (The diagonal instance alone is
  *not* enough: I.2's `Btw D L A` branch genuinely needs the common-origin form.)

  **NARROWING IT IS PROHIBITED AT THIS STAGE, and the prohibition is not a preference.**
  `workflow/08-foundation-design.md` (post-E0 addendum, §6.2) is binding: do not narrow the
  field to I.2's own configuration, and do not add a second narrower field alongside it.
  The reason is circularity, not taste: the derivation that would justify a weaker form
  runs through full trichotomy, which becomes derivable only after I.2/I.3 — and I.2 is
  exactly the proof this field exists to unblock.  Generality now is what *avoids* the
  circularity; it is not a temporary stand-in for something narrower.  The audit finding is
  therefore recorded here as a **standing item for the post-I.3 stage**, which may then
  check whether the general form is derivable from the restricted one, with no circularity.
  Anyone reaching for the restricted form before that point should read this paragraph as a
  stop sign. -/
  seg_asymm : ∀ {A B C D E F : P},
    Btw C E D → SegCong A B C E → Btw A F B → SegCong C D A F → False

  -- ================================================================ C.N.s for angles
  /-- **[BLOCK C]** `∠ABC ≅ ∠CBA`: an angle does not depend on the order in which its arms
  are named.  Euclid's notation presupposes it.  The angle analogue of `segCong_rev`. -/
  angCong_rev : ∀ A B C : P, AngCong A B C C B A
  /-- **[BLOCK A] C.N. 1** (for angles).
  > "Things equal to the same thing are also equal to one another."
  Same shape as `segCong_trans`; reflexivity, symmetry, transitivity derived. -/
  angCong_trans : ∀ {A B C D E F G H I : P},
    AngCong A B C D E F → AngCong A B C G H I → AngCong D E F G H I

  -- ------------------------------------------------------------------------------------
  -- *** RESERVED — the gap ledger of Props. 1.5 onwards adds fields HERE. ***
  -- Known deferred candidates, deliberately NOT added yet because their exact form must be
  -- settled at their point of use (lesson L15), each with its designated stage:
  --   * C.N. 2 / C.N. 3 for ANGLES (adjacent-angle additivity) — designated first consumer
  --     I.13.  RESOLVED NEGATIVELY at stage E3: I.13 was proved without any such field and
  --     none was added; `supplements_cong` (`Elements/BookI_13_15.lean`) gets from SAS,
  --     segment transfer and `arm` what Euclid gets by adding angles.  See that file's
  --     header (the paragraph beginning "Likewise the gap ledger") and `supplements_cong`'s
  --     own doc-comment, §"What replaces angle addition".  No consumer has appeared since.
  --   * the figure-equality layer (FigEq, C.N. 1–5 for figures) — designated first consumer
  --     I.35.  ARRIVED, as `class ElemArea` below, but one proposition earlier than
  --     designated: the first consumer is `prop_I_34_diagonal_halves`
  --     (`Elements/BookI_35_38.lean`), the I.34 half-clause that feeds I.35 and I.37.
  --     Earlier still, the layer's own derived lemmas in `Elements/Area.lean` consume it.
  -- Resolved at stage E2: the angle-comparison layer — `ElemAngleArm` and `ElemAngleCN5`
  -- below, in their own classes (they mention the *defined* notions `OnRay` and `AngLt`,
  -- so they cannot be fields here; and keeping them out of `ElemPlane` is what preserves
  -- `Model.dotPlane` as the project's permanent negative guard).  The two candidates that
  -- were expected alongside them — `AngLt` transitivity and `AngLt`-vs-`AngCong`
  -- exclusivity — are NOT fields: exclusivity is DERIVED (`Basic.not_angLt_of_angCong`),
  -- and transitivity had no live consumer at the time.  It has since acquired one, and is
  -- still not a field because it too turned out to be DERIVED: `angLt_trans` is a THEOREM
  -- (`Elements/BookI_21_24_25.lean`), consumed three times in that same file, all inside
  -- `prop_I_21_angle`'s proof.  See the `ElemAngleCN5` doc-comment.
  -- Resolved at stage E1a: SAS, the Block C surrogate for C.N. 4 (superposition, Prop. 1.4)
  -- — its own class `ElemSAS` below, WITHOUT Euclid's area clause (disclosed there).
  -- ------------------------------------------------------------------------------------

/-- The type of lines of the plane `P`. -/
abbrev Line (P : Type u) [E : ElemPlane P] : Type u := E.Line

export ElemPlane (On Btw SegCong AngCong)

/-! ############################################################################
    # DEFINITIONS
    #
    # Everything Euclid *defines* rather than assumes — insofar as it denotes.
    # No assumptions here.  Defs. 1.1–1.7 do not denote (primitives, above);
    # DESIGN.md carries the full per-definition disposition table.
    ############################################################################ -/

section Defs

variable {P : Type u} [ElemPlane P]

/-- Three points lie on a common line.  (Euclid has no word for this; the notion is implicit
in "lying in a straight-line", Def. 1.8.) -/
def Collinear (A B C : P) : Prop := ∃ l : Line P, On A l ∧ On B l ∧ On C l

/-- `X` lies on the ray from `A` through `B` (`A` the origin, included; `B` included).
The four disjuncts are pairwise exclusive because `Btw` is strict.

**Do not "simplify" this definition.**  The `X = B` disjunct is the one whose omission made
the *old* track's axiom base inconsistent (AUDIT-L1 F-1 CRITICAL, `lean/DESIGN.md` §0); the
definition is carried over here in its repaired form, and the old track's history note
applies verbatim. -/
def OnRay (A B X : P) : Prop := X = A ∨ X = B ∨ Btw A X B ∨ Btw A B X

/-- "`A` and `B` lie on the same side of the line `l`."  Defined from betweenness, so that
`two_sides` and `pasch` are the *only* assumptions about sides.  Euclid uses "on the same
side" from Post. 5 and Prop. 1.7 onwards and never defines it. -/
def SameSide (l : Line P) (A B : P) : Prop :=
  ¬ On A l ∧ ¬ On B l ∧ ¬ ∃ X, On X l ∧ Btw A X B

/-- "The line `l` separates `A` from `B`": both off `l`, and the segment `AB` crosses `l`.
The classical complement of `SameSide` for points off `l`. -/
def Sep (l : Line P) (A B : P) : Prop :=
  ¬ On A l ∧ ¬ On B l ∧ ∃ X, On X l ∧ Btw A X B

/-- Euclid's "less than" for segments: `AB` is equal to a *part* of `CD` — there is a point
`E` strictly between `C` and `D` with `AB ≅ CE`.  A **definition**, not a primitive: C.N. 5
("the whole is greater than the part") makes `Btw C E D → SegLt C E C D` definitional, and
its substantive content is the `seg_asymm` field (doc 08 §3.2). -/
def SegLt (A B C D : P) : Prop := ∃ E, Btw C E D ∧ SegCong A B C E

/-- `X` lies in the *interior* of the angle `∠ACB` (vertex `C`): on the same side of the
line `CA` as `B`, and on the same side of the line `CB` as `A`.  Quantifying over all lines
through the two points keeps the definition free of `line_unique`; when that field is used
the readings coincide.  (Carried over verbatim from the old track, doc 08 §4.1.) -/
def InteriorAngle (A C B X : P) : Prop :=
  (∀ l : Line P, On C l → On A l → SameSide l X B) ∧
  (∀ m : Line P, On C m → On B m → SameSide m X A)

/-- Euclid's "less than" for angles: `∠abc < ∠def` iff a congruent copy of `∠abc` sits
inside `∠def` on the arm `ed` — there is `X` interior to `∠def` with `∠abc ≅ ∠deX`.
A definition, not a primitive (doc 08 §3.2). -/
def AngLt (a b c d e f : P) : Prop :=
  ∃ X, InteriorAngle d e f X ∧ AngCong a b c d e X

/-- **Def. 1.15/1.16, and the collapsing compass.**
> "A circle is a plane figure contained by a single line such that all of the straight-lines
> radiating towards it from one point amongst those lying inside the figure are equal to one
> another" (Def. 1.15); "and the point is called the center of the circle" (Def. 1.16).

A circle is represented by its centre and **a point it passes through** — not by a centre
and a "radius", because there is no magnitude for a radius to be.

**DISCLOSED READING (doc 08 §5.2, binding).**  Post. 3's "with any center and radius
(διαστήματι)" is read as the **collapsing** compass: the radius of every constructible
circle is a segment *emanating from its own centre*.  Verified against the source: every
circle drawn in Props. 1.1–1.3 is of this form (`centre B, radius BC`; `centre D, radius
DG`; `centre A, radius AD`).  Under the transferring reading, Prop. 1.2 would be pointless —
it exists precisely to simulate transfer with a collapsing compass — and this track's
central theorem (`segment_transfer`) would be an axiom in disguise. -/
structure Circle (P : Type u) [ElemPlane P] where
  /-- The centre (Def. 1.16). -/
  center : P
  /-- A point the circle passes through; `center`–`through` is the radius, as a segment. -/
  through : P
  /-- The radius is a genuine straight-line (Def. 1.15's radiating lines are lines). -/
  ne : through ≠ center

/-- Def. 1.15: `X` lies on the circle `K` iff the segment from the centre to `X` is equal
to the radius segment. -/
def Circle.Mem (K : Circle P) (X : P) : Prop :=
  SegCong K.center X K.center K.through

/-- `X` lies inside the circle `K` (Def. 1.15 speaks of "points lying inside the figure"):
`X` is the centre, or the segment centre–`X` is less than the radius, in the witnessed
`SegLt` sense. -/
def Circle.Inside (K : Circle P) (X : P) : Prop :=
  X = K.center ∨ SegLt K.center X K.center K.through

/-- `X` lies outside the circle `K`: the radius is less than the segment centre–`X`. -/
def Circle.Outside (K : Circle P) (X : P) : Prop :=
  SegLt K.center K.through K.center X

/-- **Def. 1.20** (the equilateral clause): a triangle with its three sides equal.
`Equilateral A B C` says `AB ≅ BC ≅ CA`; being a *triangle* at all (Def. 1.19, "contained
by three straight-lines") is the separate non-collinearity condition, carried explicitly by
Prop. 1.1's statement. -/
def Equilateral (A B C : P) : Prop := SegCong A B B C ∧ SegCong B C C A

/-- **Def. 1.10**: "when a straight-line stood upon a straight-line makes adjacent angles
equal to one another, each of the equal angles is a right-angle."  `IsRight A B C` says
`∠ABC` is right: producing `AB` beyond `B` to some `D`, the adjacent angles `∠ABC` and
`∠DBC` are equal.  The non-collinearity conjunct is Def. 1.8's requirement that the two
lines of an angle are "not lying in a straight-line".

**WEAKER THAN Def. 1.10, which strengthens Post. 4** (stage-E1 audit, F-4).  Euclid speaks
of *the* adjacent angles made by the straight-line standing on the other, i.e. universally;
this definiens uses `∃ D`.  A weaker definiens is easier to satisfy, and `IsRight` occurs in
*hypothesis* position in `ElemAngles.post_4`, so `post_4` is a **stronger** assumption than
Euclid's Post. 4.  `∀` and `∃` coincide only given arm-invariance of `AngCong`, which this
base lacks — which is precisely why `∃` was chosen.  A forced choice, not an oversight;
it was flagged "re-examine at I.11/I.13, when `post_4` acquires its first consumer".  **Both
halves of that flag have since resolved.**  Arm-invariance was promoted from a named
hypothesis (see `prop_I_5_under_base`) to the field `ElemAngleArm.arm` at stage E2.  And
`post_4` did *not* acquire its first consumer at I.11/I.13 — both were proved without it
(`Elements/BookI_13_15.lean`, §"Liveness FINDING") — but at **I.31**, `prop_I_31`
(`Elements/BookI_30_34.lean`; two calls inside its proof), which compares the two independently
constructed right angles of a dropped and an erected perpendicular.  The `∃`-versus-`∀`
choice recorded above was re-examined there and stands. -/
def IsRight (A B C : P) : Prop :=
  ¬ Collinear A B C ∧ ∃ D : P, Btw A B D ∧ AngCong A B C D B C

/-- **Def. 1.23**: "Parallel lines are straight-lines which, being in the same plane, and
being produced to infinity in each direction, meet with one another in neither."  The
production is implicit in `Line` being the whole line.  No consumer at stage E0; stated
because Post. 5 is stated and its consumers (I.27 ff.) will need it. -/
def Parallel (g h : Line P) : Prop := g ≠ h ∧ ¬ ∃ X : P, On X g ∧ On X h

end Defs

/-! ############################################################################
    # BLOCK C — DIMENSION
    ############################################################################ -/

/--
**[BLOCK C]** There exist three non-collinear points.

Euclid states no such axiom: his propositions are conditional on given data, and the plane
itself is presupposed.  What forces the field is not any *statement* of Book I but the
**order toolkit**: the derivations of the compound betweenness laws (`Elements/Order.lean`)
run through Pasch with an auxiliary line, which needs a point off a given line.  Hilbert
I.3b / I.8-planar.  Kept in its own class so that (a) every theorem consuming it says so,
and (b) the one-dimensional ruler model (`Elements/Model.lean`) can instantiate everything
else and remain a genuine semantic guard for it.
-/
class ElemDim (P : Type u) [ElemPlane P] : Prop where
  /-- Three distinct points not on one line. -/
  three_noncollinear : ∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C

/-! ############################################################################
    # BLOCK A — POSTULATE 4, with the angle-order axiom it will need
    ############################################################################ -/

/--
The angle-order layer: Post. 4, and crossbar.  A separate class (mirroring the old track's
`OrderedPlane`) because these fields need the *defined* notions `IsRight` and
`InteriorAngle`, which cannot be referred to from inside `ElemPlane` — and so that a
theorem's signature records whether it consumed angle-order reasoning at all.  **No
consumer at stage E0**; recorded in REPORT-E0 §liveness per lesson L3.

**First consumers, as they actually turned out** (this list was a prediction at E0 and is
here replaced by the fact):

* `post_4` — `prop_I_31` (`Elements/BookI_30_34.lean`; two call sites inside its proof, and
  its doc-comment records "First consumer of `ElemAngles.post_4` in this repository").
  The E0 prediction was I.11/I.13; I.13 was completed without it — indeed no declaration in
  `Elements/BookI_13_15.lean` takes `[ElemAngles P]` at all — and that file's
  §"Liveness FINDING" records it and asks for the re-designation that `prop_I_31` supplied.
* `crossbar` — `prop_I_7_dichotomy` (`Elements/BookI_07.lean`, stage E6; one call inside its
  own proof, and two more in the same file, which `prop_I_7`'s "Consumes" paragraph totals
  as "crossbar, three times").  The E0 prediction was "I.5 ff."; I.5 was completed
  without crossbar, the designation was then moved to the I.9/I.10 bisection block and I.9
  through I.12 were *also* completed without it — which is why they carry no
  `[ElemAngles P]` (`Elements/BookI_09_12.lean`, header and its liveness finding).  It was
  I.7, reached at E6,
  that finally consumed it.

  **Beware of two later files that contradict this.**  `Elements/BookI_16_18.lean`'s
  liveness note (stage E7) said crossbar still had no consumer — it now corrects itself in
  place — and `Elements/BookI_18_21.lean`'s header and its quoted stage-E10 text claim
  `prop_I_18` is its *first* consumer.  Both are stale: `BookI_07.lean` is strictly upstream of both
  (`BookI_18_21 ← BookI_16_18 ← BookI_07 ← BookI`).  `prop_I_18` is the first consumer at
  which crossbar is *essential to a numbered proposition's own argument*, which is the
  defensible version of that file's claim, but it is not the first consumer.

Both predictions were wrong, and in both cases the development recorded the miss where the
proposition was proved rather than here.  Anything written above about *expected* consumers
is an E0 artefact; the two bullets are the checkable claims.
-/
class ElemAngles (P : Type u) [ElemPlane P] : Prop where
  /-- **[BLOCK A] Post. 4.**
  > "All right-angles are equal to one another." -/
  post_4 : ∀ {A B C D E F : P}, IsRight A B C → IsRight D E F → AngCong A B C D E F
  /-- **[BLOCK C]** *Crossbar*: a ray from the vertex into the interior of an angle meets
  the opposite side.  Euclid: diagrammatic (first at Prop. 1.5's configuration).  Carried
  over verbatim from the old track's `OrderedPlane.crossbar` (doc 08 §4.1) — it was already
  metric-free. -/
  crossbar : ∀ {A B C D : P}, InteriorAngle A C B D →
    ∃ X : P, Btw A X B ∧ OnRay C D X

/-! ############################################################################
    # THE ANGLE-COMPARISON LAYER (stage E2)
    #
    # Two classes, each with exactly one field, settled at stage E2 with their
    # then-visible consumers (I.5, I.6, I.7, I.13, I.16).  That list is a
    # snapshot, not an inventory: consumers have accumulated since, through
    # I.14, I.19, I.24, I.26, I.29, I.32 and the I.46/I.47 diagram lemmas.
    # The signatures are the ledger.  What is DERIVED rather
    # than assumed is in `Elements/Basic.lean` (§ "C.N. 5 for angles") and
    # `Elements/Order.lean` (`angLt_of_btw`); the derivations are listed in the
    # `ElemAngleCN5` doc-comment below.
    #
    # WHY TWO CLASSES AND NOT ONE.  The same granularity rationale as (CR)/(CC),
    # and here it is load-bearing for the *semantic* ledger rather than for the
    # signatures: `Model.dotPlane` (the one-point, all-`True`-`AngCong` model)
    # SATISFIES `ElemAngleArm` and REFUTES `ElemAngleCN5`.  Bundled into one
    # class, that refutation would mask the fact that `arm` is satisfied there
    # for wholly degenerate reasons.  Kept apart, `Elements/Model.lean` can
    # state each field's guard status exactly — `dotAngleArm` (an instance) and
    # `dot_no_cn5_ang` (a refutation).
    #
    # WHY NOT `ElemPlane`.  Both fields mention defined notions (`OnRay`,
    # `AngLt`), which `ElemPlane` cannot see.  Independently: `ElemAngleCN5` is
    # FALSE on `dotPlane`, so making it an `ElemPlane` field would delete the
    # one-point model — i.e. delete the permanent negative guard that the
    # stage-E1 audit installed.  A guard is not something to spend.
    ############################################################################ -/

/--
**[BLOCK C]** *Arm-invariance of `AngCong`*: moving a defining point along an arm, away
from the vertex, names the same angle.

**What Euclid does instead**: he does not remark it at all — his `∠ABC` names the angle
between two *straight-lines*, and which point of each line he writes is beneath notice.
He uses it constantly: at Prop. 1.5 his `F` is taken "at random" on `BD` and the angle
`∠FAG` is called "common"; at the end of the same proof `∠FBC` is silently `∠CBD`; at
Prop. 1.16 the exterior angle `∠ECD` is silently `∠ACD` (`E` is the bisection point of
`AC`).  Here `AngCong` is a relation on *points*, so the step has to be asserted.  The
relational analogue of the old track's `angle_ray_invariant` (doc 08 §4.1).

**Necessity — not derivable from `ElemPlane + ElemSAS + ElemDim + ElemAngles`.**  Read
`AngCong A B C D E F` in the Cartesian plane as "the angles are equal **and** the two
unordered pairs of leg-lengths `{|BA|,|BC|}`, `{|ED|,|EF|}` agree".  That reading is an
equivalence relation and is invariant under naming order, so `angCong_rev` and
`angCong_trans` hold; SAS holds, because congruent triangles do have matching legs at
corresponding vertices; every other field is untouched (none mentions `AngCong` except in
`AngLt`, and interiors are unaffected).  But arm-invariance fails outright: `∠XVY` and
`∠X'VY` carry different leg pairs whenever `|VX| ≠ |VX'|`.  So no derivation exists, and
the field is necessary rather than convenient.  (A Lean model of this is out of reach
until the 2-D Cartesian model lands; recorded as prose, per the disclosure discipline, and
flagged in `Elements/Model.lean`'s least-supported-surface list.)

**Weakest form that serves the consumers.**  Only the *first* arm moves; moving the second
follows by `angCong_rev` (twice).  No non-degeneracy premise: `AngCong` is deliberately
total in this base (see `ElemPlane.AngCong`'s doc-comment), and the sibling angle C.N.
fields `angCong_rev`/`angCong_trans` are total for the same reason.  This is exactly the
shape proved sufficient as the named hypothesis `arm` of `prop_I_5_under_base` (stage E1a)
and `prop_I_6_cut_absurd` (stage E1b2), per the lesson-L5 protocol; stage E2 promotes it.

**First consumer**: `prop_I_5_under_base` (Prop. 1.5, under-base clause).  Further
consumers: `prop_I_6_cut_absurd` (Prop. 1.6), Prop. 1.13 — where it also settles the
`∃`/`∀` gap disclosed at `IsRight` (F-4), since with arm-invariance the two readings of
Def. 1.10 coincide — and Prop. 1.16.
-/
class ElemAngleArm (P : Type u) [ElemPlane P] : Prop where
  /-- **[BLOCK C]** Arm-invariance.  See the class doc-comment. -/
  arm : ∀ {V X Y X' : P}, OnRay V X X' → X' ≠ V → AngCong X V Y X' V Y

/--
**[BLOCK B] Exclusivity of angle comparison — ASYMMETRY of `AngLt`.**

No two angles are each less than the other.  The exact angle analogue of the Block B
segment field `seg_asymm`, and — like it — a principle of magnitude comparison that Euclid
uses without ever stating.

**Its DIAGONAL is Euclid's own C.N. 5 for angles** ("and the whole is greater than the
part": no angle is less than itself), which he cites by number at exactly the points it is
consumed here (Prop. 1.6: "the lesser to the greater; the very notion is absurd [C.N. 5]",
and again twice at Prop. 1.7).  The diagonal is *not* a separate assumption: it is the
theorem `ElemAngleCN5.cn5_ang` immediately below, `angLt_asymm h h`, and every consumer
written against the diagonal form (`Basic.not_angLt_of_angCong`, `prop_I_6_cut_absurd`,
`prop_I_6`, `prop_I_14`) is unchanged by the strengthening.

**Why the strengthening, and what it costs (stage E6).**  The diagonal alone does not
close Prop. 1.7.  I.7's reductio produces two `AngLt`s at **different vertices**, each the
converse of the other (`∠CDB < ∠DCA` and `∠DCA < ∠CDB`); nothing but exclusivity kills that
pair.  Euclid gets there with C.N. 5 *plus* an unstated transitivity of "greater than"
(his "thus `CDB` is much greater than `DCB`"); this development trades his two silent
principles for one.  The cost is disclosed rather than hidden: full exclusivity has **no
Euclidean ancestor**, so this field moves from Block A to **Block B**, and Block B goes
from one member (`seg_asymm`) to two.

**Asymmetry, not transitivity — and the difference is load-bearing.**  `AngLt`
transitivity plus the diagonal implies asymmetry, so transitivity is strictly stronger;
and transitivity demands transporting an interior ray into a *congruent* angle, i.e. angle
transfer (Hilbert III.4), which this track must not assume because Euclid **proves** it
(Prop. 1.23).  Asymmetry transports nothing — it is a pure exclusivity principle, the same
species as `seg_asymm`.  `REPORT-E1b2.md`'s list of what I.7 needs named transitivity; that
was wrong, and asymmetry is what I.7 actually consumes.  The right-hand substitution
`AngLt a b c d e f → AngCong d e f g h i → AngLt a b c g h i` is **unassumed**, and I.7's
`AngLt` tokens are chosen so that it is never wanted.

**CORRECTION — "underivable" was the word here, and it is false.**  This clause used to read
"remains **unassumed and underivable**".  *Unassumed* is true: no field of any class in this
file states it.  *Underivable* is refuted by `angLt_congr_right`
(`Elements/BookI_AngTri0.lean`, stage E12), which proves exactly that implication, and by
its corollary `angLt_trans` (`Elements/BookI_21_24_25.lean`).

**The argument above is not withdrawn, because it is an argument about a different route.**
Transporting the interior *witness* — being handed a ray inside the congruent angle and having
to identify it as the copy — is a **recognition** problem, and recognition really does want
Hilbert III.4's uniqueness clause, which `prop_I_23` does not deliver.  That reasoning is
sound on its own terms and is worth keeping.  What it missed is that recognition is
unnecessary: the witness can be **built**.  Lay off congruent sides on the arms of the target
angle by *segment* transfer (Prop. 1.3, whose target ray is fully determined), carry the
crossbar point across by C.N. 2 for segments, and read the copied angle off SAS.  No ray is
ever recognised; one is constructed.  See `angLt_congr_right`'s doc-comment for the full
derivation, and `Elements/BookI_21_24_25.lean`'s header, which calls the older reading "too
pessimistic".

**What this does and does not disturb.**  It does *not* disturb the choice made above:
`angLt_asymm` is still what Prop. 1.7 consumes, still Block B, and still not derivable from
the diagonal alone.  It *does* raise a question this comment does not answer, and which is the
author's: `angLt_trans` is now a theorem whose proof (`Elements/BookI_21_24_25.lean`)
does **not** invoke `angLt_asymm`, so "transitivity plus the diagonal implies asymmetry" —
stated two sentences above as the reason transitivity would be *stronger* — now runs the
other way as an argument that the Block-A diagonal (Euclid's own C.N. 5 for angles) might
suffice where full Block-B exclusivity is assumed.  Whether the strengthening is still needed
is a design decision, is **not** settled here, and would require a dependency check that
`angLt_trans`'s own transitive closure is free of `angLt_asymm`.

**Necessity — honest status** (`no derivation; no counter-model`).  Proof-theoretically
there is no route: the two `AngLt`s of I.7's reductio live at different vertices, and the
base relates an interior ray at one vertex to one at another only through a congruence of
the whole angles, i.e. angle transfer again.  Semantically no counter-model was built:
coarsening `AngCong` in a Cartesian plane so as to refute asymmetry immediately refutes the
*diagonal* too, so any separating model must have a non-measure-determined `AngCong` — a
non-standard Hilbert plane, out of reach here.  Recorded, per the disclosure discipline,
exactly as `Model.lean`'s least-supported-surface list already records `ElemAngleArm`.

**What the diagonal already gave, and still gives** (unchanged by the strengthening):

* `Basic.angLt_congr_left` — a congruent angle may replace the *lesser* side of `<`
  (this one needs nothing at all: it is `AngCong` transitivity under the `∃`), and
* `Basic.not_angLt_of_angCong` — **`AngLt`-vs-`AngCong` exclusivity, DERIVED**, the fourth
  of the five stage-E2 candidates,

follow.  Two further derived facts need no assumption whatever, being consequences of the
*definition* of `AngLt` (the same way `Btw C E D → SegLt C E C D` is definitional):

* `Basic.cn5_angLt_of_interior` — **the CONFIGURATION form of C.N. 5, the fifth candidate:
  a ray interior to an angle makes the part less than the whole.  DERIVED, not assumed.**
* `Order.angLt_of_btw` — its working form: a point of a triangle's base makes, at the
  opposite vertex, an angle less than the whole.

Prop. 1.16, checked at stage E2 against Fitzpatrick, needs **neither** asymmetry nor
transitivity: its "`ECD` is greater than `ECF`" is the configuration form (derived) and its
"thus `ACD` is greater than `BAE`" is left-substitution (derived) plus arm-invariance.

**First consumer** (of the diagonal): `Basic.not_angLt_of_angCong`
(`Elements/Basic.lean`), the derived exclusivity lemma; the first *proposition-level*
consumer is `prop_I_6_cut_absurd` (Prop. 1.6), which is what this line used to say without
the qualifier.  **First consumer of the strengthening**: the helper `prop_I_7_ns_chain`
(`Elements/BookI_07.lean`), and with it `prop_I_7_s_chain`, both feeding
`prop_I_7` (all three in that file) — its two configuration branches end on `angLt_asymm`, and nothing else
in I.1–I.16 uses it.  Later consumers exist (I.19, I.32, the I.47 diagram lemmas), so
`prop_I_7` is the strengthening's first consumer but not its only one.

**Semantic status (read this before trusting it).**  This field is what finally **refutes
the one-point, all-`True`-`AngCong` reading**: `Model.dot_no_cn5_ang`, whose witness
`Model.dot_angLt_self` refutes the diagonal and hence, fed twice, asymmetry — so the
strengthening does **not** spend the stage-E2 negative guard.  Before stage E2 only
`ElemDim` and `ElemAngles.crossbar` excluded `dotPlane`; this is the first *purely
angular* field to do so, and it does it without any dimension assumption.  It has,
however, **no non-vacuous positive model in this repository** — on the ruler it holds
vacuously (`InteriorAngle` is uninhabited there) — so it joins the least-supported-surface
list in `Elements/Model.lean` until the 2-D model lands.
-/
class ElemAngleCN5 (P : Type u) [ElemPlane P] : Prop where
  /-- **[BLOCK B]** Exclusivity of angle comparison: no two angles are each less than the
  other.  Its diagonal is Euclid's C.N. 5 for angles (`ElemAngleCN5.cn5_ang`, a theorem).
  See the class doc-comment. -/
  angLt_asymm : ∀ {a b c d e f : P}, AngLt a b c d e f → AngLt d e f a b c → False

/-- **[BLOCK A] C.N. 5 for angles, diagonal form — a THEOREM since stage E6.**
> "And the whole [is] greater than the part."

No angle is less than itself.  This was the single field of `ElemAngleCN5` up to stage E5;
it is now the diagonal instance `angLt_asymm h h` of that class's strengthened field, and
is kept under its own name, with its own statement, so that every consumer written against
C.N. 5 proper (`Basic.not_angLt_of_angCong`, `prop_I_6_cut_absurd`, `prop_I_6`,
`prop_I_14`) continues to cite the Common Notion and not the Block B principle above. -/
theorem ElemAngleCN5.cn5_ang {P : Type u} [ElemPlane P] [ElemAngleCN5 P] {X Y Z : P} :
    ¬ AngLt X Y Z X Y Z := fun h => ElemAngleCN5.angLt_asymm h h

/-! ############################################################################
    # BLOCK C — SAS, THE SURROGATE FOR C.N. 4 (SUPERPOSITION)
    ############################################################################ -/

/--
**The side–angle–side congruence criterion (Prop. 1.4), taken as an assumption** — the
Block C surrogate for **C.N. 4**, which Euclid *states* ("Things coinciding with one
another are equal to one another") but which is not formalizable as stated: it quantifies
over "things which coincide", and coincidence of a *moved* figure with another is exactly
what this language lacks — there is no group of motions here and no way to say "apply the
triangle to the triangle".

**What Euclid does instead** (his proof of Prop. 1.4, recorded here as the informal
justification and NOT as a formal proof): apply triangle `ABC` to triangle `DEF` — place
`A` on `D` and the straight-line `AB` on `DE`; then `B` coincides with `E` because
`AB ≅ DE`; the line `AC` falls on `DF` because `∠BAC ≅ ∠EDF`, and `C` coincides with `F`
because `AC ≅ DF`; hence the base `BC` coincides with the base `EF` (else "two
straight-lines will encompass an area", the tacit uniqueness of Post. 1 = our
`line_unique`) and is equal to it **[C.N. 4]**, and likewise the whole triangle and the
remaining angles **[C.N. 4]**.  Fitzpatrick's own footnote at Prop. 1.4: *"The
application of one figure to another should be counted as an additional postulate."*
This field is that additional postulate, in the shape Hilbert gave it (his III.5), which
is also the old track's decision (doc 08 §5.3 weighs and rejects the alternatives: a
motion layer assumes strictly more than SAS, re-derives it as its first corollary, and
has no ancestor in the text; the area-coincidence route yields nothing about sides or
angles).

**THE FIELD OMITS EUCLID'S FIGURE-EQUALITY CLAUSE; THE REPOSITORY DOES NOT.**  Euclid's
Prop. 1.4 concludes, in addition, "the triangle will be equal to the triangle" — equality of
*figures*.  That clause is not in this field and cannot be: `Fig` and `FigEq` are declared
further down this same file, and `ElemSAS` is deliberately a class of its own (see the
paragraph below on granularity) so that a signature discloses whether the superposition
surrogate was consumed.  `prop_I_4` (`Elements/BookI.lean`) correspondingly takes
`[ElemDim P] [ElemSAS P]` and nothing else; concluding figure equality *there* would make the
single most consumed theorem in the development carry `[ElemArea P]` as well, widening the
assumption footprint of every one of its consumers — including the many that live *below* the
area layer and must not depend on it.

The resolution this comment used to record as open (audit finding **A-P0-01**, re-raised as
**V3-CUR-001** / action item **V4-P0-01**) has been taken: a **sibling** declaration,
`prop_I_4_figure` (`Elements/Area.lean`, §"L3b"), carries the figure-equality conclusion and
the `[ElemArea P]` binder, and is the **selected primary for Prop. 1.4**; `prop_I_4` remains
the lean family variant.  The bridge is `figEq_triangle` — the three pairs of equal sides that
Prop. 1.4's hypotheses and first conclusion supply are a `FigCong` of the two triangles, and
`cn4_fig` turns that into `FigEq`.  Euclid *uses* the area clause at Prop. 1.6; the I.6 stage
nonetheless re-proves I.6 via angles (as the old track does) — a decision, not an accident
(doc 08 §5.3), and one the repair does not disturb, since I.6 stands below the area layer.

The two non-collinearity premises are Def. 1.19's "triangle" (Euclid's "two triangles"
carries both; stronger premises = weaker axiom); non-collinearity of the *image* triple
is a premise, not a conclusion, because deriving it would itself need an angle
non-degeneracy axiom this base does not have.

A separate class (not a field of `ElemPlane`, which cannot see `Collinear`; not merged
into `ElemAngles`) so that a theorem's signature shows whether it consumed the
superposition surrogate at all — the same granularity rationale as (CR)/(CC).

**This field NARROWS the all-True-`AngCong` hole (REPORT-E0 §6); it does NOT close it.**
Stated exactly (corrected at the stage-E1 audit, finding F-1 — the earlier unqualified
"closer of the hole" wording was false): `sas` is the first assumption with `AngCong` in
*hypothesis* position and a `SegCong` conclusion, so under all-True `AngCong` it asserts
"triangles with pairwise equal legs have equal bases".  That is refutable, and hence
all-True `AngCong` is refuted, **in every interpretation that already contains two genuine
triangles with pairwise equal legs and unequal included angles** — the integer grid
exhibits such a pair (`Model.sas_excludes_trivial_angCong`).

**It is NOT refuted by the base alone.**  Nothing in `ElemPlane + ElemSAS` entails that
such triangles exist.  `Model.dotPlane` is a machine-checked one-point *model* — not a
probe — of `ElemPlane + ElemSAS + ElemCircleRay + ElemCircleCircle + ElemParallel` in
which `AngCong` and `SegCong` are both all-True and `sas`'s premises are nonetheless
inhabited (`Model.dot_sas_premises_inhabited`).  It is excluded by `ElemDim`
(`Model.dot_no_dim`), by `ElemAngles.crossbar` (`Model.dot_no_angles`) and — since stage E2,
which this sentence used to predate — by `ElemAngleCN5` (`Model.dot_no_cn5_ang`); and by
nothing else in the base.  This is why
`prop_I_4` and `prop_I_5` carry `[ElemDim P]`, and why **no theorem about angles may be
stated at `[ElemPlane][ElemSAS]` alone**: it would be satisfied for degenerate reasons in
a model of its own assumptions.  Whether all-True `AngCong` survives
`ElemPlane + ElemDim + ElemSAS` is **open** — believed not, unprovable here, because no
model of `ElemDim` exists in this repository at all until the 2-D model lands.
-/
class ElemSAS (P : Type u) [ElemPlane P] : Prop where
  /-- **[BLOCK C]** SAS (Prop. 1.4 minus its area clause), surrogate for C.N. 4.  See the
  class doc-comment. -/
  sas : ∀ {A B C D E F : P},
    ¬ Collinear A B C → ¬ Collinear D E F →
    SegCong A B D E → SegCong A C D F →
    AngCong B A C E D F →
    SegCong B C E F ∧ AngCong A B C D E F ∧ AngCong A C B D F E

/-! ############################################################################
    # BLOCK A — POSTULATE 5, alone in its own class
    ############################################################################ -/

/--
**Post. 5, and nothing else.**  Isolated in its own class so that whether a theorem assumes
Post. 5 is readable off its signature alone: nothing in the development can consume the
postulate without writing `[ElemParallel P]`.  Two facts are recorded here, and they have
different scopes.

**About Euclid's text** (the divergence report's finding, verified against
`vendor/fitzpatrick/Book01/Book1.tex`): Post. 5 is cited in the whole of Book I exactly
twice, at I.29 and I.44.

**About this development**: no *selected primary* for Props. 1.1–1.28 carries
`[ElemParallel P]`; the first that does is `prop_I_29`.  That is a statement about the
selected primaries, not about every declaration.  The deliberately suffixed `_parallel`
family — `prop_I_8_parallel` and `sssHyp_parallel`, via `angleTransfer_side_controlled`,
all in `Elements/BookI_transfer.lean` — derives Prop. 1.8 *through* Post. 5, and Prop. 1.8
lies inside 1.1–1.28.  The class boundary makes that dependence visible; it is the
`_parallel` naming convention, not the boundary, that marks the family as the disclosed
exception.  Checking the invariant therefore means checking both: the binder for the
dependence, the suffix for which declarations are the selected primaries.

Carrying the class is also not the same as *invoking* `post_5`.  An instance binder
propagates: everything downstream of I.29 carries `[ElemParallel P]` whether or not its own
proof touches the postulate.  The declarations whose proofs invoke `post_5` are `prop_I_29`
(once in each strict branch of its trichotomy) and `angleTransfer_side_controlled` (once in each
of the two subcases of its final case) — not `{I.29, I.44}`: `prop_I_44` never invokes it,
and carries the class only by inheritance through I.43 → I.35/I.34 → I.29.
-/
class ElemParallel (P : Type u) [ElemPlane P] : Prop where
  /-- **[BLOCK A] Post. 5.**
  > "If a straight-line falling across two other straight-lines makes internal angles on the
  > same side of itself whose sum is less than two right-angles, then the two straight-lines,
  > being produced to infinity, meet on that side that the sum of the internal angles is less
  > than two right-angles."

  Configuration: the transversal `i` meets `g` at `Pp` and `h` at `Q`; `A` on `g` and `B` on
  `h` lie on the same side of `i`; `D` on `g` with `Btw A Pp D`, so that `∠D Pp Q` is the
  *supplement* of the internal angle `∠A Pp Q`.

  **DISCLOSED DEVIATION** (statement form).  Euclid's "∠APpQ + ∠BQPp are together less than
  two right-angles" is rendered as "`∠BQPp` is less than the supplement of `∠APpQ`"
  (`AngLt B Q Pp D Pp Q`).  Sums of angles are magnitude apparatus this foundation does not
  possess — and, the finding of stage E3, never acquires: the angle-additivity C.N.s were
  reserved with I.13 as their designated first consumer, and I.13 was proved without them and
  none was added (`Elements/BookI_13_15.lean`, its header and `supplements_cong`'s
  doc-comment); the
  supplement form is equivalent by Euclid's own I.13, and it is the form in which he *uses*
  the postulate at I.29.  The "meet **on that side**" clause is kept: the meeting point is
  on the same side of `i` as `A` (doc 07 forbids weakening it).

  The premises `g ≠ h`, `¬ On Q g`, `¬ On Pp h` make the two lines and the two internal
  angles genuine (stronger premises = weaker axiom); Euclid's "two (other) straight-lines"
  carries them implicitly.  **No consumer at stage E0** — Block A completeness demands the
  statement; its first consumer is I.29. -/
  post_5 : ∀ {g h i : Line P} {Pp Q A B D : P},
    g ≠ h →
    On Pp g → On Pp i → On Q h → On Q i → Pp ≠ Q →
    ¬ On Q g → ¬ On Pp h →
    On A g → On B h → SameSide i A B →
    On D g → Btw A Pp D →
    AngLt B Q Pp D Pp Q →
    ∃ X : P, On X g ∧ On X h ∧ SameSide i X A

/-! ############################################################################
    # BLOCK C — ELEMENTARY CONTINUITY: the two circle axioms
    #
    # Two SEPARATE classes, for two reasons: (a) doc 08 §8.1 — whether (CR) is
    # derivable from (CC) is open, so consumers must record which they use;
    # (b) the ruler model satisfies (CR) genuinely and REFUTES (CC)
    # (`Model.ruler_refutes_circle_circle`), so a joint class would reduce the
    # semantic guard for (CR) to nothing.
    ############################################################################ -/

/--
**[BLOCK C]** **(CR): a circle meets every ray from its own centre.**

What Euclid does instead: reads it off the diagram, three times in Props. 1.2–1.3 (circle
centre `B` radius `BC` meets `BF` at `G`; circle centre `D` radius `DG` meets `DE` at `L`;
circle centre `A` radius `AD` meets `AB` at `E`).  Fitzpatrick's apparatus footnotes the
cognate assumption at Prop. 1.1.

This is **precisely segment transfer restricted to segments emanating from the ray's own
origin** — the instance `A = A'` of Hilbert III.1 — and it is the strictly weaker statement
to which this track reduces the old track's `segment_construction` axiom (doc 08 §6.2).
Euclid's Prop. 1.2 is exactly the bootstrap from this special case to general transfer, and
this track carries that bootstrap out (`Elements/BookI.lean`).

The clause `Y ≠ K.center` is Def. 1.15's requirement that the radiating lines are genuine
straight-lines: a "circle point at the centre" would make the degenerate `SegCong O O O T`
inhabited, about which no axiom here says anything.

Whether (CR) is derivable from (CC) is **open** (doc 08 §6.3: "almost certainly not", the
classical LCI/CCI equivalence consumes Hilbert III.1, which is exactly what is not assumed
here).  Assumed, and disclosed.
-/
class ElemCircleRay (P : Type u) [ElemPlane P] : Prop where
  /-- (CR).  See the class doc-comment. -/
  circle_ray : ∀ (K : Circle P) {X : P}, X ≠ K.center →
    ∃ Y : P, OnRay K.center X Y ∧ Y ≠ K.center ∧ K.Mem Y

/--
**[BLOCK C]** **(CC): circle–circle continuity.**

What Euclid does instead: Prop. 1.1 takes the point `C` "where the circles cut one another"
with no justification; **Fitzpatrick's own footnote at Prop. 1.1**: "The assumption that
the circles do indeed cut one another should be counted as an additional postulate."  So
this is a genuine Block C addition, and it is Euclid's editor, not this formalization, who
first demanded it.

Form: if one circle `K'` carries a point inside `K` and a point outside `K` (both in the
witnessed `SegLt` sense of `Circle.Inside`/`Circle.Outside`), the two circles meet in two
points, one on each side of the line through the centres.  This is Hilbert-style elementary
circle continuity, the metric-free re-expression of the old track's
`circle_circle_two_points` (which the Cartesian model of `model/` validates in metric form).
Prop. 1.1 consumes one intersection point; the second, and the opposite-sides clause, are
consumed by the bisection constructions I.9–I.12 (recorded in REPORT-E0 §liveness).

`K.center ≠ K'.center` strengthens the premises (concentric circles are excluded outright
rather than by an argument about degenerate congruences): stronger premises = weaker axiom.

**False on the ruler model** (`Model.ruler_refutes_circle_circle`), hence guarded **only
vacuously** — by the `Empty` instance and by `Model.dotCircleCircle` on `Unit`, where
`Circle Unit` is uninhabited because `through ≠ center` cannot be satisfied.  (Earlier text
here named the `Empty` instance as the sole guard; that inventory predates
`Model.dotCircleCircle`.  The *tier* is unchanged: no non-vacuous model of `circle_circle`
exists anywhere in this repository.)  The honest coverage statement is in
`Elements/Model.lean` and REPORT-E0.
-/
class ElemCircleCircle (P : Type u) [ElemPlane P] : Prop where
  /-- (CC).  See the class doc-comment. -/
  circle_circle : ∀ (K K' : Circle P) {l : Line P},
    K.center ≠ K'.center →
    On K.center l → On K'.center l →
    (∃ X : P, K'.Mem X ∧ K.Inside X) →
    (∃ Y : P, K'.Mem Y ∧ K.Outside Y) →
    ∃ C D M : P, K.Mem C ∧ K'.Mem C ∧ K.Mem D ∧ K'.Mem D ∧
      ¬ On C l ∧ ¬ On D l ∧ On M l ∧ Btw C M D

/-! ############################################################################
    # THE AREA LAYER — figures, dissection, and the Common Notions for figures
    #
    # Design: `docs/PLAN-AREA.md`.  Everything in this section down to `ElemArea`
    # is a DEFINITION over the primitives already declared above — that is the
    # load-bearing decision of the design (PLAN-AREA §1.2, §3): `Dissect` is not
    # a primitive, so it cannot be "read as `False`", so its positive instances
    # are theorems and Euclid's C.N. 5 for figures is not vacuous.
    #
    # It lives in this file, and not in `Elements/Area.lean`, for one reason
    # only: the class fields below mention these definitions, and this file is
    # the file that carries every assumption of the development.  The same
    # arrangement as `SegLt`/`seg_asymm` and `InteriorAngle`/`ElemAngleCN5`.
    ############################################################################ -/

section Figures

variable {P : Type u} [ElemPlane P]

/-- A **figure** is its list of vertices, read cyclically (Def. 1.14, "a figure is that which
is contained by some boundary or boundaries"; Def. 1.19, rectilinear figures).  **[BLOCK C]**
representation choice: no new type and no new primitive.  Junk lists — repeats, collinear
triples, length below 3 — inhabit the type and are constrained by nothing; `ConvexFig` below
is what excludes them, and no field of this layer says anything about a list that is not
`ConvexFig`. -/
abbrev Fig (P : Type u) : Type u := List P

/-- The entries of a list are pairwise distinct.  (Written out rather than imported: this
development has no dependencies.) -/
def AllDistinct : List P → Prop
  | [] => True
  | a :: t => (∀ x ∈ t, a ≠ x) ∧ AllDistinct t

/-- AUXILIARY.  The edges of `a :: t` other than those already emitted, closing back to
`first`. -/
def figEdgesAux (first : P) : List P → List (P × P)
  | [] => []
  | [a] => [(a, first)]
  | a :: b :: t => (a, b) :: figEdgesAux first (b :: t)

/-- The edges of a figure, read cyclically: `[A,B,C]` has edges `AB`, `BC`, `CA`. -/
def figEdges : List P → List (P × P)
  | [] => []
  | a :: t => figEdgesAux a (a :: t)

/-- A **convex rectilinear figure**: at least three pairwise distinct vertices, and for every
edge a line through that edge with all the remaining vertices strictly on one and the same
side of it (`SameSide`, already defined from `Btw` above).

This carries Defs. 1.13/1.14 (boundary, figure) and Def. 1.19 (rectilinear figure), none of
which denote as stated.  Convexity is not Euclid's word: it is what his diagram supplies, and
`PLAN-AREA` §1.2 records that every decomposition of Props. 1.35–1.48 is a single chord of a
convex figure into two convex pieces.

Note that "no three consecutive vertices collinear" needs no separate clause: the third
vertex of an edge's own triangle is one of the "remaining vertices", and `SameSide` demands
it be off the edge's line. -/
def ConvexFig (F : Fig P) : Prop :=
  3 ≤ F.length ∧ AllDistinct F ∧
  ∀ e ∈ figEdges F, ∃ l : Line P, On e.1 l ∧ On e.2 l ∧
    ∀ X ∈ F, ∀ Y ∈ F, X ≠ e.1 → X ≠ e.2 → Y ≠ e.1 → Y ≠ e.2 → SameSide l X Y

/-- `X` is a point of the **closed** straight-line `UV` — an endpoint, or strictly between
the endpoints.  Euclid's straight-lines are segments and contain their ends; this is that
reading, written from `Btw` alone. -/
def OnSegment (U V X : P) : Prop := X = U ∨ X = V ∨ Btw U X V

/-- Two edges of a figure are **adjacent** when they share an endpoint.  Consecutive edges of
a boundary always are; the simplicity condition below constrains exactly the pairs that are
not. -/
def EdgeAdjacent (e f : P × P) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

/-- A **simple rectilinear figure** (work stream WS-A4, `docs/PLAN-V6.md` §3): the class
Prop. 1.45 speaks of when it says "a given rectilinear figure", which is *not* `ConvexFig`.

Its four clauses are, in order:

* **at least three vertices** — Def. 1.19, a rectilinear figure is contained by
  straight-lines, and three is the least number that contains a figure;
* **no repeated vertex except the cyclic closure** — the vertex list is read cyclically
  (`figEdges`), so the closure is implicit and `AllDistinct` is exactly "no vertex occurs
  twice on the boundary";
* **nondegenerate consecutive edges** — two edges meeting at a vertex are not collinear, so
  every vertex is a genuine corner and no edge doubles back along its predecessor; this is
  what excludes the degenerate and repeated-edge boundaries.  The proviso `f.2 ≠ e.1` is
  what makes that clause a statement about *three* points: on a boundary of three vertices
  or more the successor of a successor is always a third vertex, so the proviso costs
  nothing there, and on the two-vertex boundary the length clause has already spoken;
* **pairwise-disjoint nonadjacent closed edges** — two edges that do not share an endpoint
  have no point whatever in common, which is exactly "the boundary does not cross itself".

Convex and concave simple polygons are both included; self-intersecting polygons and
degenerate boundaries are excluded.  `simpleRectilinearFig_of_convexFig`
(`Elements/BookI_45_simple.lean`) is the bridge from the older class, so every `ConvexFig`
input of the V5 development is an input here. -/
def SimpleRectilinearFig (F : Fig P) : Prop :=
  3 ≤ F.length ∧ AllDistinct F ∧
  (∀ e ∈ figEdges F, ∀ f ∈ figEdges F, e.2 = f.1 → f.2 ≠ e.1 → ¬ Collinear e.1 e.2 f.2) ∧
  ∀ e ∈ figEdges F, ∀ f ∈ figEdges F, ¬ EdgeAdjacent e f →
    ∀ X : P, OnSegment e.1 e.2 X → ¬ OnSegment f.1 f.2 X

/-- `H` is a cyclic rotation of `F`.  A figure is its vertices *in boundary order*, and the
vertex one starts at is not part of the figure; this is the relation that says so. -/
def Rot (F H : Fig P) : Prop := ∃ p s : List P, F = p ++ s ∧ H = s ++ p

/-- AUXILIARY.  The boundary of `F`, cut at the two points `X` and `Y`, consists of the arc
`α` (from `X` to `Y`) and the arc `β` (from `Y` back to `X`).  Four cases, according as each
of `X`, `Y` is a **vertex** of `F` or an **interior point of an edge** of `F` — which is
exactly the range of chords Euclid draws in Props. 1.35–1.48 (`PLAN-AREA` §1.2). -/
def CutChain (F : Fig P) (X : P) (α : List P) (Y : P) (β : List P) : Prop :=
  -- vertex to vertex
  Rot F (X :: α ++ Y :: β)
  -- vertex to a point of the edge `UV`
  ∨ (∃ α₀ U V β₀, Rot F (X :: α₀ ++ U :: V :: β₀) ∧
        α = α₀ ++ [U] ∧ β = V :: β₀ ∧ Btw U Y V)
  -- a point of the edge `UV` to a vertex
  ∨ (∃ U V α₀ β₀, Rot F (U :: V :: α₀ ++ Y :: β₀) ∧
        α = V :: α₀ ∧ β = β₀ ++ [U] ∧ Btw U X V)
  -- a point of the edge `UV` to a point of the edge `U'V'`
  ∨ (∃ U V α₀ U' V' β₀, Rot F (U :: V :: α₀ ++ U' :: V' :: β₀) ∧
        α = V :: α₀ ++ [U'] ∧ β = V' :: β₀ ++ [U] ∧ Btw U X V ∧ Btw U' Y V')

/-- **The chord.**  `Cut F X Y F₁ F₂` — the straight-line `XY` divides the convex figure `F`
into the two convex figures `F₁` and `F₂`.

A **definition**, not a primitive (`PLAN-AREA` §3): it unfolds to betweenness and side facts
about points, so exhibiting a dissection means discharging betweenness and side obligations
of exactly the kind Props. 1.1–1.34 already produce, and no interpretation can empty it.

**DISCLOSED NARROWING.**  `PLAN-AREA` §6.1 item L1 asks for a theorem that the two pieces of
a chord of a convex figure are again convex, by induction over the vertex list.  That theorem
is not proved here; instead the convexity of the pieces is a **conjunct of this definition**.
The effect is that `Cut` is narrower than intended, hence `cn2_fig`/`cn3_fig`/`cn5_fig` are
weaker than intended, and every producer must discharge the convexity of its pieces by hand.
It is not a hidden assumption in either direction; it is work deferred, and it is deferred on
the safe side.

**V6 WIDENING (work stream WS-A4).**  The figure that is cut may now be a *simple*
rectilinear figure and not only a convex one — without it, `Dissect` has no inhabitant whose
whole is concave, so Euclid's own Prop. 1.45 ("a given rectilinear figure") could not even be
*stated* for the figures he means.  The widening is the second disjunct of `CutWhole` below,
and it is not free: it carries the separation clause `ChordSides`, which says that the two
pieces lie strictly on opposite sides of the chord.  That clause is what keeps the widened
relation *true of areas* — without it the "wrong" diagonal of a dart (the one lying outside
the figure) would satisfy every remaining clause, and Common Notion 2 would then add two
pieces that are not the figure.  Both pieces are still required to be convex, so the parts of
a dissection are convex as before, and the model (`elements-model`) re-proves additivity for
the new case from the separation clause alone. -/
def ChordSides (X Y : P) (F₁ F₂ : Fig P) : Prop :=
  ∃ m : Line P, On X m ∧ On Y m ∧
    ∀ V ∈ F₁, ∀ W ∈ F₂, V ≠ X → V ≠ Y → W ≠ X → W ≠ Y → Sep m V W

/-- The figure a chord may divide: a convex figure, as before, or — the V6 widening — a
simple rectilinear figure whose two pieces lie strictly on opposite sides of the chord. -/
def CutWhole (F : Fig P) (X Y : P) (F₁ F₂ : Fig P) : Prop :=
  ConvexFig F ∨ (SimpleRectilinearFig F ∧ ChordSides X Y F₁ F₂)

/-- **The chord.**  See `CutWhole` for the V6 widening of the figure being cut. -/
def Cut (F : Fig P) (X Y : P) (F₁ F₂ : Fig P) : Prop :=
  CutWhole F X Y F₁ F₂ ∧ ConvexFig F₁ ∧ ConvexFig F₂ ∧ X ≠ Y ∧
  ∃ α β : List P, F₁ = X :: α ++ [Y] ∧ F₂ = Y :: β ++ [X] ∧ CutChain F X α Y β

/-! ### The I.45 certificate core  (V7, WS-V7-F; root revision §6)

**[BLOCK C]** representation choice only — everything from here to the end of this
sub-section is a *definition*.  No postulate, no common notion, no class, no class field, no
axiom is added, and nothing above this point is changed.

`Dissect` below gains two constructors in V7 (`refine` and `triangulated`; see its own
doc-comment).  `Dissect.triangulated` names the certificate `CertifiedTriangulation`, so that
certificate — and the *minimal* vocabulary it is written in — has to exist before `Dissect`
does.  `handoff/book-i-v7-completion/i45-research/controlling/I45_S8B_ROOT_REVISION.md` §6
fixes exactly what that vocabulary is: the arc split, nonadjacency, boundary-visibility, the
chord-interior condition, the endpoint normalisation data, and the certificate itself.  The
parity/`Outside`/accessibility *engine* that proves things **about** these definitions stays
theorem-side, in `Elements/I45/`, and is deliberately not promoted here.

The definitions are transcribed verbatim from `Elements/I45/Core.lean` §§1–5,
`Elements/I45/InternalDiagonal.lean` §2, `Elements/I45/NormalizedTriangulation.lean` §§1–3, §5
and `Elements/I45/CertifiedTriangulation.lean` §1, and are *removed* from those files, which
now inherit them from here.  They keep their `Elements.I45Research` namespace so that no
consumer, and no piece of dot-notation, has to change: the promotion is a move in the import
DAG and nothing else.

What is **not** here is as important as what is.  There is no `StableInside`, no
`StableChordInside`, no `StableInternalSplit`, no supplied `TwoRegion`, no supplied
`NormalizedInternalSplitSoundS8B`, and no supplied `Triangulation`: the certificate carries
*source geometry only*, and every semantic consequence of it is a theorem
(`Elements/I45/CertifiedSoundness.lean`, `Elements/I45/CertifiedUnconditional.lean`).  A
caller cannot hand in soundness evidence because there is no field to hand it to. -/

namespace I45Research

/-- `Z` lies on the boundary of `F`: on one of its closed cyclic edges. -/
def OnBoundary (F : Fig P) (Z : P) : Prop :=
  ∃ e ∈ figEdges F, OnSegment e.1 e.2 Z

/-- `X` is a point of the **forward open ray** from `Z` through `W`: on the ray `Z→W` and
distinct from the origin. -/
def OnRayFwd (Z W X : P) : Prop := X ≠ Z ∧ OnRay Z W X

/-- The forward ray `Z→W` meets the edge `e` in the strict interior of `e`. -/
def RayMeetsEdge (Z W : P) (e : P × P) : Prop :=
  ∃ X : P, OnRayFwd Z W X ∧ Btw e.1 X e.2

open Classical in
/-- Number of boundary edges of `F` properly met by the forward ray `Z→W`. -/
noncomputable def crossings (F : Fig P) (Z W : P) : Nat :=
  (figEdges F).countP (fun e => decide (RayMeetsEdge Z W e))

/-- General position of the forward ray `Z→W` with respect to the vertices of `F`: no vertex
lies on the forward ray.  (Consequently no boundary edge lies *along* the ray, and every
meeting of the ray with the boundary is a proper crossing of a single edge.) -/
def RayGeneric (F : Fig P) (Z W : P) : Prop :=
  ∀ V ∈ F, ¬ OnRayFwd Z W V

/-- `Z` is **inside** `F`: off the boundary, with some generic forward ray crossing the
boundary an odd number of times. -/
def Inside (F : Fig P) (Z : P) : Prop :=
  ¬ OnBoundary F Z ∧
    ∃ W : P, Z ≠ W ∧ RayGeneric F Z W ∧ crossings F Z W % 2 = 1

/-- The open segment `AB` misses the boundary of `F`. -/
def BoundaryVisible (F : Fig P) (A B : P) : Prop :=
  ∀ Z : P, Btw A Z B → ¬ OnBoundary F Z

/-- Every point of the open segment `AB` is inside `F`. -/
def ChordInside (F : Fig P) (A B : P) : Prop :=
  ∀ Z : P, Btw A Z B → Inside F Z

/-- Two vertices of `F` joined by a boundary edge. -/
def VertAdj (F : Fig P) (A B : P) : Prop :=
  ∃ e ∈ figEdges F, (e.1 = A ∧ e.2 = B) ∨ (e.1 = B ∧ e.2 = A)

/-- **Spine row 2.**  A genuine internal vertex diagonal, *before* child-list corner
normalisation: distinct nonadjacent parent vertices whose open chord misses the boundary and
lies in the interior. -/
structure GeometricInternalDiagonal (F : Fig P) (A B : P) : Prop where
  memA : A ∈ F
  memB : B ∈ F
  ne : A ≠ B
  nonadj : ¬ VertAdj F A B
  visible : BoundaryVisible F A B
  inside : ChordInside F A B

/-- The child figure carried by the arc from `A` through `α` to `B`, closed by the chord
`BA`.  This is the same shape the frozen `Cut` uses for its pieces (`F₁ = X :: α ++ [Y]`,
just above). -/
def arcFig (A : P) (α : List P) (B : P) : Fig P := A :: α ++ [B]

/-- `X, Y` cut the cyclic boundary of `F` into the arc `α` (from `X` to `Y`) and the arc `β`
(from `Y` back to `X`).  Vertex-to-vertex case of the frozen `CutChain`, written with the
frozen `Rot`. -/
def ArcSplit (F : Fig P) (X : P) (α : List P) (Y : P) (β : List P) : Prop :=
  Rot F (X :: α ++ Y :: β)

/-- **Spine row 11.**  Two vertex lists have exactly the same polygonal boundary, as point
sets. -/
def BoundaryEq (F G : Fig P) : Prop :=
  ∀ Z : P, OnBoundary F Z ↔ OnBoundary G Z

/--
**Spine row 12.**  The only four endpoint-normalisation shapes for the raw arc child
`arcFig A α B`.

`dropStart` uses `Btw B A C`: the two consecutive pieces `BA` and `AC` of the raw child are
replaced by the single piece `BC`.  `dropEnd` is the symmetric operation at the other chord
endpoint, and `dropBoth` performs both replacements.  The relation records **geometry**, not
merely list deletion: each dropping case carries the betweenness that makes the deleted
vertex a redundant straight point of the child's boundary.
-/
inductive ArcEndpointNormalize (A B : P) (α : List P) : Fig P → Prop where
  | keep : ArcEndpointNormalize A B α (arcFig A α B)
  | dropStart {C : P} {γ : List P} :
      α = C :: γ → Btw B A C →
      ArcEndpointNormalize A B α (C :: γ ++ [B])
  | dropEnd {γ : List P} {D : P} :
      α = γ ++ [D] → Btw A B D →
      ArcEndpointNormalize A B α (A :: γ ++ [D])
  | dropBoth {C D : P} {γ δ : List P} :
      α = C :: γ → α = δ ++ [D] → Btw B A C → Btw A B D →
      ArcEndpointNormalize A B α α

/-- **Spine row 13.**  A source-faithful normalised representative of one raw chord child of
`parent`: accepted by the frozen figure class, boundary-equivalent to the raw child,
strictly shorter than the parent, and using no vertex the parent does not already have. -/
structure NormalizedArcChild (parent : Fig P) (A : P) (α : List P) (B : P)
    (G : Fig P) : Prop where
  /-- only the chord endpoints may have been erased, and only in the straight-between cases -/
  normalize : ArcEndpointNormalize A B α G
  /-- the resulting list is again in the frozen accepted figure class -/
  simple : SimpleRectilinearFig G
  /-- erasing the redundant point does not change the polygonal boundary -/
  boundary : BoundaryEq (arcFig A α B) G
  /-- the recursive measure strictly decreases from the original parent -/
  shorter : G.length < parent.length
  /-- no Steiner point is introduced -/
  vertices : ∀ V : P, V ∈ G → V ∈ parent

/-- The triangle figure of a vertex triple. -/
def triFig (t : P × P × P) : Fig P := [t.1, t.2.1, t.2.2]

/--
**Spine row 43.**  A **certified triangulation** of `F` into the triangle list `ts`.

The two cases are exactly the two of
`handoff/book-i-v7-completion/CERTIFIED_TRIANGULATION_INTERFACE.md`.  Note what the `split`
case does *not* carry: no soundness evidence of any kind.  Every field is source geometry —
the frozen accepted-figure class, the frozen cyclic `ArcSplit`, the S5 diagonal (nonadjacent
vertices, `BoundaryVisible`, `ChordInside`) and the two S6 normalized children.  The S8B
source-soundness of a split is *derived* from those fields in `Elements/I45/`, never supplied.
-/
inductive CertifiedTriangulation {P : Type u} [ElemPlane P] :
    Fig P → List (P × P × P) → Prop where
  /-- Triangle leaf: a noncollinear, convex triangle is its own certified triangulation. -/
  | triangle {A B C : P} :
      ¬ Collinear A B C → ConvexFig ([A, B, C] : Fig P) →
      CertifiedTriangulation ([A, B, C] : Fig P) [(A, B, C)]
  /-- Normalized split at a genuine internal diagonal of an accepted simple parent. -/
  | split {F G₁ G₂ : Fig P} {A B : P} {α β : List P} {ts₁ ts₂ : List (P × P × P)} :
      SimpleRectilinearFig F →
      ArcSplit F A α B β →
      GeometricInternalDiagonal F A B →
      NormalizedArcChild F A α B G₁ →
      NormalizedArcChild F B β A G₂ →
      CertifiedTriangulation G₁ ts₁ →
      CertifiedTriangulation G₂ ts₂ →
      CertifiedTriangulation F (ts₁ ++ ts₂)

end I45Research

/-- **The dissection relation.**  `Dissect F ps` — the figure `F` has been divided into the
figures `ps`, by finitely many chords.  Euclid divides figures by drawing straight-lines in
them and never says more; this is that, and nothing more. -/
inductive Dissect {P : Type u} [ElemPlane P] : Fig P → List (Fig P) → Prop where
  /-- An undivided figure is its own sole part. -/
  | refl {F : Fig P} : ConvexFig F → Dissect F [F]
  /-- Any one part may be divided further by a chord. -/
  | cut {F G G₁ G₂ : Fig P} {X Y : P} {pre post : List (Fig P)} :
      Dissect F (pre ++ G :: post) → Cut G X Y G₁ G₂ →
      Dissect F (pre ++ G₁ :: G₂ :: post)
  /-- **V6 (work stream WS-A4).**  A figure divided by one chord into two pieces is divided
  into the parts of the two pieces.  For a *convex* whole this constructor adds nothing that
  `refl` and `cut` do not already give; what it adds is the case Euclid needs at Prop. 1.45,
  where the whole is a simple rectilinear figure that is not convex, so that `refl` — which
  demands convexity of the whole, and rightly, since it says the whole is *itself* a part —
  cannot start the derivation.  Every part still comes from a convex piece, so the parts of a
  dissection are convex exactly as before. -/
  | glue {F F₁ F₂ : Fig P} {X Y : P} {ps qs : List (Fig P)} :
      Cut F X Y F₁ F₂ → Dissect F₁ ps → Dissect F₂ qs → Dissect F (ps ++ qs)
  /-- **V7 (work stream WS-V7-F).**  **Refinement closure.**  If a part of a dissection is
  itself dissected, the whole is dissected into the parts of that part, in place.  This says
  no more than `cut` and `glue` already say between them — a chord of a part is a chord of
  the whole — but it says it *once*, for a whole sub-dissection rather than one chord at a
  time, which is what a recursive division of a figure needs.  Note the list context
  `pre ++ · ++ post`: the refined part may sit anywhere among the parts, so this is closure
  under refinement in an arbitrary position, not only at the head. -/
  | refine {F G : Fig P} {pre post qs : List (Fig P)} :
      Dissect F (pre ++ G :: post) → Dissect G qs →
      Dissect F (pre ++ qs ++ post)
  /-- **V7 (work stream WS-V7-F).**  **The certified-triangulation route.**  A figure with a
  certified triangulation is dissected into its triangles.

  This is the constructor Prop. 1.45 needs and the earlier ones cannot supply: Euclid's "given
  rectilinear figure" is an arbitrary simple polygon, and `refl` (which wants convexity of the
  whole), `cut`, `glue` and `refine` between them can only *continue* a division that some
  chord has already started — none of them can produce the first chord of a concave figure.
  `CertifiedTriangulation` (just above) is exactly the source-geometric record of a complete
  recursive division into triangles, and this constructor is the one place where that record
  is read as a dissection.

  What the constructor consumes is the **complete certificate**, and nothing else: not an
  uncertified triangle list, not a `Triangulation`, not a supplied `Dissect`, and — this is
  the point of the S8B root revision — no semantic soundness evidence of any kind.  There is
  no field into which a caller could put a `StableInside`, a `TwoRegion`, or a
  `NormalizedInternalSplitSoundS8B`; each of those is a theorem *about* the certificate,
  proved from its stored geometry in `Elements/I45/`. -/
  | triangulated {F : Fig P} {ts : List (P × P × P)} :
      I45Research.CertifiedTriangulation F ts →
      Dissect F (ts.map I45Research.triFig)

/-- AUXILIARY.  Two lists related entrywise.  (Written out: no dependencies.) -/
def Forall2 {α : Type u} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

/-- AUXILIARY.  All corresponding pairs of **distinct** vertices span equal straight-lines.
This is the metric-free reading of "the figures have equal sides and equal diagonals": there
is no length to compare, only Euclid's own `SegCong`.

The clause `i ≠ j` is not a weakening for convenience: `SegCong X X Y Y` relates two
*non*-straight-lines, about which this base deliberately says nothing (the same reason
`Circle.ne` is a field of `Circle`). -/
def SegCongAt (F G : Fig P) : Prop :=
  F.length = G.length ∧
  ∀ i j : Nat, ∀ (hi : i < F.length) (hj : j < F.length)
      (hi' : i < G.length) (hj' : j < G.length), i ≠ j →
    SegCong (F.get ⟨i, hi⟩) (F.get ⟨j, hj⟩) (G.get ⟨i, hi'⟩) (G.get ⟨j, hj'⟩)

/-- `H` is `F` relabelled by a symmetry of the boundary cycle — a rotation, or a reversal
followed by a rotation. -/
def Dihedral (F H : Fig P) : Prop := Rot F H ∨ Rot F.reverse H

/-- **Congruence of figures**: after some relabelling of `F` by a symmetry of its boundary
cycle, every pair of corresponding vertices spans equal straight-lines.

The dihedral quantifier is what makes `FigEq F (rotation of F)` and `FigEq F (reverse of F)`
theorems rather than a missing axiom (`PLAN-AREA` §2.4). -/
def FigCong (F G : Fig P) : Prop := ∃ H : Fig P, Dihedral F H ∧ SegCongAt H G

end Figures

/--
**The Common Notions, for figures.**  Euclid's "equal" for figures is a *primitive relation*
governed by the Common Notions, exactly as his "equal" for straight-lines and for angles is.
Fitzpatrick's footnote at Prop. 1.35 marks the moment the word changes sense — there, for the
first time, "equal" means equal in area rather than congruent — and this class is the whole
content of the word on this track.

**There is no area function, no `Area` type, no magnitude, and no sum.**  Additivity is
carried by `Dissect` in the same way `cn2_seg` carries it by `Btw`: both wholes are divided,
the corresponding parts are equal, therefore the wholes are equal — and `+` is never
mentioned.

Blocks: `FigEq`, `cn1_fig`, `cn2_fig`, `cn3_fig` are **[BLOCK A]**; `cn4_fig` is
**[BLOCK C]**, per its own doc-comment.
-/
class ElemArea (P : Type u) [ElemPlane P] where
  /-- **[BLOCK A]** (as a primitive).  `FigEq F G` — "the figure `F` is equal to the figure
  `G`", in the sense Prop. 1.35 introduces.  Derived from no measurement. -/
  FigEq : Fig P → Fig P → Prop
  /-- **[BLOCK A] C.N. 1** (for figures).
  > "Things equal to the same thing are also equal to one another."
  In Euclid's own shape, exactly as `segCong_trans`. -/
  cn1_fig : ∀ {F G H : Fig P}, FigEq F G → FigEq F H → FigEq G H
  /-- **[BLOCK A] C.N. 2** (for figures).
  > "And if equal things are added to equal things then the wholes are equal."
  With no addition operator: both wholes are dissected, the corresponding parts are equal,
  therefore the wholes are equal.  The *n*-ary form is needed by Prop. 1.43. -/
  cn2_fig : ∀ {F G : Fig P} {ps qs : List (Fig P)},
    Dissect F ps → Dissect G qs → Forall2 FigEq ps qs → FigEq F G
  /-- **[BLOCK A] C.N. 3** (for figures).
  > "And if equal things are subtracted from equal things then the remainders are equal."
  Both wholes are dissected into a distinguished part and a common remainder; the wholes and
  the remainders being equal, the distinguished parts are equal. -/
  cn3_fig : ∀ {F G p q : Fig P} {ps qs : List (Fig P)},
    Dissect F (p :: ps) → Dissect G (q :: qs) → FigEq F G → Forall2 FigEq ps qs → FigEq p q
  /-- **[BLOCK C]** The surrogate for **C.N. 4**
  > "And things coinciding with one another are equal to one another."
  What Euclid does instead: he *superposes* one figure on another, which this language cannot
  express (there are no motions) — the identical situation as `ElemSAS.sas`, which is this
  track's Block C surrogate for C.N. 4 on triangles.  `FigCong` is the metric-free surrogate
  for coincidence, and every use of C.N. 4 in Props. 1.35–1.48 reaches its hypothesis through
  Prop. 1.4 or Prop. 1.8, never through a motion. -/
  cn4_fig : ∀ {F G : Fig P}, FigCong F G → FigEq F G

export ElemArea (FigEq)

/--
**[BLOCK A] C.N. 5, for figures.**
> "And the whole is greater than the part."

A separate class, per the track's granularity discipline, so that every consumer of it is
visible in its own signature — as `[ElemParallel]` makes Post.-5 dependence machine-readable.

This is the field that refutes the collapse of the layer.  With no numeric area the
predecessor track's fatal "all areas are zero" reading is not even expressible; its exact
analogue here is "all figures are equal", and this field refutes that outright — **given one
derivable positive dissection**, which `Dissect` being a definition supplies
(`Elements/Area.lean`, `figEq_all_true_refutes_cn5`).  The two safeguards interlock.

`¬ FigLt F F` *is* this statement, definitionally, so C.N. 5 for figures is simultaneously
the diagonal instance of comparison-exclusivity; `PLAN-AREA` §4.2 argues that no consumer in
Book I needs the general asymmetry of `FigLt`, so Block B for this layer is **empty**.
-/
class ElemAreaCN5 (P : Type u) [ElemPlane P] [ElemArea P] : Prop where
  /-- **[BLOCK A] C.N. 5** (for figures).  A proper part of a dissected figure is not equal
  to the whole. -/
  cn5_fig : ∀ {F : Fig P} {ps : List (Fig P)} {Q : Fig P},
    Dissect F ps → 2 ≤ ps.length → Q ∈ ps → ¬ FigEq F Q

/--
**[BLOCK C] "And the halves of equal things are equal to one another."**

What Euclid does instead: he performs this step at Props. 1.37 and 1.38, where the transmitted
text prints it **in brackets**, and Fitzpatrick footnotes it as an additional common notion —
i.e. the step is made but is not among the five stated.

It is **not** derivable from `cn1`–`cn3`+`cn5` (`PLAN-AREA` §4.4): C.N. 3 would deliver
`FigEq F₁ G₁` only from `FigEq F₂ G₂`, which is the conclusion.  Its dual, "doubles of equal
things are equal", **is** derivable from `cn2_fig`, and the asymmetry is not an accident:
doubling is addition, halving is cancellation.

Open (recorded for a later stage): once Prop. 1.45 exists, every rectilinear figure has a
normal form as a parallelogram on a given base, and this field may become re-derivable and
deletable.  Deriving it *now* would be circular, since Prop. 1.45 depends on Prop. 1.37.
-/
class ElemAreaHalves (P : Type u) [ElemPlane P] [ElemArea P] : Prop where
  /-- **[BLOCK C]** Halves of equal figures are equal.  See the class doc-comment. -/
  fig_halves : ∀ {F F₁ F₂ G G₁ G₂ : Fig P},
    Dissect F [F₁, F₂] → Dissect G [G₁, G₂] →
    FigEq F₁ F₂ → FigEq G₁ G₂ → FigEq F G → FigEq F₁ G₁

section AreaDefs

variable {P : Type u} [ElemPlane P] [ElemArea P]

/-- Euclid's "less than" for figures: `F` is equal to a **part** of `G` — `G` has been divided
into at least two parts, one of which is equal to `F`.  Verbatim the shape of `SegLt`, and a
definition for the same reason: C.N. 5 is what gives it content. -/
def FigLt (F G : Fig P) : Prop :=
  ∃ ps : List (Fig P), Dissect G ps ∧ 2 ≤ ps.length ∧ ∃ Q ∈ ps, FigEq F Q

/-- "`F` is double `G`" — `F` divides into two parts, each equal to `G`.  The number two does
not occur; the same manoeuvre as `SumTwoRight` in `Elements/BookI_13_15.lean`. -/
def Double (F G : Fig P) : Prop :=
  ∃ G₁ G₂ : Fig P, Dissect F [G₁, G₂] ∧ FigEq G₁ G ∧ FigEq G₂ G

end AreaDefs

end Elements
