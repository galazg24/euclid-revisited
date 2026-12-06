module

public import Elements.BookI_46_48

@[expose] public section


/-!
# Book I, Propositions 1.42–1.45 — the application of areas

Stage E22.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What is here

* **Prop. 1.42** — `prop_I_42`, **PROVED** (with the diagram given; see the narrowing below).
  A parallelogram equal to a given triangle, in a given angle.
  **SUPERSEDED AS THE PRIMARY at V6**: `prop_I_42_exists`
  (`Elements/BookI_42_exists.lean`, work stream WS-A2) constructs the whole figure from the
  triangle and the angle alone and *proves* the given-angle conjunct, so it is the selected
  primary for Prop. 1.42 and this theorem is a family variant
  (`docs/STAGE-DESIGNATION.md` §8).  Both narrowings recorded below are gone there; they are
  left standing here because they describe *this* theorem, which is unchanged.
* **Prop. 1.43** — **not in this file, and the obstruction is identified and
  proved**: `no_edge_to_edge_chord_of_triangle` below shows that the chord Euclid draws at
  Prop. 1.43 is **not a `Cut` on this base at all**, so *his* proof cannot be transcribed.
  That finding is about the area layer and **is not retracted**.  But it does not put the
  proposition out of reach: `prop_I_43_of_medians` (`Elements/BookI_43_44.lean`, stage E28)
  proves it by subtracting one step earlier, along the **other** diagonal, where every chord
  needed is a cevian and the edge-to-edge chord never arises.  (WS-B4, `docs/PLAN-V6.md`,
  later renamed that theorem and moved the canonical `Elements.prop_I_43` to
  `Elements/BookI_38_median.lean`; see `docs/STAGE-DESIGNATION.md` §7.)
* **Props. 1.44, 1.45** — **not in this file**, and neither stated nor assumed here: both
  are built on Prop. 1.43.  `prop_I_44` is in `Elements/BookI_43_44.lean`; `prop_I_45` is in
  `Elements/BookI_43_45.lean`, for a convex quadrilateral (the arbitrary-figure case is
  still open, for want of `PLAN-AREA` §6.1 item L1).

## THE FINDING — the `Cut` narrowing bites at Prop. 1.43

`Elements/Axioms.lean`'s `CutChain` enumerates four kinds of chord of a convex figure, by
whether each endpoint is a vertex or an interior point of an edge.  The fourth kind —
interior point of an edge, to interior point of another edge — is written

```
∃ U V α₀ U' V' β₀, Rot F (U :: V :: α₀ ++ U' :: V' :: β₀) ∧ … ∧ Btw U X V ∧ Btw U' Y V'
```

and the boundary list it demands has **at least four vertices**.  A triangle has three.  So:

> **No triangle can be divided by a chord joining interior points of two of its sides.**

That is `no_edge_to_edge_chord_of_triangle`, proved below in three lines.  It is not a defect
of the proof; it is a consequence of the definition, and it is *correct* as far as it goes —
two sides of a triangle are adjacent, and this `CutChain` cannot name a chord between two
adjacent edges, because the shared vertex would have to occur twice in a list of distinct
vertices.

Prop. 1.43 needs exactly that chord.  Euclid's proof subtracts the triangles `AEK` and `KFC`
about the diagonal from the triangle `ABC`, leaving the complement `EBFK`; rendered here,
that is `Dissect [A,B,C] [[E,B,F,K], [A,E,K], [K,F,C]]`, fed to `cn3_fig` against the
matching dissection of `ACD`.  Every way of building that dissection needs a first chord
splitting the triangle into two convex parts, and there are only two candidates —

* `EK` (interior of `AB` to interior of `CA`), separating `AEK` from the rest, and
* `KF` (interior of `CA` to interior of `BC`), separating `KFC` from the rest

— because the remaining split, `{AEK, KFC}` against `{EBFK}`, is not a chord at all (the two
triangles do not meet along a straight-line).  Both candidates join interior points of two
sides of a triangle, and the theorem below says neither is a `Cut`.  So Prop. 1.43 is not
merely unproved here: **Euclid's proof of it is not expressible against the present `Cut`,**
and with it Props. 1.44 and 1.45, which consume 1.43.

What would fix it is named precisely in `Elements/Axioms.lean` under `Cut`'s own DISCLOSED
NARROWING, item L1 of `PLAN-AREA` §6.1: the general theorem that a chord of a convex figure
leaves two convex pieces, proved by induction over the vertex list, with `CutChain` replaced
by a genuine boundary-splitting relation instead of the four hand-written cases.  That is a
change to `Elements/Axioms.lean`, which this stage does not own.

## DISCLOSED NARROWING at Prop. 1.42 — twice over

**Both are repaired at V6 in `prop_I_42_exists` (`Elements/BookI_42_exists.lean`), and the
Post.-5 reading in item 1 is withdrawn there.**  What follows describes `prop_I_42` below,
which is retained unchanged as a family variant.

1. **The diagram is given, not constructed** — the same discipline as `prop_I_47`,
   `prop_I_41` and `prop_I_37`.  The bisection of `BC` [Prop. 1.10], the angle copied at `E`
   [Prop. 1.23] and the two parallels [Prop. 1.31] are all available in this repository, but
   the *meet* of those two parallels, which is what makes `F`, `G` exist, was read as a
   Post.-5 obligation nothing here discharged.  *(That reading has lapsed:
   `Elements/Meet.lean` derives the meet of two non-parallel straight-lines from Def. 1.23
   and Prop. 1.30, and WS-A2 uses it to build `F` and `G` outright.)*  So the parallelogram is
   a hypothesis **here** and the equality is the conclusion.
2. **The apex lies beyond the parallelogram's top side.**  `prop_I_41` is stated for the
   configuration `Btw E A D` — the triangle's apex outside the segment joining the
   parallelogram's two upper vertices — and inherits that from `prop_I_37`.  Euclid's own
   diagram at Prop. 1.42 draws the apex `A` *between* `F` and `G`, and that position is
   **not covered here**.  This is a real restriction on which triangles `prop_I_42` speaks
   about, it is visible in the signature as `Btw F G A`, and removing it means widening
   `prop_I_37`, which this stage does not own.

## Named hypotheses threaded

* `hI38` — Prop. 1.38's conclusion for the two halves of the bisected base ("triangles on
  equal bases and between the same parallels are equal").  Prop. 1.38 is not proved in this
  repository at the time of writing; it is being added concurrently in
  `Elements/BookI_36_40.lean`, and when it lands this hypothesis is discharged by applying it.
  It is threaded, never assumed as an axiom.
* `SSSHyp` — inherited from `prop_I_41`, permanent per `docs/REPORT-E18.md`.
* `EquidistOffLineHyp` — **no longer**: inherited by the same route until stage V4, when
  WS-E2 discharged it in place (`Elements/BookI_Equidist.lean` §0).  REPORT-E18's
  "permanent" verdict on *this* hypothesis is superseded; see `docs/WS-E2-REPORT.md`.

## Post. 5

`prop_I_42` carries `[ElemParallel P]`, **inherited from `prop_I_41`** (which gets it from
Prop. 1.29 via Props. 1.33/1.34) and not from any use of Post. 5 in Prop. 1.42 itself.
Fitzpatrick's ledger cites Post. 5 in Book I only at Props. 1.29 and 1.44 — and Prop. 1.44,
the one place in this file's scope where Euclid himself invokes it, is not reached.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## The obstruction at Prop. 1.43 -/

omit [ElemPlane P] in
/-- AUXILIARY.  A rotation does not change the number of vertices. -/
theorem Rot.length_eq {F H : Fig P} (h : Rot F H) : F.length = H.length := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  simp [List.length_append, Nat.add_comm]

omit [ElemPlane P] in
/--
**No triangle is divided by a chord joining interior points of two of its sides.**

`CutChain`'s fourth case — the only one that can name a chord with *both* endpoints interior
to edges — asks for a boundary listing of the form `U :: V :: α₀ ++ U' :: V' :: β₀`, which
has at least four entries, while a rotation of a triangle has three.  Two sides of a triangle
are always adjacent, and the shared vertex would have to be listed twice.

**This is the exact obstruction to Prop. 1.43**; the file header spells out why no ordering
of Euclid's three pieces avoids it.
-/
theorem no_edge_to_edge_chord_of_triangle {F : Fig P} (hF : F.length = 3)
    {U V U' V' : P} {α₀ β₀ : List P}
    (h : Rot F (U :: V :: α₀ ++ U' :: V' :: β₀)) : False := by
  have := h.length_eq
  simp [List.length_append, hF] at this
  omega

/-! ## Proposition 1.42 -/

/--
**Proposition 1.42.**

> To construct, in a given rectilinear angle, a parallelogram equal to a given triangle.

The triangle is `ABC`; `E` bisects `BC`; `FECG` is the parallelogram, standing on `EC`
between the two parallels, with `∠FEC` *posited* as the given angle (`hang`, a premise, not
established here — see the honesty note below).  The theorem proves that the triangle and
the parallelogram are equal figures.

The proof is Euclid's:

* the straight-line `AE` divides the triangle `ABC` into `ABE` and `AEC`
  [`dissect_cevian`, a theorem of `Elements/Area.lean`], and those two are equal, being on
  equal bases `BE`, `EC` and between the same parallels [Prop. 1.38 — the threaded `hI38`];
  so the triangle `ABC` is **double** the triangle `AEC`;
* the parallelogram `FECG` is likewise **double** the triangle `AEC`, being on the same base
  `EC` and between the same parallels [Prop. 1.41];
* and doubles of equal things are equal [C.N. 2, in the derived form `double_congr`].

**Honesty note on the given-angle conjunct** (`audit/book-i-v4/PROPOSITION_REVIEW.tsv`
I.42; V4-SRC-011).  The conclusion below is a conjunction, `FigEq .. ∧ AngCong F E C d₁ d₂
d₃`.  The second conjunct is *not proved by this theorem*: `AngCong F E C d₁ d₂ d₃` is
syntactically identical to the premise `hang`, and the proof discharges it by returning
`hang` unchanged (`⟨double_congr hdbl₁ hdbl₂ (figEq_refl _), hang⟩`).  So the theorem does
**not** establish "the parallelogram has the given angle" — it assumes `∠FEC` already equals
the given angle and only proves the *area* equality on top of that assumption.  (The genuine
work of building a parallelogram whose angle matches a given one belongs to Prop. 1.23's
angle copy, used upstream at the construction sites that supply `hang`, not to this
theorem.)  This does not affect the theorem's validity or its controlling classification,
**JUSTIFIED_REFORMULATION**: the area content — Euclid's actual point at I.42 — is proved in
full; only the exposition of the angle conjunct was previously overstated.

**SUPERSEDED at V6 as the primary.**  `prop_I_42_exists` (`Elements/BookI_42_exists.lean`,
work stream WS-A2) *constructs* the angle at `E` with Prop. 1.23's two-sided copy and proves
the conjunct; its `AngCong` conclusion occurs nowhere among its premises.  This theorem is
kept for callers who already hold the diagram, and the honesty note above continues to
describe it exactly.

**DISCLOSED NARROWING** — the diagram is given rather than constructed; this is argued in the
file header.  The *second* narrowing recorded here until V6 — that the apex `A` had to lie
beyond the parallelogram's upper side, `Btw F G A` and `Btw F A W`, "which is the position
`prop_I_41` covers" — is **gone**: `prop_I_41` now covers every position (work stream WS-A1),
so the second completion `W`, its parallels and both order premises have been struck from
this signature.  `A` may stand anywhere on `g`.
-/
theorem prop_I_42 [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    [ElemArea P] [ElemAreaHalves P]
    {g m fe gc : Line P} {A B C E F G d₁ d₂ d₃ : P}
    -- the triangle, and the bisection of its base  [Prop. 1.10]
    (hnc : ¬ Collinear A B C) (hE : Btw B E C)
    -- Prop. 1.38 for the two halves of the base — a threaded hypothesis, see the header
    (hI38 : FigEq ([A, B, E] : Fig P) [A, E, C])
    -- the parallelogram `FECG` on the base `EC`, between the parallels `g` and `m`
    (hpar : Parallel g m) (hpar₁ : Parallel fe gc)
    (hFg : On F g) (hGg : On G g) (hAg : On A g)
    (hEm : On E m) (hCm : On C m)
    (hFfe : On F fe) (hEfe : On E fe) (hGgc : On G gc) (hCgc : On C gc)
    -- the given angle, copied at `E`  [Prop. 1.23]
    (hang : AngCong F E C d₁ d₂ d₃) :
    FigEq ([A, B, C] : Fig P) [F, E, C, G] ∧ AngCong F E C d₁ d₂ d₃ := by
  -- the triangle is double the half-triangle `AEC`  [`dissect_cevian` and Prop. 1.38]
  have hdbl₁ : Double ([A, B, C] : Fig P) [A, E, C] :=
    ⟨[A, B, E], [E, C, A], dissect_cevian hnc hE, hI38,
      figEq_rot ⟨[E, C], [A], rfl, rfl⟩⟩
  -- the parallelogram is double the same triangle  [Prop. 1.41]
  have hdbl₂ : Double ([F, E, C, G] : Fig P) [A, E, C] :=
    prop_I_41 hpar hpar₁ hGg hAg hFg hEm hCm hFfe hEfe hGgc hCgc
  -- doubles of equal things are equal  [C.N. 2]
  exact ⟨double_congr hdbl₁ hdbl₂ (figEq_refl _), hang⟩

/-! ## What is NOT here

**Scope of this list: this file, at stage E22.**  It is not a statement about the repository;
all three propositions have since been proved (see the Summary above for the locations).

* **Prop. 1.43** — absent *here*; the obstruction is `no_edge_to_edge_chord_of_triangle`
  above and is argued at length in the file header.  Nothing about it is *assumed* here
  either, and at the time of writing no hypothesis standing in for it occurred anywhere in
  the repository.  One does now — the named `hI43` of `prop_I_44_of_I43`
  (`Elements/BookI_43_45.lean`) — and it is discharged by `prop_I_43`.
* **Prop. 1.44** — absent, consuming Prop. 1.43.  It is also the one place in Book I besides
  Prop. 1.29 where Euclid himself cites Post. 5 (to produce the meet of `HB` and `FE`), so it
  would be the first proposition on this track to need `[ElemParallel P]` for its own sake
  rather than by inheritance.  *(Stage E28's `prop_I_44` does not: it inherits
  `[ElemParallel P]` through I.43 → I.35/I.34 → I.29 and never invokes `post_5`.  Neither
  does V6's `prop_I_44_exists`, `Elements/BookI_44_exists.lean`, which **does** construct that
  meet: it gets it from Def. 1.23 through Prop. 1.30, and gets the side on which it falls from
  plane separation, so `post_5` is not invoked there either.)*
* **Prop. 1.45** — absent, consuming Props. 1.44 and 1.42.  It would additionally need the
  dissection of an arbitrary rectilinear figure into triangles, which no producer in
  `Elements/Area.lean` supplies.  *(That is still true: stage E26's `prop_I_45` is proved for
  a convex **quadrilateral**, by `dissect_quad_diagonal`; the arbitrary-figure case remains
  open on `PLAN-AREA` §6.1 item L1.)*

## Audit -/

/-- info: 'Elements.no_edge_to_edge_chord_of_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_edge_to_edge_chord_of_triangle

/-- info: 'Elements.prop_I_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_42

end Elements
