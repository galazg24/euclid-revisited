module

public import Elements.BookII.Vocabulary
public import Elements.BookII.SemicircleMeet

@[expose] public section


/-!
# Book II — II.8's produced point, constructed  (`B2-RR04`, finding `B2-REC-F023`)

Euclid does not *suppose* the point `D` of II.8; he **produces** it: *"and let `BD` have been
produced in a straight-line with `AB`, and let `BD` be made equal to `CB`"*
(`vendor/fitzpatrick/Book02/Book2.tex:574-575`) — Post. 2 followed by Prop. 1.3.  Until the
commit that adds this file, `prop_II_8` received `D` together with `Btw A B D` and
`SegCong B D B C` as hypotheses and asserted nothing about their being satisfiable; that is the
defect `B2-REC-F023` records, and it is the same defect `B2-RR06` rejected for II.11's section
point and `B2-RR04` rejected for II.12's and II.13's perpendicular feet
(`RR04_CONSTRUCTED_FEET.md`).

This file closes it the way `PerpFoot.lean` closed the feet: the producer is proved here, and
`PII_08.lean` carries it as the proposition's **first conjunct**, its old content becoming the
second, `∀`-quantified one.

**No new machinery.**  The producer already existed in the tree and was simply never applied at
II.8: `Elements.BookII.exists_extend_cong` (`SemicircleMeet.lean:55`), Post. 2 (`btw_extend`)
followed by segment transfer (`segment_transfer`), which `Quadrature.lean:133` already uses for
Euclid's *"let `BE` have been produced to `F`, and let `EF` be made equal to `ED`"* at II.14.
The only thing this file adds is the specialisation to II.8's own givens — the cut
`CutInto A B [C]` — so that nothing but the source hypothesis is consumed.

**No new class.**  `exists_extend_cong`'s base is `[ElemPlane] [ElemDim] [ElemCircleRay]
[ElemCircleCircle]` (measured by `#check` against the compiled environment at commit `e75d03a`),
every member of which `prop_II_8` already binds.  II.8's binder base is therefore **unchanged**
by this repair, and `RR02_BOUND_BASES.tsv`'s II.8 row needs no amendment — unlike II.12's, which
gained four classes when its foot was constructed.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]

/--
**II.8's produced point.**  From the cut alone — *"let the straight-line `AB` have been cut, at
random, at point `C`"* (`Book2.tex:570-571`) — there is a `D` beyond `B` on `AB` produced with
`BD` equal to `CB`.

This is Euclid's own `Book2.tex:574-575`, and it is what `prop_II_8` asserts as its first
conjunct rather than receiving.  `CutInto A B [C]` unfolds to `Btw A C B ∧ C ≠ B`
(`Vocabulary.lean:252-254`), which supplies exactly the two non-degeneracies Post. 2 and
Prop. 1.3 need: `A ≠ B` to produce the straight-line, and `B ≠ C` to have a straight-line to
transfer.
-/
theorem exists_produced_beyond {A B C : P} (hcut : CutInto A B [C]) :
    ∃ D : P, Btw A B D ∧ SegCong B D B C :=
  exists_extend_cong (ne₁₃_of_btw hcut.1) (Ne.symm' hcut.2)

end BookII
end Elements
