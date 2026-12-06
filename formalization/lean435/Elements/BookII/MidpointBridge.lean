module

public import Elements.BookII.Vocabulary

@[expose] public section


/-!
# Book II — the accessible midpoint bridge  (`B2-RR04`/`B2-RR10`, finding `B2-REC-F021`)

`B2-RR04`'s postcondition asks for *"an accessible verified midpoint uniqueness/equivalence
bridge where the unequal-cut reformulation uses it"*, and forbids *"exposure of private helpers
by editing Book I"*.  Book I's `two_midpoints_absurd` exists twice and is `private` in both
copies (`Elements/BookI_Equidist.lean:221`, `Elements/EuclidOrderI8/Midpoint.lean:53`), and
`elements/` is frozen, so neither may be unsealed.  This file supplies the bridge **additively**
instead: the same C.N. 5 argument, restated in Book II, with the consequences Book II's
statements actually need proved on top of it.

**Where the reformulation uses it.**  Measured against the compiled environment at commit
`e75d03a`: `prop_II_9` binds `(hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C)` — the
`D ≠ C` rendering of Euclid's *"cut, unequally, at `D`"* (`Book2.tex:679-681`).  Euclid's own
clause is `¬ SegCong A D D B`, and the two agree only because a bisected straight-line has no
second bisection point: that is midpoint uniqueness, and `unequal_cut_iff` below is the
equivalence the rendering silently assumed.  `prop_II_5`, at the same commit, binds
`(hD : Btw C D B)` and **not** `D ≠ C`, so it does not rest on this bridge; the relation between
the two renderings is `unequal_cut_orientation`.

**No new class, no named hypothesis.**  Everything consumed is `ElemPlane`/`ElemDim` material
from `Elements/Basic.lean` and `Elements/Order.lean`; there is no `elements-model/` work and no
change to any frozen file.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/--
**Two distinct midpoints of one straight-line are impossible.**  Pure C.N. 5; no transfer, no
magnitude.

Same argument as `Elements.two_midpoints_absurd`, which is `private` in both of its Book I
copies (`Elements/BookI_Equidist.lean:221`, `Elements/EuclidOrderI8/Midpoint.lean:53`) and
therefore unusable outside them; it is restated here rather than unsealed, because `elements/`
is frozen and `B2-RR04` forbids exposing Book I's private helpers.  `SemicircleMeet.lean`'s
`segLt_trans'` is the same manoeuvre for the same reason.

`U` lies strictly between `X` and `V`, both are equidistant from `X` and `Y`, and `V` lies
strictly between `X` and `Y`: then `XU < XV` while `YV < YU`, and the two congruences turn those
into a strict inequality and its converse.
-/
theorem two_midpoints_absurd' [ElemDim P] {U V X Y : P}
    (hXVY : Btw X V Y) (hU : SegCong U X U Y) (hV : SegCong V X V Y)
    (hXUV : Btw X U V) : False := by
  have hUVY : Btw U V Y := btw_inner hXUV hXVY
  have h1 : SegLt X U X V := ⟨U, hXUV, segCong_refl X U⟩
  have h2 : SegLt Y V Y U := ⟨V, ElemPlane.btw_symm hUVY, segCong_refl Y V⟩
  have cU : SegCong X U Y U := segCong_flip_right (segCong_flip_left hU)
  have cV : SegCong Y V X V := segCong_symm (segCong_flip_right (segCong_flip_left hV))
  exact segLt_asymm (segLt_congr_left cU h1) (segLt_congr_left cV h2)

/--
**Midpoint uniqueness.**  A straight-line `AB` has at most one point that both lies strictly
between `A` and `B` and cuts it into congruent pieces.

Existence is Prop. 1.10 (`Elements.prop_I_10`); this is the half Book I proves only inside a
`private` auxiliary.  Both candidates lie on the ray `A → B`, so ray trichotomy
(`btw_or_btw_of_onRay`) leaves two orders, and `two_midpoints_absurd'` kills each.
-/
theorem midpoint_unique [ElemDim P] {A B C D : P}
    (hC : Btw A C B) (hCc : SegCong A C C B)
    (hD : Btw A D B) (hDc : SegCong A D D B) : C = D := by
  by_contra hne
  have hAB : A ≠ B := ne₁₃_of_btw hC
  have hCA : C ≠ A := Ne.symm' (ne₁₂_of_btw hC)
  have hDA : D ≠ A := Ne.symm' (ne₁₂_of_btw hD)
  have hCc' : SegCong C A C B := segCong_flip_left hCc
  have hDc' : SegCong D A D B := segCong_flip_left hDc
  rcases btw_or_btw_of_onRay hAB (onRay_of_btw_mid hC) (onRay_of_btw_mid hD)
    hCA hDA hne with hb | hb
  · exact two_midpoints_absurd' hD hCc' hDc' hb
  · exact two_midpoints_absurd' hC hDc' hCc' hb

/--
**The unequal-cut bridge.**  With `AB` bisected at `C` and cut again at `D` strictly between the
endpoints, *"cut unequally at `D`"* in Euclid's own words — `¬ SegCong A D D B` — is exactly
`D ≠ C`.

This is the equivalence `prop_II_9`'s `(hDC : D ≠ C)` rendering rests on.  The forward direction
is midpoint uniqueness; the backward direction is `Bisects`' own second conjunct.
-/
theorem unequal_cut_iff [ElemDim P] {A B C D : P}
    (hC : Bisects C A B) (hD : Btw A D B) : D ≠ C ↔ ¬ SegCong A D D B := by
  constructor
  · intro hne hcong
    exact hne (midpoint_unique hD hcong hC.1 hC.2)
  · intro hune he
    exact hune (he ▸ hC.2)

/--
**The two orientations of an unequal cut.**  A second cut `D`, distinct from the bisection point
`C`, falls on one side of `C` or the other: either `C-D-B` — the orientation `prop_II_5` binds
directly — or `A-D-C`, its mirror image.

`B2-RR04`'s regression row asks for *"both unequal-cut orientations II.5/9"*; this is the
statement that relates the two renderings measured at commit `e75d03a`, `prop_II_5`'s
`Btw C D B` and `prop_II_9`'s `Btw A D B` with `D ≠ C`.  Note the direction: II.5's hypothesis
is **one** of the two disjuncts, so it is strictly stronger than II.9's pair, and `prop_II_5` as
stated covers half of Euclid's *"cut, unequally, at `D`"*.  That half is not a defect found
here: it is the author's ruling of 2026-09-12 (*"II.5 — narrow to Euclid's figure"*,
`AUTHOR_DECISIONS.md:739`), disclosed as entry 7 of `books/book-ii/DISCLOSED_DEVIATIONS.md`,
taken because the wider shape is **false over ℂ** on the other half
(`RR08_II5Countermodel.lean`).  This theorem names the half exactly, so entry 7's boundary is a
theorem of the tree and not only a prose claim.
-/
theorem unequal_cut_orientation [ElemDim P] {A B C D : P}
    (hC : Bisects C A B) (hD : Btw A D B) (hDC : D ≠ C) :
    Btw C D B ∨ Btw A D C := by
  have hAB : A ≠ B := ne₁₃_of_btw hD
  have hCA : C ≠ A := Ne.symm' (ne₁₂_of_btw hC.1)
  have hDA : D ≠ A := Ne.symm' (ne₁₂_of_btw hD)
  rcases btw_or_btw_of_onRay hAB (onRay_of_btw_mid hC.1) (onRay_of_btw_mid hD)
    hCA hDA (Ne.symm' hDC) with hb | hb
  · exact Or.inl (btw_inner hb hD)
  · exact Or.inr hb

end BookII
end Elements
