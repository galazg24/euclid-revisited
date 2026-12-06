module

public import Elements.BookI_diagram

@[expose] public section


/-!
# A square is not crossed — the disclosed hypothesis of `square_side_parallel`, discharged

Stage E29.  Euclid is cited by number against `vendor/fitzpatrick/Book01`; every statement
below is phrased in my own words.

## What this file closes

`square_side_parallel` (`Elements/BookI_diagram.lean`, stage E27) carries a **disclosed
hypothesis**: `SameSide g D C`, that the two vertices off the base `AB` lie on one side of
it.  Its section header states the reason: Def. 1.22 (`Square`, four equal sides and four
right angles) does not, on its face, exclude a *crossed* quadrilateral, and E27 could not
derive non-crossing, so it assumed it and discharged it at every call site from the
construction `prop_I_46_side`.

**Non-crossing is a theorem.**  `square_not_crossed` below proves it, and it costs no new
assumption, no length, no angle measure, and no case analysis on turning direction.  What is
more, it does not need the square at all: **two** of Def. 1.22's four right angles suffice —
the one at `A` and the one at `D`, the two ends of the side `AD`.

## The proof

Suppose the vertices `D` and `C` lay on opposite sides of the straight-line `g = AB`.  Then
the straight-line joining them meets `g` — plane separation hands over a point `X` on `g`
with `Btw D X C`.

* `X ≠ A`, because `X = A` would put `D`, `A`, `C` in a straight-line, and Def. 1.22's right
  angle `∠CDA` is an angle, so its three points are not in a straight-line.
* The right angle `∠DAB` stands at `A` on the whole of `g`, not merely on the ray towards
  `B`: for any other point `X` of `g`, `∠DAX` is either `∠DAB` renamed along its own arm, or
  the supplement of `∠DAB`, and the supplement of a right angle is right (Def. 1.10).  So
  `∠DAX` is right.
* `ADX` is therefore a triangle right-angled at `A`, and a base angle of such a triangle is
  less than a right angle — Prop. 1.17 in the supplement rendering
  (`base_angle_lt_right`).  So `∠ADX` is less than the right angle `∠CDA`.
* But `X` lies on the ray `DC` and is distinct from `D`, so `∠ADX` **is** `∠CDA`, renamed
  along an arm.  An angle less than itself is refused by C.N. 5.

The contradiction is Euclid's own "the very thing is impossible".  Nothing in it is metric:
the only comparison used is `AngLt`, whose exclusivity against `AngCong` is
`not_angLt_of_angCong` (derived, `Elements/Basic.lean`).

## Why the route through Prop. 1.28 is not the one taken

The obvious plan — four right angles make opposite sides parallel by Prop. 1.28, and a
parallelogram is not crossed — is circular in this base: the transversal configuration
`TransConfig` that Props. 1.27–1.29 consume *contains* a side datum, and for the
co-interior-angle form (`prop_I_28_supplementary`, which is what two right angles feed) that
datum is exactly `SameSide g D C`.  One cannot get the parallelism without first having the
thing to be proved.  The proof above bypasses Prop. 1.28 entirely and uses only Prop. 1.17.

## What this makes available

`square_side_parallel_of_square` and `square_parallels_of_square` are the two E27 lemmas with
the hypothesis removed.  They are stated here rather than by editing
`Elements/BookI_diagram.lean`; that file's statements are unchanged and its versions remain
valid.  A later stage may replace the E27 statements by these and delete the `hside`
arguments at every call site — nothing else is needed.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  A perpendicular stands on the whole line -/

/--
AUXILIARY.  **A right angle at a point of a line is right against every other point of that
line.**

If `∠WHA` is right, with `W`, `H`, `X` on `l` and `A` off it, then `∠XHA` is right.  Either
`X` lies on the ray `HW` — and arm-invariance renames the angle — or `W`, `H`, `X` lie in
that order and `∠XHA` is the supplement of `∠WHA`, right by `isRight_supp` (Def. 1.10 read
at the other adjacent angle).

This repeats, in this file's own words, the step `Elements/BookI_diagram.lean` makes
privately for the foot of a perpendicular; it is stated here because that version is
`private` and because the present use is not about a foot at all.
-/
private theorem isRight_of_isRight_onLine [ElemDim P] [ElemSAS P] [ElemAngleArm P]
    [ElemCircleRay P] [ElemCircleCircle P] {l : Line P} {W H A X : P}
    (hWl : On W l) (hHl : On H l) (hXl : On X l) (hWH : W ≠ H) (hXH : X ≠ H)
    (hAl : ¬ On A l) (h : IsRight W H A) : IsRight X H A := by
  have hncXHA : ¬ Collinear X H A := fun ⟨n, hXn, hHn, hAn⟩ =>
    hAl (ElemPlane.line_unique hXH hXn hHn hXl hHl ▸ hAn)
  by_cases hWX : W = X
  · exact hWX ▸ h
  · have hray : OnRay H W X → IsRight X H A := fun hr =>
      isRight_congr h hncXHA (angCong_symm (ElemAngleArm.arm hr hXH))
    rcases ElemPlane.btw_total hWl hHl hXl hWH (Ne.symm' hXH) hWX with hb | hb | hb
    · exact isRight_supp h hb
    · exact hray (Or.inr (Or.inr (Or.inr hb)))
    · exact hray (Or.inr (Or.inr (Or.inl (ElemPlane.btw_symm hb))))

/-! ## §2  Def. 1.22 excludes the crossed figure -/

/--
**A square is not crossed** — the hypothesis `square_side_parallel` disclosed, PROVED.

`Square A B C D` names the boundary `A → B → C → D`; `g` is the straight-line `AB`.  Then the
two vertices `D` and `C` that are off `g` lie on **one side** of it.  Equivalently: the sides
`AD` and `BC` do not cross, and the figure is the quadrilateral Euclid draws.

Only three of Def. 1.22's seven clauses are consumed, and only as non-degeneracy plus two
right angles: `∠DAB` (which does the work), `∠CDA` (which does the work), and `∠ABC` (which
is used only to know that `C` is off `g`).  No side is measured.  In particular the result
holds for any quadrilateral with right angles at the two ends of one side, equilateral or
not, which is why the "walk the boundary and add up the turns" argument — unavailable here,
and unnecessary — was never the shape of the fact.
-/
theorem square_not_crossed [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
    [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g : Line P} {A B C D : P} (hsq : Square A B C D)
    (hAg : On A g) (hBg : On B g) :
    SameSide g D C := by
  obtain ⟨-, -, -, hrDAB, hrABC, -, hrCDA⟩ := hsq
  have hncDAB : ¬ Collinear D A B := hrDAB.1
  have hncABC : ¬ Collinear A B C := hrABC.1
  have hncCDA : ¬ Collinear C D A := hrCDA.1
  -- both `D` and `C` are off the base line: they are vertices of angles standing on it
  have hDg : ¬ On D g := fun hx => hncDAB ⟨g, hx, hAg, hBg⟩
  have hCg : ¬ On C g := fun hx => hncABC ⟨g, hAg, hBg, hx⟩
  rcases sameSide_or_sep hDg hCg with hs | hsep
  · exact hs
  exfalso
  -- the crossing point of `DC` with `g`
  obtain ⟨-, -, X, hXg, hDXC⟩ := hsep
  have hXA : X ≠ A := by
    intro he
    obtain ⟨m, hDm, hXm, hCm⟩ := ElemPlane.btw_collinear hDXC
    exact hncCDA ⟨m, hCm, hDm, he ▸ hXm⟩
  have hBA : B ≠ A := Ne.symm' (ne₁₂_of_not_collinear hncABC)
  -- the right angle at `A` stands on the whole of `g`, so `ADX` is right-angled at `A`
  have hrXAD : IsRight X A D :=
    isRight_of_isRight_onLine hBg hAg hXg hBA hXA hDg (isRight_flip hrDAB)
  have hrDAX : IsRight D A X := isRight_flip hrXAD
  have hncADX : ¬ Collinear A D X := fun ⟨m, hAm, hDm, hXm⟩ => hrDAX.1 ⟨m, hDm, hAm, hXm⟩
  -- Prop. 1.17: a base angle of a right-angled triangle is less than any right angle
  have hlt : AngLt A D X C D A := base_angle_lt_right hncADX hrDAX hrCDA
  -- but `X` is on the ray `DC`, so `∠ADX` is `∠CDA` renamed along an arm
  have hXD : X ≠ D := Ne.symm' (ne₁₂_of_btw hDXC)
  have harm : AngCong C D A X D A := ElemAngleArm.arm (onRay_of_btw_mid hDXC) hXD
  exact not_angLt_of_angCong (angCong_symm harm)
    (angLt_congr_left hlt (ElemPlane.angCong_rev A D X))

/-! ## §3  The two E27 lemmas, with the hypothesis gone -/

/--
**Opposite sides of a square are parallel — unconditionally.**

`square_side_parallel` with its `hside` argument discharged by `square_not_crossed`.  The
statement is otherwise identical, letter for letter.
-/
theorem square_side_parallel_of_square [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g k h : Line P} {A B C D : P} (hsq : Square A B C D)
    (hAg : On A g) (hBg : On B g) (hAk : On A k) (hDk : On D k)
    (hBh : On B h) (hCh : On C h) :
    Parallel k h :=
  square_side_parallel hsq hAg hBg hAk hDk hBh hCh
    (square_not_crossed hsq hAg hBg)

/--
**Both pairs of opposite sides of a square are parallel — unconditionally.**

`square_parallels` with its `hside` argument discharged.  Every consumer of the eight
parallelisms of Prop. 1.47's diagram can now be fed a bare `Square`.
-/
theorem square_parallels_of_square [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P]
    {g k h j : Line P} {A B C D : P} (hsq : Square A B C D)
    (hAg : On A g) (hBg : On B g) (hAk : On A k) (hDk : On D k)
    (hBh : On B h) (hCh : On C h) (hCj : On C j) (hDj : On D j) :
    Parallel k h ∧ Parallel j g :=
  square_parallels hsq hAg hBg hAk hDk hBh hCh hCj hDj
    (square_not_crossed hsq hAg hBg)

section Audit

/-- info: 'Elements.square_not_crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_not_crossed

/-- info: 'Elements.square_side_parallel_of_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_side_parallel_of_square

end Audit

end Elements
