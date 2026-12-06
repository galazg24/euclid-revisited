module

public import Elements.BookI_30
public import Elements.BookI_30_34

@[expose] public section


/-!
# The meet of two straight-lines is not a new assumption

Work stream WS-H of `docs/PLAN-V4.md` (decision **D4**, WS-E1 §7 item 3), the module-depth
relocation.  This file holds nothing new: `lines_meet_of_not_parallel` and
`exists_parallel_completion` are verbatim the two theorems that stage E25 proved in
`Elements/BookI_47_full.lean`, moved here, to their **true dependency depth**.

## Why they moved

They need Prop. 1.30 (`Elements/BookI_30.lean`) and Prop. 1.31
(`Elements/BookI_30_34.lean`) — neither of those files imports the other, so this file
imports both — and they need nothing else.  Sitting inside the Pythagoras file meant that
every consumer of a *meet* had to import the whole I.47 assembly to get one, which is what
`Elements/BookI_38_median.lean` was doing: it wanted the completion point and paid for
Prop. 1.47's diagram to get it.

`Elements/BookI_47_full.lean` imports this file, and both theorems keep the fully-qualified
names they always had, so **no existing consumer changes**.
WS-E1 §5.1 asked for the move and WS-G §5 validated it; it landed at WS-H once the
`file:line` citations that would have gone stale under it had been converted to declaration
names (WS-G §5.1, `tools/README.md` §7.1).

## What the two theorems say

Four stages of this repository (Props. 1.37, 1.41, 1.42, 1.47) recorded the completion point
of a parallelogram as "a Post.-5 obligation this repository has not discharged", and assumed
it.  That reading is too pessimistic, and the two theorems below say why.  Def. 1.23 defines
parallel straight-lines as *distinct straight-lines that do not meet*; so a pair of distinct
straight-lines that is **not** parallel meets, by the definition alone, with no postulate
invoked.  What produces the non-parallelism is Prop. 1.30.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/--
**Def. 1.23, read forwards.**  Two distinct straight-lines that are not parallel meet.

No postulate is used: `Parallel g h` unfolds to `g ≠ h ∧ ¬ ∃ X, On X g ∧ On X h`.
-/
theorem lines_meet_of_not_parallel {g h : Line P} (hne : g ≠ h) (hnp : ¬ Parallel g h) :
    ∃ X : P, On X g ∧ On X h := by
  by_contra hc
  exact hnp ⟨hne, hc⟩

/--
**The parallelogram completion exists.**

This is the point Props. 1.37, 1.41 and 1.42 take as a hypothesis and call a Post.-5 meet.
Configuration: `g` and `m` are the two parallels, `D` lies on `g`, and `B`, `C` on `m`; `p` is
the straight-line `DB`.  Then the parallel to `p` drawn through `C` [Prop. 1.31] meets `g`,
at a point `F` — and `q` is that parallel, so `DB ∥ FC` as Prop. 1.41 requires.

Proof: if `q` were parallel to `g`, then `g` and `p` would be parallel or equal [Prop. 1.30],
both of which are refuted — `D` lies on `g` and on `p`, and `B` lies on `p` and, `g` being
parallel to `m`, not on `g`.  So `q` is not parallel to `g`, and they are distinct because
`C` is on `q` and off `g`; hence they meet [Def. 1.23].

**What this does NOT give** is the *position* of `F` on `g` — Prop. 1.41's `Btw E D F`.  See
`Elements/BookI_47_full.lean`'s header, item 1.
-/
theorem exists_parallel_completion [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g m p : Line P} {B C D : P} (hBC : B ≠ C)
    (hpar : Parallel g m) (hDg : On D g) (hBm : On B m) (hCm : On C m)
    (hDp : On D p) (hBp : On B p) :
    ∃ (q : Line P) (F : P), On C q ∧ On F q ∧ On F g ∧ Parallel p q := by
  have hCg : ¬ On C g := fun hx => hpar.2 ⟨C, hx, hCm⟩
  have hBg : ¬ On B g := fun hx => hpar.2 ⟨B, hx, hBm⟩
  have hCp : ¬ On C p := by
    intro hCp
    -- `p` would be the line `BC`, which is `m`, and `D` lies on `g` and on `m`
    exact hpar.2 ⟨D, hDg, ElemPlane.line_unique hBC hBp hCp hBm hCm ▸ hDp⟩
  obtain ⟨q, hCq, hqp⟩ := prop_I_31 hCp
  have hpq : Parallel p q := parallel_symm hqp
  have hqg : q ≠ g := fun he => hCg (by rw [← he]; exact hCq)
  have hnp : ¬ Parallel q g := by
    intro hqgpar
    rcases prop_I_30 (parallel_symm hqgpar) hpq with he | hgp
    · exact hBg (by rw [he]; exact hBp)
    · exact hgp.2 ⟨D, hDg, hDp⟩
  obtain ⟨F, hFq, hFg⟩ := lines_meet_of_not_parallel hqg hnp
  exact ⟨q, F, hCq, hFq, hFg, hpq⟩

end Elements

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and nothing
else.  Both are byte-identical to their `Elements/BookI_47_full.lean` originals, so both
closures are unchanged by the move. -/

namespace Elements

/--
info: 'Elements.lines_meet_of_not_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lines_meet_of_not_parallel

/--
info: 'Elements.exists_parallel_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_parallel_completion

end Elements
