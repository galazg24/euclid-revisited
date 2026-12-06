import ElementsModel.BookII.Applications

/-!
# Book II at ℂ — a complete `AcuteTriangle` witness (C15-II, closure-v7 S5)

Signed clause C15-II requires a non-vacuity witness at ℂ for every definition Book II
introduces.  `Elements.AcuteTriangle` (`Elements/BookII/Vocabulary.lean:309`) is

    ¬ Collinear A B C ∧ IsAcute B A C ∧ IsAcute A B C ∧ IsAcute B C A

and `ii13_application` (`ElementsModel/BookII/Applications.lean:490`) proves only the first
conjunct and the angles at `B` and at `C` — the latter in the orientation `A C B`, not the
required `B C A`.  This module exhibits the **whole** predicate, unchanged, on the same
triangle `A = 1 + 2i`, `B = 0`, `C = 3`.

## How each conjunct is obtained

* **non-collinearity** — `notCol`, from the cross product of the coordinates.
* **the angles at `B` and `C`** — the perpendicular from `A` falls at `D = 1`, inside `BC`
  (the foot `ii13_application` already uses), and `isAcute_of_perpFootInside`
  (`Elements/BookII/PerpFoot.lean:363`) gives `IsAcute A B C ∧ IsAcute A C B`.  Only the
  first is used.
* **the angles at `A` and `C`, in the required orientations** — the perpendicular from `B`
  falls at `D′ = 3/2 + 3/2·i`, inside `AC` (parameter `1/4` from `A`; the arms
  `B - D′ = -3/2 - 3/2·i` and `A - D′ = -1/2 + 1/2·i` are orthogonal), so
  `PerpFootInside B A C D′`, and the same lemma gives `IsAcute B A C ∧ IsAcute B C A` —
  exactly conjuncts 2 and 4.  No arm-orientation bridge is needed.

Every `IsAcute` is therefore an actual right-angle reference triple with an `AngLt` proof,
produced by the tree's own Book I/II mathematics from coordinates; nothing is assumed.

## What this file is not

It adds no geometry, no class, no instance and no axiom; it proves no proposition of Book II.
Nothing in `elements/` or in any protected `ElementsModel` module imports it.  The model
instances are the protected ones (`ElementsModel.instElemPlane` et al.), reached through
`ElementsModel.BookII.Applications`'s import of `ElementsModel`.

Build:  `cd elements-model && lake build ElementsModel.BookII.AcuteTriangleWitness`
(the aggregator `ElementsModel.lean` is frozen and does not import it).
Check:  `python3 tools/book-ii/c15_acute_witness_check.py --book book-ii`.
-/

open Complex Elements Elements.BookII ElementsModel

noncomputable section

namespace ElementsModel.BookII

/-- The perpendicular from `A = 1 + 2i` to `BC` meets it at `1`, between `0` and `3`. -/
theorem acuteWitness_footFromA : PerpFootInside (1 + 2 * I : ℂ) 0 3 1 :=
  ⟨by btw_param (1 / 3 : ℝ), by right_angle⟩

/-- The perpendicular from `B = 0` to `AC` meets it at `3/2 + 3/2·i`, between `1 + 2i` and `3`. -/
theorem acuteWitness_footFromB : PerpFootInside (0 : ℂ) (1 + 2 * I) 3 (3 / 2 + 3 / 2 * I) :=
  ⟨by btw_param (1 / 4 : ℝ), by right_angle⟩

/-- Conjunct 1: the triangle `1 + 2i, 0, 3` is not degenerate. -/
theorem acuteWitness_notCollinear : ¬ Collinear (1 + 2 * I : ℂ) 0 3 := by not_col

/-- Conjunct 2: the angle at `A`, `∠BAC`. -/
theorem acuteWitness_acuteAtA : IsAcute (0 : ℂ) (1 + 2 * I) 3 :=
  (isAcute_of_perpFootInside acuteWitness_footFromB).1

/-- Conjunct 3: the angle at `B`, `∠ABC`. -/
theorem acuteWitness_acuteAtB : IsAcute (1 + 2 * I : ℂ) 0 3 :=
  (isAcute_of_perpFootInside acuteWitness_footFromA).1

/-- Conjunct 4: the angle at `C`, `∠BCA`. -/
theorem acuteWitness_acuteAtC : IsAcute (0 : ℂ) 3 (1 + 2 * I) :=
  (isAcute_of_perpFootInside acuteWitness_footFromB).2

/-- **C15-II, `AcuteTriangle`.**  The triangle `A = 1 + 2i`, `B = 0`, `C = 3` is acute-angled
at ℂ: the unchanged predicate `Elements.AcuteTriangle`, every conjunct proved, no premise. -/
theorem acuteTriangle_witness : AcuteTriangle (1 + 2 * I : ℂ) 0 3 :=
  ⟨acuteWitness_notCollinear, acuteWitness_acuteAtA, acuteWitness_acuteAtB,
    acuteWitness_acuteAtC⟩

end ElementsModel.BookII

end
