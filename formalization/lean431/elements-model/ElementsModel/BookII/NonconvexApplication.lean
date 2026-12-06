/-
  NonconvexApplication.lean — II.14 applied to a NONCONVEX simple rectilinear figure.

  ADDITIVE.  New file under the existing `ElementsModel` root; nothing under `elements/` or
  any protected path is touched.  Finding `B2-V2-PRIMARY-F006`, design `B2-V2-PR06`,
  requirement `B2-RR07`.

  WHY THIS EXISTS.  `Applications.lean`'s `ii14_application` applies `prop_II_14` to the
  TRIANGLE `[0, 3, 1 + 2*I]`, admitted through `simpleRectilinearFig_of_convexFig`.  PR06's
  forbidden shortcut names that in as many words: "do not ... call a triangle a nonconvex
  test".  `SimpleRectilinearFig` is expressly wider than `ConvexFig` — its doc-comment says
  "Convex and concave simple polygons are both included" — and until now nothing in the tree
  exhibited a concave one.

  WHAT IS EXHIBITED.  The dart quadrilateral

      A = 0        B = 4        C = 2 + 3i        D = 2 + i

  a simple quadrilateral that is NOT convex: it is reflex at `D`.  Four vertices is the
  smallest arity at which a simple polygon can be concave, and it leaves exactly two
  non-adjacent edge pairs to separate, which is why this and not a hexagon.

  Everything is PROVED, nothing assumed:

    * all four clauses of `SimpleRectilinearFig` (`Elements/Axioms.lean:1037-1042`);
    * nonconvexity, as the SIGN of the corner cross-product: positive at `A`, `B` and `C`
      and negative at `D`.  A boundary whose corner orientations do not all agree cannot
      bound a convex region, and the figure is `ConvexFig`-free by exhibition rather than by
      assertion;
    * the equal-area square, from `prop_II_14` itself.

  HOW SIMPLICITY IS PROVED.  The fourth clause quantifies over every point of every pair of
  non-adjacent closed edges.  Rather than reason about intersections, each pair is separated
  by a real-linear functional, which `onSegment_le` transports along a closed segment:

      AB ∪ CD :  `Im` is `≤ 0` on `AB` (both ends have `Im = 0`) and `≥ 1` on `CD`;
      BC ∪ DA :  `3·re + 2·im` is `= 12` on `BC` (both ends) and `≤ 8` on `DA`.

  A point on both edges of a pair would have to satisfy both bounds, and `linarith` closes it.
-/
import ElementsModel.BookII.Applications

noncomputable section

namespace ElementsModel.BookII

open Elements Complex EuclidModel

/-! ## §0  One lemma: a real-linear functional on a closed segment -/

/-- A real-linear functional bounded above at both ends of a closed segment is bounded above
on the whole of it.

`OnSegment U V X` is Euclid's closed straight-line: an endpoint, or strictly between the
endpoints.  The `Btw` case is `Sbtw ℝ`, so `X` is a strict convex combination of the ends and
the value at `X` is the matching convex combination of the values. -/
theorem onSegment_le {U V X : ℂ} {a b c : ℝ}
    (hU : a * U.re + b * U.im ≤ c) (hV : a * V.re + b * V.im ≤ c)
    (h : OnSegment U V X) : a * X.re + b * X.im ≤ c := by
  rcases h with rfl | rfl | hb
  · exact hU
  · exact hV
  · obtain ⟨t, ht0, ht1, hX⟩ := _root_.ElementsModel.btw_param hb
    subst hX
    rw [Complex.real_smul]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hU, hV, ht0, ht1]

/-- The same, bounded below: `onSegment_le` applied to the negated functional. -/
theorem onSegment_ge {U V X : ℂ} {a b c : ℝ}
    (hU : c ≤ a * U.re + b * U.im) (hV : c ≤ a * V.re + b * V.im)
    (h : OnSegment U V X) : c ≤ a * X.re + b * X.im := by
  have := onSegment_le (a := -a) (b := -b) (c := -c) (by linarith) (by linarith) h
  linarith

/-! ## §1  The dart, and its four `SimpleRectilinearFig` clauses -/

/-- The dart quadrilateral: reflex at `2 + i`. -/
def dart : Fig ℂ := [0, 4, 2 + 3 * I, 2 + I]

/-- The edge list of the dart, computed. -/
theorem dart_edges :
    figEdges dart = [((0 : ℂ), (4 : ℂ)), ((4 : ℂ), 2 + 3 * I), ((2 + 3 * I : ℂ), 2 + I),
                     ((2 + I : ℂ), 0)] := rfl

/-- **The dart is a simple rectilinear figure** — all four clauses, proved. -/
theorem dart_simple : SimpleRectilinearFig dart := by
  refine ⟨by norm_num [dart], ?_, ?_, ?_⟩
  · -- the four vertices are pairwise distinct
    simp only [dart, AllDistinct, List.forall_mem_cons]
    repeat' constructor
    all_goals first | trivial | ne_pt
  · -- every vertex is a genuine corner: no two consecutive edges are collinear
    intro e he f hf h1 _
    rw [dart_edges] at he hf
    fin_cases he <;> fin_cases hf <;> simp_all <;> not_col
  · -- non-adjacent closed edges are disjoint, by a separating functional
    intro e he f hf hadj X hX hX'
    rw [dart_edges] at he hf
    have im0 : ∀ {U V Y : ℂ}, U.im ≤ 0 → V.im ≤ 0 → OnSegment U V Y → Y.im ≤ 0 := by
      intro U V Y hU hV h
      have := onSegment_le (a := 0) (b := 1) (c := 0) (by linarith) (by linarith) h
      linarith
    have im1 : ∀ {U V Y : ℂ}, 1 ≤ U.im → 1 ≤ V.im → OnSegment U V Y → 1 ≤ Y.im := by
      intro U V Y hU hV h
      have := onSegment_ge (a := 0) (b := 1) (c := 1) (by linarith) (by linarith) h
      linarith
    have hi : ∀ {U V Y : ℂ}, 12 ≤ 3 * U.re + 2 * U.im → 12 ≤ 3 * V.re + 2 * V.im →
        OnSegment U V Y → 12 ≤ 3 * Y.re + 2 * Y.im := fun hU hV h => onSegment_ge hU hV h
    have lo : ∀ {U V Y : ℂ}, 3 * U.re + 2 * U.im ≤ 8 → 3 * V.re + 2 * V.im ≤ 8 →
        OnSegment U V Y → 3 * Y.re + 2 * Y.im ≤ 8 := fun hU hV h => onSegment_le hU hV h
    fin_cases he <;> fin_cases hf <;>
      first
        | exact absurd (Or.inl rfl) hadj
        | exact absurd (Or.inr (Or.inl rfl)) hadj
        | exact absurd (Or.inr (Or.inr (Or.inl rfl))) hadj
        | exact absurd (Or.inr (Or.inr (Or.inr rfl))) hadj
        | (exfalso
           have a1 := im0 (U := (0 : ℂ)) (V := (4 : ℂ)) (by norm_num) (by norm_num) hX
           have a2 := im1 (U := (2 + 3 * I : ℂ)) (V := (2 + I : ℂ))
             (by norm_num [Complex.add_im, Complex.mul_im])
             (by norm_num [Complex.add_im]) hX'
           linarith)
        | (exfalso
           have a1 := im1 (U := (2 + 3 * I : ℂ)) (V := (2 + I : ℂ))
             (by norm_num [Complex.add_im, Complex.mul_im])
             (by norm_num [Complex.add_im]) hX
           have a2 := im0 (U := (0 : ℂ)) (V := (4 : ℂ)) (by norm_num) (by norm_num) hX'
           linarith)
        | (exfalso
           have a1 := hi (U := (4 : ℂ)) (V := (2 + 3 * I : ℂ)) (by norm_num)
             (by norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]) hX
           have a2 := lo (U := (2 + I : ℂ)) (V := (0 : ℂ))
             (by norm_num [Complex.add_re, Complex.add_im]) (by norm_num) hX'
           linarith)
        | (exfalso
           have a1 := lo (U := (2 + I : ℂ)) (V := (0 : ℂ))
             (by norm_num [Complex.add_re, Complex.add_im]) (by norm_num) hX
           have a2 := hi (U := (4 : ℂ)) (V := (2 + 3 * I : ℂ)) (by norm_num)
             (by norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]) hX'
           linarith)

/-! ## §2  Nonconvexity, twice over -/

/-- **The dart is reflex at `2 + i`.**  The corner cross-product — the signed area of the
turn from the incoming edge to the outgoing one — is POSITIVE at `0`, `4` and `2 + 3i` and
NEGATIVE at `2 + i`.  A boundary whose corner orientations do not all agree does not bound a
convex region; here exactly one disagrees, which is what makes this a dart and not a
self-intersecting quadrilateral. -/
theorem dart_reflex_at_2_add_I :
    0 < cross ((4 : ℂ) - 0) ((2 + 3 * I) - 4) ∧
    0 < cross ((2 + 3 * I : ℂ) - 4) ((2 + I) - (2 + 3 * I)) ∧
    cross ((2 + I : ℂ) - (2 + 3 * I)) (0 - (2 + I)) < 0 ∧
    0 < cross ((0 : ℂ) - (2 + I)) ((4 : ℂ) - 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]

/-- **The same fact, put the classical way**: the fourth vertex lies strictly INSIDE the
triangle on the other three.  For a convex quadrilateral no vertex does, so this is
nonconvexity stated without reference to any orientation convention.  Each line below is the
signed area of `2 + i` against one side of the triangle `0`, `4`, `2 + 3i`, compared with the
signed area of the opposite vertex against that same side. -/
theorem dart_vertex_inside_triangle :
    0 < cross ((4 : ℂ) - 0) ((2 + I) - 0) ∧
    0 < cross ((2 + 3 * I : ℂ) - 4) ((2 + I) - 4) ∧
    0 < cross ((0 : ℂ) - (2 + 3 * I)) ((2 + I) - (2 + 3 * I)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]

/-! ## §3  The application -/

/-- **II.14 on a nonconvex simple rectilinear figure.**

The finding this answers (`B2-V2-PRIMARY-F006`) is that the returned evidence applied
`prop_II_14` only to a triangle.  Here the input is the dart: a genuine-cornered, simple,
NONCONVEX quadrilateral, every clause of whose admissibility is proved above rather than
assumed, and whose nonconvexity is certified two independent ways.  The output is Euclid's
equal-area square. -/
theorem ii14_nonconvex_application :
    SimpleRectilinearFig dart ∧
    (0 < cross ((4 : ℂ) - 0) ((2 + 3 * I) - 4) ∧
     cross ((2 + I : ℂ) - (2 + 3 * I)) (0 - (2 + I)) < 0) ∧
    ∃ A B C D : ℂ, Square A B C D ∧ FigEq ([A, B, C, D] : Fig ℂ) dart :=
  ⟨dart_simple,
   ⟨dart_reflex_at_2_add_I.1, dart_reflex_at_2_add_I.2.2.1⟩,
   prop_II_14 dart dart_simple⟩

/-! ## §4  Audit — every declaration here closes over the allowed axioms, no `sorryAx` -/

/-- info: 'ElementsModel.BookII.dart_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dart_simple

/-- info: 'ElementsModel.BookII.dart_reflex_at_2_add_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dart_reflex_at_2_add_I

/-- info: 'ElementsModel.BookII.dart_vertex_inside_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dart_vertex_inside_triangle

/-- info: 'ElementsModel.BookII.ii14_nonconvex_application' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ii14_nonconvex_application

end ElementsModel.BookII
