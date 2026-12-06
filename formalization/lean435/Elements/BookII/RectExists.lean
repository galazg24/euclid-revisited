module

public import Elements.BookII.Vocabulary
public import Elements.BookI_43_46

@[expose] public section


/-!
# Book II — rectangle representatives exist

**Why this file exists.**  Every Book II conclusion is a `∀`-statement over figures constrained
by `RectOn` / `SqOn` (`Elements/BookII/Vocabulary.lean`, V3/V4) — the idiom `STATEMENT-IDIOM.md`
§1 requires, since Euclid has no rectangle-former.  A `∀`-form is **vacuously true when no
carrier exists**, and that vacuity is a real countermodel, not a hypothetical one: on the
ordinary real line every triple is collinear, so `IsRight` is uninhabited, no `Rect` and no
`Square` exists, and every Book II area clause holds while asserting nothing
(`books/book-ii/repair-v2/COUNTERMODELS.md`, II.11 countermodel (b)).

This file closes that half by **construction**: from two straight-lines `XY` and `ZW` it builds
a rectangle contained by them, and from one straight-line `XY` the square on it.  Nothing is
assumed: the base is `prop_I_46`'s own
(`Elements/BookI_43_46.lean:354`), every class of which already carries a ℂ instance in
`elements-model/`.

`exists_rect_of_right_angle` is `square_of_right_isosceles`
(`Elements/BookI_43_46.lean:183`) **with its isosceles hypothesis removed**.  That hypothesis
is used in the frozen proof at exactly three `have`s — the three equilaterality links of
`Square` — and nowhere in the four right angles or in the two opposite-side congruences, which
are all a `Rect` needs.  Book I is frozen, so the construction is restated here rather than
generalised in place; the proof below is that proof with those three lines deleted and the
`Square` tuple replaced by the `Rect` tuple.
-/

namespace Elements
namespace BookII

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1  The rectangle on a base, given a right angle and its second side -/

/--
**The rectangle completion.**  `AB` lies on `g`, `D` is off `g`, and the angle `∠DAB` is right.
Then there is a fourth point `E` with `A B E D` a rectangle (Def. II.1's `Rect`,
`Vocabulary.lean:59`), lying on the same side of `g` as `D`.

`AD` is *not* required equal to `AB`: that is the only difference from
`square_of_right_isosceles`, and it is what makes this a rectangle constructor rather than a
square constructor.  `E` is cut off along the parallel to `AB` through `D` at distance `AB`,
on the far side of the diagonal `BD` from `A` [Prop. 1.31, segment transfer]; `AD`, `BE` are
then equal and parallel [Prop. 1.33]; the right angle at `B` is the alternate angle of the
supplement of `∠DAB` [Prop. 1.29], and the right angles at `E` and at `D` are the two pairs of
opposite angles of the parallelogram across its two diagonals [Prop. 1.34, twice].
-/
theorem exists_rect_of_right_angle [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {g : Line P} {A B D : P} (hAB : A ≠ B) (hAg : On A g) (hBg : On B g)
    (hDg : ¬ On D g) (hrDAB : IsRight D A B) :
    ∃ E : P, Rect A B E D ∧ SameSide g D E := by
  have hDA : D ≠ A := fun he => hDg (by rw [he]; exact hAg)
  obtain ⟨k, hDk, hAk⟩ := ElemPlane.post_1 hDA
  have hrBAD : IsRight B A D := isRight_flip hrDAB
  -- the parallel to `AB` through `D`  [Prop. 1.31]
  obtain ⟨m, hDm, hmg⟩ := prop_I_31 hDg
  have hgm : Parallel g m := parallel_symm hmg
  have hBm : ¬ On B m := fun hx => hgm.2 ⟨B, hBg, hx⟩
  have hAm : ¬ On A m := fun hx => hgm.2 ⟨A, hAg, hx⟩
  -- a second point of `m`, to have a ray to transfer along
  obtain ⟨X₁, X₂, hX12, hX1m, hX2m⟩ := ElemPlane.line_two_points (P := P) m
  obtain ⟨X, hXm, hXD⟩ : ∃ X : P, On X m ∧ X ≠ D := by
    by_cases h : X₁ = D
    · exact ⟨X₂, hX2m, fun he => hX12 (h.trans he.symm)⟩
    · exact ⟨X₁, hX1m, h⟩
  -- the diagonal `BD`
  have hBD : B ≠ D := fun he => hDg (by rw [← he]; exact hBg)
  obtain ⟨n, hBn, hDn⟩ := ElemPlane.post_1 hBD
  have hAn : ¬ On A n := by
    intro hAn
    have hng : n = g := ElemPlane.line_unique hAB hAn hBn hAg hBg
    exact hDg (by rw [← hng]; exact hDn)
  have hmn : m ≠ n := fun he => hBm (by rw [he]; exact hBn)
  have hoff : ∀ Y : P, On Y m → Y ≠ D → ¬ On Y n := fun Y hYm hYD hYn =>
    hmn (ElemPlane.line_unique hYD hYm hDm hYn hDn)
  -- the fourth vertex: on `m`, at distance `AB` from `D`, beyond the diagonal from `A`
  obtain ⟨E, hEm, hED, hDEAB, hsepAE⟩ :
      ∃ E : P, On E m ∧ E ≠ D ∧ SegCong D E A B ∧ Sep n A E := by
    obtain ⟨E₀, hE₀ray, hE₀D, hE₀c⟩ := segment_transfer (Ne.symm' hXD) hAB
    have hE₀m : On E₀ m := on_of_onRay hE₀ray (Ne.symm' hXD) hDm hXm
    rcases sameSide_or_sep hAn (hoff E₀ hE₀m hE₀D) with hs | hsep
    · -- `E₀` fell on `A`'s side: take the point of `m` on the other side of `D` instead
      obtain ⟨Y, hY⟩ := ElemPlane.btw_extend hE₀D
      have hYm : On Y m := on₃_of_btw hY hE₀m hDm
      have hDY : D ≠ Y := ne₂₃_of_btw hY
      obtain ⟨E, hEray, hED, hEc⟩ := segment_transfer hDY hAB
      have hEm : On E m := on_of_onRay hEray hDY hDm hYm
      have hEn : ¬ On E n := hoff E hEm hED
      have hYn : ¬ On Y n := hoff Y hYm (Ne.symm' hDY)
      have hsepE₀Y : Sep n E₀ Y := sep_of_btw hDn (hoff E₀ hE₀m hE₀D) hYn hY
      have hsameEY : SameSide n E Y := sameSide_of_onRay hDn hEray hED hYn hEn
      have h₁ : Sep n E₀ E := sep_of_sep_of_sameSide hsepE₀Y (sameSide_symm hsameEY)
      exact ⟨E, hEm, hED, hEc,
        sep_symm (sep_of_sep_of_sameSide (sep_symm h₁) (sameSide_symm hs))⟩
    · exact ⟨E₀, hE₀m, hE₀D, hE₀c, hsep⟩
  have hEg : ¬ On E g := fun hx => hgm.2 ⟨E, hx, hEm⟩
  have hBE : B ≠ E := fun he => hEg (by rw [← he]; exact hBg)
  obtain ⟨l, hBl, hEl⟩ := ElemPlane.post_1 hBE
  -- `AD` and `BE` are equal and parallel, `AB` and `DE` being so  [Prop. 1.33]
  obtain ⟨hADBE, hparkl⟩ :=
    prop_I_33 hgm hAg hBg hDm hEm hBn hDn hAk hDk hBl hEl
      (segCong_symm hDEAB) hsepAE
  -- ---------------------------------------------------------------- the two side pairs
  have hABDE : SegCong A B D E := segCong_symm hDEAB
  have hBEAD : SegCong B E A D := segCong_symm hADBE
  -- ---------------------------------------------------------------- the angle at `B`
  -- the transversal `AB` across the parallels `AD`, `BE`  [Prop. 1.29]
  obtain ⟨D₂, hD₂⟩ := ElemPlane.btw_extend hDA
  obtain ⟨E₂, hE₂⟩ := ElemPlane.btw_extend (Ne.symm' hBE)
  obtain ⟨A₀, hA₀⟩ := ElemPlane.btw_extend (Ne.symm' hAB)
  have hD₂k : On D₂ k := on₃_of_btw hD₂ hDk hAk
  have hE₂l : On E₂ l := on₃_of_btw hE₂ hEl hBl
  have hBk : ¬ On B k := fun hBk => hDg (by
    rw [← ElemPlane.line_unique hAB hAk hBk hAg hBg]; exact hDk)
  have hAl : ¬ On A l := fun hAl => hparkl.2 ⟨A, hAk, hAl⟩
  have hcfg : TransConfig k l g D₂ A D E₂ B E :=
    { gne := hparkl.1
      Gg := hAk, Gi := hAg, Hh := hBl, Hi := hBg
      Hg := hBk, Gh := hAl
      Ag := hD₂k, Bg := hDk, AGB := ElemPlane.btw_symm hD₂
      Ch := hE₂l, Dh := hEl, CHD := ElemPlane.btw_symm hE₂
      BD := sameSide_of_parallel hgm hDm hEm }
  obtain ⟨halt, -, -⟩ := prop_I_29 hcfg hparkl (ElemPlane.btw_symm hA₀)
  have hncABE : ¬ Collinear A B E := not_collinear_of_off_line hAB hAg hBg hEg
  have hrABE : IsRight A B E :=
    isRight_congr (isRight_supp hrDAB hD₂) hncABE (angCong_symm halt)
  -- ---------------------------------------------------------------- the angle at `E`
  -- opposite angles of the parallelogram, across the diagonal `BD`  [Prop. 1.34]
  obtain ⟨-, -, hopp₁, -⟩ :=
    prop_I_34 hgm hparkl hAg hBg hDm hEm hAk hDk hBl hEl hBn hDn
  have hncDEB : ¬ Collinear D E B :=
    not_collinear_of_off_line (Ne.symm' hED) hDm hEm hBm
  have hrBED : IsRight B E D :=
    isRight_flip (isRight_congr hrBAD hncDEB (angCong_symm hopp₁))
  -- ---------------------------------------------------------------- the angle at `D`
  -- the same, with the parallelogram relabelled: the other diagonal, the other pair
  have hAE : A ≠ E := fun he => hAm (by rw [he]; exact hEm)
  obtain ⟨p, hAp, hEp⟩ := ElemPlane.post_1 hAE
  obtain ⟨-, -, hopp₂, -⟩ :=
    prop_I_34 hgm (parallel_symm hparkl) hBg hAg hEm hDm hBl hEl hAk hDk hAp hEp
  have hncEDA : ¬ Collinear E D A := not_collinear_of_off_line hED hEm hDm hAm
  have hrEDA : IsRight E D A := isRight_congr hrABE hncEDA (angCong_symm hopp₂)
  exact ⟨E, ⟨hABDE, hBEAD, hrDAB, hrABE, hrBED, hrEDA⟩,
    sameSide_of_parallel hgm hDm hEm⟩

/-! ## §2  The designated representatives -/

/--
**The rectangle contained by two given straight-lines exists.**  For any `X ≠ Y` and `Z ≠ W`
there is a figure `R` with `RectOn R X Y Z W` (`Vocabulary.lean:88`).

The perpendicular at `X` to `XY` [Prop. 1.11, through `exists_perp_pair`] carries a point `D₀`
off the base; `XZ'` is cut off along the ray `X→D₀` equal to `ZW` [segment transfer, Prop. 1.3];
the angle `∠D'XY` is still right by arm-invariance; and `exists_rect_of_right_angle` completes
the rectangle.
-/
theorem exists_rectOn [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {X Y Z W : P} (hXY : X ≠ Y) (hZW : Z ≠ W) :
    ∃ R : Fig P, RectOn R X Y Z W := by
  obtain ⟨g, hXg, hYg⟩ := ElemPlane.post_1 hXY
  obtain ⟨D₀, -, hD₀g, -, -, hrD₀, -, -, -⟩ := exists_perp_pair hXY hXg hYg
  have hXD₀ : X ≠ D₀ := fun he => hD₀g (by rw [← he]; exact hXg)
  -- cut off `XD ≅ ZW` on the perpendicular ray  [Prop. 1.3]
  obtain ⟨D, hDray, hDX, hDc⟩ := segment_transfer hXD₀ hZW
  have hDg : ¬ On D g := by
    intro hDgg
    -- `D` is on the ray `X→D₀` and on `g`, so `D₀` would be on `g`
    obtain ⟨q, hXq, hD₀q⟩ := ElemPlane.post_1 hXD₀
    have hDq : On D q := on_of_onRay hDray hXD₀ hXq hD₀q
    exact hD₀g (ElemPlane.line_unique (Ne.symm' hDX) hXq hDq hXg hDgg ▸ hD₀q)
  have hncDXY : ¬ Collinear D X Y := fun ⟨q, hDq, hXq, hYq⟩ =>
    hDg (ElemPlane.line_unique hXY hXq hYq hXg hYg ▸ hDq)
  have hrDXY : IsRight D X Y :=
    isRight_congr hrD₀ hncDXY (angCong_symm (ElemAngleArm.arm (Y := Y) hDray hDX))
  obtain ⟨E, hrect, -⟩ := exists_rect_of_right_angle hXY hXg hYg hDg hrDXY
  refine ⟨[X, Y, E, D], X, Y, E, D, rfl, hrect, segCong_refl X Y, ?_⟩
  exact segCong_trans' hrect.2.1 hDc

/--
**The square on a given straight-line exists.**  For any `X ≠ Y` there is a figure `S` with
`SqOn S X Y` (`Vocabulary.lean:100`).  This is Prop. 1.46 verbatim
(`Elements/BookI_43_46.lean:354`), re-expressed in Book II's designation.
-/
theorem exists_sqOn [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P]
    [ElemSAS P] [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
    {X Y : P} (hXY : X ≠ Y) :
    ∃ S : Fig P, SqOn S X Y := by
  obtain ⟨C, D, hsq⟩ := prop_I_46 hXY
  exact ⟨[X, Y, C, D], X, Y, C, D, rfl, hsq, segCong_refl X Y⟩

/-! ## §3  Audit -/

/-- info: 'Elements.BookII.exists_rect_of_right_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rect_of_right_angle

/-- info: 'Elements.BookII.exists_rectOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rectOn

/-- info: 'Elements.BookII.exists_sqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_sqOn

end BookII
end Elements
