module

public import Elements.BookI_38_median
public import Elements.BookI_AngTri0

@[expose] public section


/-!
# Book I, Proposition 1.42 as a construction — the existential form

Work stream **WS-A2** of `docs/PLAN-V6.md`.  Euclid's Prop. 1.42 is a *problem*: "to
construct, in a given rectilinear angle, a parallelogram equal to a given triangle."  Every
earlier form in this repository (`prop_I_42`, `Elements/BookI_42_45.lean`, and
`prop_I_42_median`, `Elements/BookI_38_median.lean`) received the parallelogram as a
hypothesis and returned the given-angle conjunct **unchanged** — the angle was a premise,
`hang`, so the theorem proved only the area half of the proposition.  Both defects are
repaired here: `prop_I_42_exists` takes a triangle and a nondegenerate angle and **nothing
else**, and constructs the whole figure, the angle conjunct included.

## The construction

Euclid's own, step for step.

1. **Bisect the base** `BC` at `E` [Prop. 1.10].
2. **Join** `B` to `C` — the straight-line `m` [Post. 1] — and draw the parallel `g` to `m`
   through the apex `A` [Prop. 1.31].
3. **Copy the given angle at `E`**, on the side of `m` the apex is on [Prop. 1.23, in the
   two-sided form `prop_I_23_two_sided` which carries the side control].  This is the step
   that makes the angle conjunct a *theorem*: `∠FEC` is congruent to the given angle because
   Prop. 1.23 built it that way, not because a caller said so.
4. **Produce the copied ray to the parallel.**  The ray meets `g`, at `F`.  No Postulate 5:
   the ray's line meets `m` at `E`, so it is not parallel to `m`, hence — by Prop. 1.30 —
   not parallel to `g` either, and two non-parallel distinct straight-lines meet by Def. 1.23
   alone (`lines_meet_of_not_parallel`, `Elements/Meet.lean`).
5. **Complete the parallelogram** through `C` [`exists_parallel_completion`], giving `G`.
6. **Prop. 1.41 and Prop. 1.38**: the parallelogram `FECG` and the triangle `ABC` are both
   double the triangle `AEC`, so they are equal [C.N. 2].

Step 4 is the only one that needs an argument the pictured diagram hides: *which* ray of the
copied straight-line the meet lands on.  If it landed on the far ray, `∠FEC` would be the
supplement of the copied angle, not the copy.  `onRay_of_meet_sameSide` below settles it: a
parallel of `m` lies wholly on one side of `m` (`sameSide_of_parallel`,
`Elements/BookI_30_34.lean`), the copy was made on the apex's side, and a point of the
transversal on the same side of `m` as the copy is on the copy's own ray.  This is why Prop. 1.23's **two-sided** form is used: the one-sided
`prop_I_23` cannot say which side its copy is on.

## Euclid cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

/-! ## §1 — two order auxiliaries -/

/--
AUXILIARY.  **A point off `m` is on the same side of `m` as one of two points `m` separates.**
Plane separation has exactly two sides: if `m` separates `W` from `W'` then any `A` off `m`
fails to be separated from at least one of them (`two_sides`).
-/
theorem sameSide_of_sep_pair {m : Line P} {A W W' : P} (hAm : ¬ On A m)
    (hsep : Sep m W W') : SameSide m A W ∨ SameSide m A W' := by
  rcases sameSide_or_sep hAm hsep.1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hAm, hsep.2.1,
      ElemPlane.two_sides hsep.1 hAm hsep.2.1 (sep_symm h).2.2 hsep.2.2⟩

/--
AUXILIARY.  **Which ray of a transversal a meet lands on.**  `fe` carries `E`, `W` and `F`;
`E` is on `m` and `W`, `F` are not.  If `W` and `F` are on the *same* side of `m` then `F` is
on the ray `E→W`.

This is the step that keeps the copied angle from turning into its supplement: `Btw W E F` is
exactly the configuration in which `m` would separate `W` from `F`.
-/
theorem onRay_of_meet_sameSide [ElemDim P] {m fe : Line P} {E W F : P}
    (hEm : On E m) (hEfe : On E fe) (hWfe : On W fe) (hFfe : On F fe)
    (hss : SameSide m F W) : OnRay E W F := by
  have hWm : ¬ On W m := hss.2.1
  have hFm : ¬ On F m := hss.1
  have hEW : E ≠ W := fun he => hWm (he ▸ hEm)
  have hEF : E ≠ F := fun he => hFm (he ▸ hEm)
  by_cases hFW : F = W
  · exact Or.inr (Or.inl hFW)
  rcases ElemPlane.btw_total hEfe hWfe hFfe hEW (Ne.symm' hFW) hEF with hb | hb | hb
  · exact onRay_of_btw hb
  · exact absurd (sep_of_btw hEm hWm hFm hb) (fun hs => (sameSide_symm hss).2.2 hs.2.2)
  · exact onRay_of_btw_mid hb

/-! ## §2 — the construction, from a bisected base -/

section Construction

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

/--
**The parallelogram double a given triangle, in a given angle — the reusable core.**

Given a triangle `AEC` and a nondegenerate given angle `d₁d₂d₃`, this produces the whole of
Euclid's figure at Prop. 1.42 *except* the bisection: the parallel `g` through the apex, the
base straight-line `m`, the two parallel sides `fe`, `gc` of the parallelogram, and the two
new vertices `F`, `G`.  The parallelogram `FECG` stands on `EC`, is **double** the triangle
[Prop. 1.41], and its angle at `E` **is** the given angle — proved, by Prop. 1.23's copy on
the apex's side of `m`, not assumed.

Stated with `Double` rather than `FigEq`, and on the triangle `AEC` rather than on a bisected
`ABC`, so that both consumers can use it unchanged: `prop_I_42_exists` below halves its own
triangle with Prop. 1.10, and `prop_I_44_exists` (`Elements/BookI_44_exists.lean`) transfers a
*half*-triangle to the place Prop. 1.44 needs the figure and asks for the double of that.
-/
theorem exists_parallelogram_double_of_triangle
    {A E C d₁ d₂ d₃ : P}
    (hnc : ¬ Collinear A E C) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g m fe gc : Line P) (F G : P),
      Parallel g m ∧ Parallel fe gc ∧
      On A g ∧ On F g ∧ On G g ∧ On E m ∧ On C m ∧
      On F fe ∧ On E fe ∧ On G gc ∧ On C gc ∧
      ¬ Collinear F E C ∧
      Double ([F, E, C, G] : Fig P) [A, E, C] ∧ AngCong F E C d₁ d₂ d₃ := by
  -- ## the base `m` and the parallel `g` through the apex
  have hAE : A ≠ E := ne₁₂_of_not_collinear hnc
  obtain ⟨ae, hAae, hEae⟩ := ElemPlane.post_1 hAE
  have hEC : E ≠ C := fun he => hnc ⟨ae, hAae, hEae, he ▸ hEae⟩
  obtain ⟨m, hEm, hCm⟩ := ElemPlane.post_1 hEC
  have hAm : ¬ On A m := fun hx => hnc ⟨m, hx, hEm, hCm⟩
  obtain ⟨g, hAg, hpar⟩ := prop_I_31 hAm
  -- ## the given angle copied at `E` on the ray `E→C`, on both sides at once  [Prop. 1.23]
  obtain ⟨F₀, W₁, W₂, hF₀ray, hEF₀, hncW₁, hncW₂, hcopy₁, hcopy₂, hsplit⟩ :=
    prop_I_23_two_sided hEC hd
  have hF₀m : On F₀ m := on_of_onRay hF₀ray hEC hEm hCm
  -- ## the copy on the apex's side of the base is the one Euclid draws
  have main : ∀ W : P, ¬ Collinear E F₀ W → AngCong d₁ d₂ d₃ F₀ E W →
      SameSide m A W →
      ∃ (g m fe gc : Line P) (F G : P),
        Parallel g m ∧ Parallel fe gc ∧
        On A g ∧ On F g ∧ On G g ∧ On E m ∧ On C m ∧
        On F fe ∧ On E fe ∧ On G gc ∧ On C gc ∧
        ¬ Collinear F E C ∧
        Double ([F, E, C, G] : Fig P) [A, E, C] ∧ AngCong F E C d₁ d₂ d₃ := by
    intro W hncW hcopy hssAW
    have hWm : ¬ On W m := hssAW.2.1
    have hEW : E ≠ W := ne₁₃_of_not_collinear hncW
    obtain ⟨fe, hEfe, hWfe⟩ := ElemPlane.post_1 hEW
    -- ## the copied straight-line meets the parallel — Def. 1.23, not Post. 5
    have hEg : ¬ On E g := fun hx => hpar.2 ⟨E, hx, hEm⟩
    have hfeg : fe ≠ g := fun he => hEg (he ▸ hEfe)
    have hnp : ¬ Parallel fe g := by
      intro hfg
      rcases prop_I_30 hfg (parallel_symm hpar) with he | hp
      · exact hWm (he ▸ hWfe)
      · exact hp.2 ⟨E, hEfe, hEm⟩
    obtain ⟨F, hFfe, hFg⟩ := lines_meet_of_not_parallel hfeg hnp
    have hFm : ¬ On F m := off_of_parallel hpar hFg
    have hFE : F ≠ E := fun he => hFm (he ▸ hEm)
    -- ## the meet is on the copied *ray*, so `∠FEC` is the copy and not its supplement
    have hssFW : SameSide m F W :=
      sameSide_trans (sameSide_of_parallel (parallel_symm hpar) hFg hAg) hssAW
    have hray : OnRay E W F := onRay_of_meet_sameSide hEm hEfe hWfe hFfe hssFW
    have hang : AngCong F E C d₁ d₂ d₃ :=
      angCong_trans'
        (angCong_symm (ElemAngleArm.arm (Y := C) hray hFE))
        (angCong_trans' (ElemPlane.angCong_rev W E C)
          (angCong_trans' (ElemAngleArm.arm (Y := W) hF₀ray (Ne.symm' hEF₀))
            (angCong_symm hcopy)))
    -- ## the parallelogram is completed through `C`  [Def. 1.23 again]
    obtain ⟨gc, G, hCgc, hGgc, hGg, hpar₁⟩ :=
      exists_parallel_completion hEC hpar hFg hEm hCm hFfe hEfe
    -- ## the parallelogram is double the triangle  [Prop. 1.41]
    have hdbl : Double ([F, E, C, G] : Fig P) [A, E, C] :=
      prop_I_41 hpar hpar₁ hGg hAg hFg hEm hCm hFfe hEfe hGgc hCgc
    have hncFEC : ¬ Collinear F E C :=
      fun ⟨l, hFl, hEl, hCl⟩ => hFm (ElemPlane.line_unique hEC hEl hCl hEm hCm ▸ hFl)
    exact ⟨g, m, fe, gc, F, G, hpar, hpar₁, hAg, hFg, hGg, hEm, hCm, hFfe, hEfe,
      hGgc, hCgc, hncFEC, hdbl, hang⟩
  rcases sameSide_of_sep_pair hAm (hsplit m hEm hF₀m) with hs | hs
  · exact main W₁ hncW₁ hcopy₁ hs
  · exact main W₂ hncW₂ hcopy₂ hs

/--
**Proposition 1.42 — the existential form, and the SELECTED PRIMARY for Prop. 1.42.**

> To construct, in a given rectilinear angle, a parallelogram equal to a given triangle.

Given a triangle `ABC` and a nondegenerate given angle `d₁d₂d₃`, and given **nothing else**,
there are two parallels `g`, `m`, two more parallels `fe`, `gc`, and points `E`, `F`, `G`
making the parallelogram `FECG`, equal to the triangle, whose angle at `E` is the given angle.

Both defects of the earlier forms are gone: no part of the figure is received, and the angle
conjunct is *constructed* — `AngCong F E C d₁ d₂ d₃` does not occur among the premises and
cannot be discharged by returning one.  `prop_I_42` and `prop_I_42_median` are retained as
family variants for callers who already hold a diagram (`docs/STAGE-DESIGNATION.md` §8).
-/
theorem prop_I_42_exists {A B C d₁ d₂ d₃ : P}
    (hnc : ¬ Collinear A B C) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g m fe gc : Line P) (E F G : P),
      Parallel g m ∧ Parallel fe gc ∧
      On A g ∧ On F g ∧ On G g ∧ On B m ∧ On E m ∧ On C m ∧
      On F fe ∧ On E fe ∧ On G gc ∧ On C gc ∧
      ¬ Collinear F E C ∧
      FigEq ([A, B, C] : Fig P) [F, E, C, G] ∧ AngCong F E C d₁ d₂ d₃ := by
  -- ## the base is bisected  [Prop. 1.10]
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  obtain ⟨ab, hAab, hBab⟩ := ElemPlane.post_1 hAB
  have hBC : B ≠ C := fun he => hnc ⟨ab, hAab, hBab, he ▸ hBab⟩
  obtain ⟨n, hBn, hCn⟩ := ElemPlane.post_1 hBC
  obtain ⟨E, hBEC, hmid⟩ := prop_I_10 hBC
  have hEn : On E n := onMid_of_btw hBEC hBn hCn
  have hEC : E ≠ C := ne₂₃_of_btw hBEC
  have hncAEC : ¬ Collinear A E C :=
    fun ⟨l, hAl, hEl, hCl⟩ =>
      hnc ⟨n, ElemPlane.line_unique hEC hEl hCl hEn hCn ▸ hAl, hBn, hCn⟩
  -- ## the parallelogram, double the half-triangle  [Props. 1.23, 1.31, 1.41]
  obtain ⟨g, m, fe, gc, F, G, hpar, hpar₁, hAg, hFg, hGg, hEm, hCm, hFfe, hEfe,
    hGgc, hCgc, hncFEC, hdbl₂, hang⟩ := exists_parallelogram_double_of_triangle hncAEC hd
  -- ## the triangle is double the same half-triangle  [`dissect_cevian` and Prop. 1.38]
  have hdbl₁ : Double ([A, B, C] : Fig P) [A, E, C] :=
    ⟨[A, B, E], [E, C, A], dissect_cevian hnc hBEC, prop_I_38_median hnc hBEC hmid,
      figEq_rot ⟨[E, C], [A], rfl, rfl⟩⟩
  have hBm : On B m := ElemPlane.line_unique hEC hEn hCn hEm hCm ▸ hBn
  exact ⟨g, m, fe, gc, E, F, G, hpar, hpar₁, hAg, hFg, hGg, hBm, hEm, hCm, hFfe, hEfe,
    hGgc, hCgc, hncFEC, double_congr hdbl₁ hdbl₂ (figEq_refl _), hang⟩

end Construction

end Elements

/-! ## Audit -/

namespace Elements

/-- info: 'Elements.sameSide_of_sep_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameSide_of_sep_pair

/-- info: 'Elements.onRay_of_meet_sameSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms onRay_of_meet_sameSide

/--
info: 'Elements.exists_parallelogram_double_of_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_parallelogram_double_of_triangle

/-- info: 'Elements.prop_I_42_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_42_exists

/-! The elaborated type, pinned: the only premises are the triangle and the given angle.  No
part of the figure, no order fact, and — the WS-A2 acceptance item — no `AngCong` premise for
the conclusion's angle conjunct to be discharged from. -/

/--
info: @prop_I_42_exists : ∀ {P : Type u_1} [inst : ElemPlane P] [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [inst_9 : ElemArea P] [ElemAreaHalves P]
  {A B C d₁ d₂ d₃ : P},
  ¬Collinear A B C →
    ¬Collinear d₁ d₂ d₃ →
      ∃ g m fe gc E F G,
        Parallel g m ∧
          Parallel fe gc ∧
            On A g ∧
              On F g ∧
                On G g ∧
                  On B m ∧
                    On E m ∧
                      On C m ∧
                        On F fe ∧
                          On E fe ∧
                            On G gc ∧ On C gc ∧ ¬Collinear F E C ∧ FigEq [A, B, C] [F, E, C, G] ∧ AngCong F E C d₁ d₂ d₃
-/
#guard_msgs in
#check @prop_I_42_exists

end Elements
