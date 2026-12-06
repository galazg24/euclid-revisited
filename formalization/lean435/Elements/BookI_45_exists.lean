module

public import Elements.BookI_44_exists
public import Elements.BookI_43_45

@[expose] public section


/-!
# Book I, Proposition 1.45 — the parallelograms placed side by side

Work stream **WS-A4** of `docs/PLAN-V6.md`, first half: the **assembly**.  Given a figure
already divided into triangles, this file constructs *one* parallelogram equal to it, in the
given angle, of any arity whatever — no fixed quadrilateral case, no list of polygon cases.
The triangulation itself is the other half, and lives in `Elements/BookI_45_simple.lean`.

## What Euclid does, and what has to be proved

> "And let the parallelogram `FH`, equal to the triangle `ABD`, have been constructed in the
> angle `HKF`, which is equal to `E` [Prop. 1.42].  And let the parallelogram `GM`, equal to
> the triangle `DBC`, have been applied to the straight-line `GH` in the angle `GHM`, which
> is equal to `E` [Prop. 1.44]."

The first parallelogram is `prop_I_42_exists` (WS-A2); each further one is
`prop_I_44_exists_side` (WS-A3, with this stage's side clause) applied to the **side** of the
figure so far.  What Euclid then asserts, and what V5's `prop_I_45` *received* as the four
premises `hparₘₖ`, `hparₘₗ`, `hAXB`, `hDYC`, is that the two parallelograms placed side by
side are **one** parallelogram.  Here it is proved, in `applied_parallelogram_step`:

* `Btw D C M` — Euclid's "`KH` and `HM` are in a straight-line".  His argument, verbatim:
  the angle at the far corner of the standing parallelogram and the applied angle are both
  the given angle; the first, with the angle at the shared side, makes two right-angles
  [Prop. 1.29, same-side interior angles, since the two sides of the parallelogram are
  parallel]; so the applied angle does too, and the two straight-lines are one [Prop. 1.14].
* `On L g` — the other pair of sides is in a straight-line, by uniqueness of the parallel
  through a point [Prop. 1.30]: `AL` and `AB` are both parallel to `DCM` and both pass
  through `A`.
* `Btw L A B` — plane separation: the applied parallelogram lies on the far side of the
  shared side (that is the side clause of `prop_I_44_exists_side`), the standing one on the
  near side, and the crossing of the two straight-lines is `A` itself
  [`btw_of_sep_of_meet`].
* the two remaining parallelisms, by Prop. 1.30 again.

With those six facts `dissect_parallelogram_transversal` applies — **reused verbatim, not
reimplemented** — and cuts the enlarged parallelogram into the standing one and the new one.
`dissect_refine` (`Elements/Area.lean`) then replaces the standing piece by its own
accumulated dissection, so the parts of the final parallelogram correspond one for one to the
triangles of the figure, and C.N. 2 for figures closes the argument.

## The invariant

Everything is carried by `[A, B, D, C]`, the parallelogram built so far, in exactly the
vertex order `dissect_parallelogram_transversal` uses: `A`, `B` on `g`; `C`, `D` on the
parallel `h`; `A`, `C` on `k`; `B`, `D` on the parallel `l`.  The next parallelogram is
applied to the side `AC`, so the *closing* edge of the list is always the next chord — which
is why the standing piece comes back out of the transversal lemma as the list `[A, B, D, C]`
unchanged, with no rotation to transport a `Dissect` along.  `g`, `h`, `l`, `B` and `D` never
move; only `k`, `A` and `C` advance.

The angle is carried at `D`, the corner *diagonally opposite* the one Prop. 1.44 stands in.
That is Euclid's `∠HKF`: it is the angle his Prop. 1.29 step needs, and it is equal to the
angle at `B` because opposite angles of a parallelogram are equal — here it simply is what
Prop. 1.42 and each Prop. 1.44 hand back, transported along the growing side by
arm-invariance.

Euclid is cited by number against `vendor/fitzpatrick/Book01`.
-/

namespace Elements

universe u

variable {P : Type u} [ElemPlane P]

section FortyFive

variable [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P]
  [ElemAngleArm P] [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P]
  [ElemArea P] [ElemAreaHalves P]

omit [ElemDim P] [ElemCircleRay P] [ElemCircleCircle P] [ElemSAS P] [ElemAngleArm P]
  [ElemAngleCN5 P] [ElemAngles P] [ElemParallel P] [ElemAreaHalves P] in
/-- AUXILIARY.  `Forall2` respects appending one entry on the right.  (List bookkeeping: the
parts of the growing parallelogram are appended in the order of the triangles.) -/
theorem forall2_figEq_snoc {ps qs : List (Fig P)} {p q : Fig P}
    (h : Forall2 FigEq ps qs) (hpq : FigEq p q) :
    Forall2 FigEq (ps ++ [p]) (qs ++ [q]) := by
  induction ps generalizing qs with
  | nil =>
      cases qs with
      | nil => exact ⟨hpq, trivial⟩
      | cons b bs => exact absurd h (by simp [Forall2])
  | cons a as ih =>
      cases qs with
      | nil => exact absurd h (by simp [Forall2])
      | cons b bs => exact ⟨h.1, ih h.2⟩

/-! ## §1  One triangle more -/

/--
**The side-by-side step** — the mathematical content of Prop. 1.45.

`[A, B, D, C]` is a parallelogram standing in the given angle at `D`; `XYZ` is the next
triangle of the figure.  Then there is a *larger* parallelogram `[A', B, D, C']`, again
standing in the given angle at `D` and on the same two parallels `g`, `h`, which the chord
`AC` divides into the given parallelogram and one equal to `XYZ`.

Nothing about the enlarged figure is assumed: the four parallelisms and the two orders that
`dissect_parallelogram_transversal` requires — and that V5's `prop_I_45` received as
`hparₘₖ`, `hparₘₗ`, `hAXB`, `hDYC` — are all derived here, by Props. 1.14, 1.29 and 1.30 and
by plane separation, from the existential output of Prop. 1.44 alone.
-/
theorem applied_parallelogram_step
    {g h k l : Line P} {A B C D X Y Z d₁ d₂ d₃ : P}
    (hgh : Parallel g h) (hkl : Parallel k l)
    (hAg : On A g) (hBg : On B g) (hCh : On C h) (hDh : On D h)
    (hAk : On A k) (hCk : On C k) (hBl : On B l) (hDl : On D l)
    (hang : AngCong B D C d₁ d₂ d₃)
    (hT : ¬ Collinear X Y Z) (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (k' : Line P) (A' C' : P),
      Parallel k' l ∧ On A' g ∧ On C' h ∧ On A' k' ∧ On C' k' ∧
      AngCong B D C' d₁ d₂ d₃ ∧
      Dissect ([A', B, D, C'] : Fig P) [[A, B, D, C], [C, C', A', A]] ∧
      FigEq ([X, Y, Z] : Fig P) [C, C', A', A] := by
  -- ## the nondegeneracies the two parallelisms already carry
  have hAh : ¬ On A h := off_of_parallel hgh hAg
  have hBh : ¬ On B h := off_of_parallel hgh hBg
  have hAC : A ≠ C := fun he => hAh (he ▸ hCh)
  have hDk : ¬ On D k := off_of_parallel (parallel_symm hkl) hDl
  have hCl : ¬ On C l := fun hCl => hkl.2 ⟨C, hCk, hCl⟩
  have hkg : k ≠ g := fun he => hgh.2 ⟨C, he ▸ hCk, hCh⟩
  have hDC : D ≠ C := fun he => hDk (he ▸ hCk)
  have hBD : B ≠ D := fun he => hBh (he ▸ hDh)
  -- ## Prop. 1.44, applied to the side `AC` **on the far side of it from the figure**
  obtain ⟨kl₂, ah₂, fe₂, L, M, hpar_k_kl₂, hpar_ah_fe, hLkl₂, hMkl₂, hAah₂, hLah₂, hCfe₂,
    hMfe₂, hncACM, hsepDL, hsepDM, hfigT, hangACM⟩ :=
    prop_I_44_exists_side hAC hT hd hAk hCk hDk
  -- ## the two straight-lines `DC` and `CM` are one  [Props. 1.29, 1.14]
  -- the transversal configuration: the parallels `k`, `l` cut by the side `h`
  obtain ⟨A₂, hA₂⟩ := ElemPlane.btw_extend hAC
  obtain ⟨B₂, hB₂⟩ := ElemPlane.btw_extend hBD
  obtain ⟨E, hDCE⟩ := ElemPlane.btw_extend hDC
  have hA₂k : On A₂ k := on₃_of_btw hA₂ hAk hCk
  have hB₂l : On B₂ l := on₃_of_btw hB₂ hBl hDl
  have hcfg : TransConfig k l h A₂ C A B₂ D B :=
    { gne := hkl.1
      Gg := hCk, Gi := hCh, Hh := hDl, Hi := hDh
      Hg := hDk, Gh := hCl
      Ag := hA₂k, Bg := hAk, AGB := ElemPlane.btw_symm hA₂
      Ch := hB₂l, Dh := hBl, CHD := ElemPlane.btw_symm hB₂
      BD := sameSide_of_parallel (parallel_symm hgh) hAg hBg }
  have hsum : SumTwoRight A C D C D B :=
    (prop_I_29 hcfg hkl (ElemPlane.btw_symm hDCE)).2.2
  -- the supplement of `∠DCA` along `Btw D C E` is the angle at the far corner
  have hncDCA : ¬ Collinear D C A := fun ⟨n, hDn, hCn, hAn⟩ =>
    hDk (ElemPlane.line_unique hAC.symm hCn hAn hCk hAk ▸ hDn)
  have hACE : AngCong C D B A C E :=
    hsum.2 hDCE hncDCA (ElemPlane.angCong_rev A C D)
  -- the applied angle equals it, so the two straight-lines are one  [Prop. 1.14]
  have hACM : AngCong A C M A C E :=
    angCong_trans' (angCong_trans' hangACM (angCong_symm hang))
      (angCong_trans' (ElemPlane.angCong_rev B D C) hACE)
  have hDCM : Btw D C M := prop_I_14 hAC hAk hCk hsepDM hDCE hACM
  -- ## the far side of the enlarged figure, and the two remaining parallelisms
  have hMh : On M h := on₃_of_btw hDCM hDh hCh
  have hCM : C ≠ M := ne₂₃_of_btw hDCM
  have hDM : D ≠ M := ne₁₃_of_btw hDCM
  have hfe₂h : fe₂ = h := ElemPlane.line_unique hCM hCfe₂ hMfe₂ hCh hMh
  have hah₂g : ah₂ = g := by
    rcases prop_I_30 (hfe₂h ▸ hpar_ah_fe) hgh with he | hp
    · exact he
    · exact absurd hp (fun hp => hp.2 ⟨A, hAah₂, hAg⟩)
  have hLg : On L g := hah₂g ▸ hLah₂
  have hlh : l ≠ h := fun he => hgh.2 ⟨B, hBg, he ▸ hBl⟩
  have hkl₂l : Parallel kl₂ l := by
    have h₁ : Parallel kl₂ k := parallel_symm hpar_k_kl₂
    have h₂ : Parallel l k := parallel_symm hkl
    rcases prop_I_30 h₁ h₂ with he | hp
    · exact absurd (ElemPlane.line_unique hDM hDl (he ▸ hMkl₂) hDh hMh) hlh
    · exact hp
  -- ## the enlarged base: the crossing of the chord with `g` is `A` itself
  have hssBD : SameSide k B D := sameSide_of_parallel hkl hBl hDl
  have hsepLB : Sep k L B :=
    sep_of_sep_of_sameSide (sep_symm hsepDL) (sameSide_symm hssBD)
  have hLAB : Btw L A B := btw_of_sep_of_meet hkg hAk hAg hLg hBg hsepLB
  -- ## the chord divides the enlarged parallelogram  [the transversal producer, verbatim]
  have hdis : Dissect ([L, B, D, M] : Fig P) [[A, B, D, C], [C, M, L, A]] :=
    dissect_parallelogram_transversal hgh hkl₂l hpar_k_kl₂ hkl hLg hBg hMh hDh
      hLkl₂ hMkl₂ hBl hDl hAg hCh hAk hCk hLAB hDCM
  -- ## the given angle, carried along the produced side  [arm-invariance]
  have hangnew : AngCong B D M d₁ d₂ d₃ :=
    angCong_trans'
      (angCong_trans' (ElemPlane.angCong_rev B D M)
        (angCong_symm (ElemAngleArm.arm (onRay_of_btw hDCM) (Ne.symm' hDM))))
      (angCong_trans' (ElemPlane.angCong_rev C D B) hang)
  exact ⟨kl₂, L, M, hkl₂l, hLg, hMh, hLkl₂, hMkl₂, hangnew, hdis,
    figEq_trans hfigT (figEq_rot ⟨[A], [C, M, L], rfl, rfl⟩)⟩

/-! ## §2  All the remaining triangles -/

/--
**The induction over the triangulation.**  Each triangle of the list is applied to the side
of the parallelogram built so far; the parts of the dissection accumulate in the order of the
triangles, and the two parallels `g`, `h` and the two vertices `B`, `D` never move.

This is Euclid's "*and so on*" — his Prop. 1.45 proves the two-triangle case and remarks that
more sides go the same way.  Here the arity is arbitrary and the remark is the induction.
-/
theorem applied_parallelogram_list {d₁ d₂ d₃ : P} (hd : ¬ Collinear d₁ d₂ d₃) :
    ∀ (ts : List (P × P × P)), (∀ t ∈ ts, ¬ Collinear t.1 t.2.1 t.2.2) →
    ∀ {g h k l : Line P} {A B C D : P} {qs : List (Fig P)},
      Parallel g h → Parallel k l →
      On A g → On B g → On C h → On D h → On A k → On C k → On B l → On D l →
      AngCong B D C d₁ d₂ d₃ → Dissect ([A, B, D, C] : Fig P) qs →
      ∃ (k' : Line P) (A' C' : P) (rs : List (Fig P)),
        Parallel k' l ∧ On A' g ∧ On B g ∧ On C' h ∧ On D h ∧
        On A' k' ∧ On C' k' ∧ On B l ∧ On D l ∧
        AngCong B D C' d₁ d₂ d₃ ∧ Dissect ([A', B, D, C'] : Fig P) (qs ++ rs) ∧
        Forall2 FigEq (ts.map fun t => ([t.1, t.2.1, t.2.2] : Fig P)) rs := by
  intro ts
  induction ts with
  | nil =>
      intro _ g h k l A B C D qs hgh hkl hAg hBg hCh hDh hAk hCk hBl hDl hang hdis
      exact ⟨k, A, C, [], hkl, hAg, hBg, hCh, hDh, hAk, hCk, hBl, hDl, hang,
        by simpa using hdis, trivial⟩
  | cons t ts ih =>
      intro hts g h k l A B C D qs hgh hkl hAg hBg hCh hDh hAk hCk hBl hDl hang hdis
      obtain ⟨k₁, A₁, C₁, hkl₁, hA₁g, hC₁h, hA₁k₁, hC₁k₁, hang₁, hdis₁, hfig₁⟩ :=
        applied_parallelogram_step hgh hkl hAg hBg hCh hDh hAk hCk hBl hDl hang
          (hts t (by simp)) hd
      -- the standing piece is refined in place by everything already built
      have hdis₂ : Dissect ([A₁, B, D, C₁] : Fig P) (qs ++ [[C, C₁, A₁, A]]) := by
        have := dissect_refine (F := ([A₁, B, D, C₁] : Fig P)) (pre := []) (post := [[C, C₁, A₁, A]])
          hdis (by simpa using hdis₁)
        simpa using this
      obtain ⟨k', A', C', rs, hkl', hA'g, hBg', hC'h, hDh', hA'k', hC'k', hBl', hDl',
        hang', hdis', hrs⟩ :=
        ih (fun t' ht' => hts t' (by simp [ht'])) hgh hkl₁ hA₁g hBg hC₁h hDh hA₁k₁ hC₁k₁
          hBl hDl hang₁ hdis₂
      refine ⟨k', A', C', [C, C₁, A₁, A] :: rs, hkl', hA'g, hBg', hC'h, hDh', hA'k', hC'k',
        hBl', hDl', hang', ?_, ⟨hfig₁, hrs⟩⟩
      simpa using hdis'

/-! ## §3  Proposition 1.45, for a figure already divided into triangles -/

/--
**Proposition 1.45 — the construction, for any figure divided into triangles.**

> To construct, in a given rectilinear angle, a parallelogram equal to a given rectilinear
> figure.

The figure `vs` is *any* figure divided into any nonempty list of triangles — no arity is
fixed and no shape is assumed — and the conclusion is a parallelogram equal to it, standing
in the given angle, produced together with its two pairs of parallels.  Nothing about the
parallelogram is received: Prop. 1.42 builds the first, each Prop. 1.44 the next, and
`applied_parallelogram_step` proves that they make one figure.

`prop_I_45_exists` (`Elements/BookI_45_simple.lean`) is this theorem with the division into
triangles discharged as well, for a simple rectilinear figure.
-/
theorem prop_I_45_exists_of_triangles {vs : Fig P} {T : P × P × P} {ts : List (P × P × P)}
    {d₁ d₂ d₃ : P}
    (hdis : Dissect vs (([T.1, T.2.1, T.2.2] : Fig P) ::
      ts.map fun t => ([t.1, t.2.1, t.2.2] : Fig P)))
    (hT : ¬ Collinear T.1 T.2.1 T.2.2)
    (hts : ∀ t ∈ ts, ¬ Collinear t.1 t.2.1 t.2.2)
    (hd : ¬ Collinear d₁ d₂ d₃) :
    ∃ (g h k l : Line P) (A B C D : P),
      Parallel g h ∧ Parallel k l ∧
      On A g ∧ On B g ∧ On C h ∧ On D h ∧ On A k ∧ On C k ∧ On B l ∧ On D l ∧
      FigEq vs [A, B, D, C] ∧ AngCong B D C d₁ d₂ d₃ := by
  obtain ⟨Ta, Tb, Tc⟩ := T
  -- ## the first triangle: Prop. 1.42, in the given angle
  obtain ⟨g₀, m₀, fe, gc, E, F, G, hpar₀, hparfg, hAg₀, hFg₀, hGg₀, hBm₀, hEm₀, hCm₀,
    hFfe, hEfe, hGgc, hCgc, hncFEC, hfig₀, hang₀⟩ := prop_I_42_exists hT hd
  have hconv : ConvexFig ([G, F, E, Tc] : Fig P) :=
    convexFig_parallelogram hpar₀ (parallel_symm hparfg) hGg₀ hFg₀ hCm₀ hEm₀ hGgc hCgc
      hFfe hEfe
  have hstart : Dissect ([G, F, E, Tc] : Fig P) [[G, F, E, Tc]] := Dissect.refl hconv
  have hfigstart : FigEq ([Ta, Tb, Tc] : Fig P) [G, F, E, Tc] :=
    figEq_trans hfig₀ (figEq_rot ⟨[F, E, Tc], [G], rfl, rfl⟩)
  -- ## every further triangle, by Prop. 1.44 applied to the side
  obtain ⟨k', A', C', rs, hkl', hA'g, hBg', hC'h, hDh', hA'k', hC'k', hBl', hDl',
    hang', hdis', hrs⟩ :=
    applied_parallelogram_list hd ts hts hpar₀ (parallel_symm hparfg) hGg₀ hFg₀ hCm₀ hEm₀
      hGgc hCgc hFfe hEfe hang₀ hstart
  refine ⟨g₀, m₀, k', fe, A', F, C', E, hpar₀, hkl', hA'g, hBg', hC'h, hDh', hA'k', hC'k',
    hBl', hDl', ?_, hang'⟩
  exact ElemArea.cn2_fig hdis hdis' ⟨hfigstart, hrs⟩

end FortyFive

/-! ## Audit

Guard scope, per lesson L4: this detects `axiom`/`sorry` reaching these theorems, and
nothing else. -/

/-- info: 'Elements.applied_parallelogram_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms applied_parallelogram_step

/-- info: 'Elements.applied_parallelogram_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms applied_parallelogram_list

/-- info: 'Elements.prop_I_45_exists_of_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_I_45_exists_of_triangles

end Elements
