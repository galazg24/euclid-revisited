import ElementsModel.Area
import ElementsModel.Parallel
import Elements

/-!
# The thirteen named hypotheses of `elements/`, witnessed over ℂ

**What this module is for.**  `elements/` threads thirteen *named hypotheses* —
`abbrev …Hyp` declarations, each an ordinary function parameter rather than a field of a
class or an `axiom`.  They are listed in `tools/named-hypotheses.baseline`.  Before this
module the coordinate model said nothing about any of them: the string `Hyp` did not occur
anywhere under `elements-model/` or `model/`, which is exactly what the V3 audit finding
`V3-CUR-008` records ("the coordinate model discharges none of the named hypotheses").

This module closes that gap.  Every one of the thirteen is proved **at ℂ**.

**What a theorem `…Hyp ℂ` does and does not mean.**  It does *not* discharge the hypothesis
for a generic carrier `P`, and it does not remove a single binder from a proposition of
`elements/`.  What it establishes is **satisfiability**: each named hypothesis holds in a
model of the whole twelve-class base, so none of them is inconsistent with it, none of them
is secretly refutable, and the residues the development still carries are residues of
*something true about the Euclidean plane* rather than of an oversight.  Combined with
`ElementsModel.elements_base_consistent`, the reading is: the base is consistent, and it
stays consistent with any subset of the thirteen adjoined.

**Two provenance classes, kept visibly apart.**

* *Derived generically, then instantiated.*  **Nine** of the thirteen already have a
  `P`-generic proof in `elements/` — the neutral I.8 chain and its consequences.  For those
  the honest thing is a one-line instantiation at ℂ, **not** a re-proof by coordinates: a
  coordinate re-proof would be weaker evidence, not stronger, and would suggest the generic
  theorem was in doubt.  §2 does this and says so in each doc-comment.
* *Proved analytically over ℂ.*  The remaining **four** have no generic proof, and for those
  the model proof is the only evidence there is: §1 (`SegNondegHyp` analytically, and
  `EquidistOffLineHyp` as its corollary through the WS-E2 equivalence), §3 (`ApexHyp`) and
  §5 (`SquareLtHyp`).

**`SegNondegHyp` and the disputed non-derivability claim.**  `SegNondegHyp` is the one whose
*non*-derivability from the base is asserted in `Elements/BookI_Equidist.lean` and marked
**DISPUTED** there (`docs/WS-E3-FEASIBILITY.md` §1.5).  `segNondegHyp_model` settles the one
direction that can be settled by a model: the hypothesis is **consistent** with the base.
It says nothing about derivability, and it is not offered as saying anything about it.  By
WS-E2's equivalence (`Elements.segNondegHyp_of_equidistOffLineHyp` and
`Elements.equidistOffLineHyp`) the same verdict transfers to `EquidistOffLineHyp`.

**`ApexHyp` and `SquareLtHyp`** were the two hypotheses that still burdened numbered
propositions after WS-A and WS-E2 (I.39/I.40 and I.48), and both carried real audit weight;
§3 and §5 prove them outright over ℂ.  Stage V6's WS-A6 has since discharged `SquareLtHyp`
*generically*, over the declared base rather than at this one model
(`Elements.squareLtHyp_neutral`, `Elements/BookI_SquareLt.lean`), so `ApexHyp` (I.39, I.40) is
now the only one of the two still burdening a numbered proposition; `squareLtHyp_model` below
is unchanged and is kept as the same evidence it always was — that the hypothesis is not
merely consistent with the base but true of the concrete plane — even though it is no longer
needed to discharge anything.

**Guards.**  Every declaration below carries a `#guard_msgs`-checked `#print axioms`
(§6), so the file is machine-checked to introduce no `axiom` and no `sorry`.  §6 also
carries `#guard_msgs`-checked `#check`s printing the *fully elaborated* statement of the
thirteen, because `#print axioms` cannot see a surviving hypothesis parameter — the
elaborated types are what show that each theorem really is the named `abbrev` at ℂ, with no
extra premise smuggled in.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped NNReal InnerProductSpace Real

/-! ## §1  The segment layer: `SegNondegHyp`, `EquidistOffLineHyp`

Both are proved here; the first analytically, the second as its corollary.
-/

/--
**`SegNondegHyp ℂ` — PROVED ANALYTICALLY.**

> "The centre of a circle does not lie on that circle": `SegCong O O O T → O = T`.

Over ℂ, `SegCong O O O T` *is* `dist O O = dist O T`, so the whole content is
`dist_self` followed by `dist_eq_zero`.  Three lines, and they decide the question the
repository has carried since stage E18 as far as a model can decide it: the hypothesis is
**satisfiable** on the twelve-class base.  It is not, and cannot be, a claim about
derivability.
-/
theorem segNondegHyp_model : Elements.SegNondegHyp ℂ := by
  intro O T h
  have h' : dist O O = dist O T := h
  rw [dist_self] at h'
  exact (dist_eq_zero.mp h'.symm)

/--
**`EquidistOffLineHyp ℂ` — DERIVED, from `SegNondegHyp ℂ`.**

`Elements.equidistOffLineHyp` is the `P`-generic implication
`SegNondegHyp P → EquidistOffLineHyp P` (`Elements/BookI_Equidist.lean`), proved from
`equidist_off_line` plus the four non-degeneracy side conditions, which `SegNondegHyp`
supplies.  WS-E2 proved the converse (`Elements.segNondegHyp_of_equidistOffLineHyp`), so the
two are equivalent and this instance is the same fact as the one above, re-stated.

Recorded separately because `EquidistOffLineHyp` is the name the audit register carries and
because the *pair* being satisfiable is what the equivalence is worth.  Note that no
proposition of `elements/` has carried either binder since WS-E2 discharged them in place.
-/
theorem equidistOffLineHyp_model : Elements.EquidistOffLineHyp ℂ :=
  Elements.equidistOffLineHyp segNondegHyp_model

/-! ## §2  Instantiations of the `P`-generic discharges

Nine of the thirteen are theorems for **every** carrier of the base, proved in `elements/`
by the neutral I.8 chain (`Elements/I8Derivation.lean`, `Elements/TriIneqNeutral.lean`,
`Elements/NeutralAngleCN.lean`, `Elements/BookI_30.lean`, `Elements/BookI_AngTri.lean`) and
packaged in `Elements/BookI_08_neutral.lean` §2.

Each is instantiated at ℂ below, deliberately as a **one-liner**.  Proving them again by
coordinates would be strictly weaker evidence — it would establish at one carrier what is
already established at all of them — and would read as hedging on the generic proof.  The
value of these nine lines is only that the ℂ column of the audit table is complete and
mechanically checked, so that "thirteen of thirteen" is a fact about declarations in this
repository and not a claim assembled by hand across two packages.
-/

/-- **`SSSHyp ℂ`** — the neutral Prop. 1.8 (`Elements.sssHyp_neutral`) at ℂ.  Generic, not
analytic: see the section header. -/
theorem sssHyp_model : Elements.SSSHyp ℂ := Elements.sssHyp_neutral

/-- **`AngleTransferHyp ℂ`** — `Elements.angleTransferNeutral` at ℂ. -/
theorem angleTransferHyp_model : Elements.AngleTransferHyp ℂ := Elements.angleTransferNeutral

/-- **`TriIneqHyp ℂ`** (Prop. 1.20) — `Elements.triIneqHyp_neutral` at ℂ.

Derived generically rather than proved from the metric triangle inequality.  The analytic
route is available (`SumSegGt` would need its `Btw` witness built by hand) but it would
prove less. -/
theorem triIneqHyp_model : Elements.TriIneqHyp ℂ := Elements.triIneqHyp_neutral

/-- **`I18Hyp ℂ`** (Prop. 1.18) — `Elements.i18Hyp_neutral` at ℂ. -/
theorem i18Hyp_model : Elements.I18Hyp ℂ := Elements.i18Hyp_neutral

/-- **`AngSumCongrHyp ℂ`** (C.N. 2 for angles) — `Elements.angSumCongrHyp_neutral` at ℂ. -/
theorem angSumCongrHyp_model : Elements.AngSumCongrHyp ℂ := Elements.angSumCongrHyp_neutral

/-- **`AngDiffCongrHyp ℂ`** (C.N. 3 for angles) — `Elements.angDiffCongrHyp_neutral` at ℂ.
This is the one hypothesis of the thirteen that the neutral chain *introduced*; it is
discharged generically at its introduction site and instantiated here for completeness. -/
theorem angDiffCongrHyp_model : CopiedCrossbar.AngDiffCongrHyp ℂ :=
  Elements.angDiffCongrHyp_neutral

/-- **`AngRayUniqueHyp ℂ`** — `Elements.angRayUniqueHyp` at ℂ. -/
theorem angRayUniqueHyp_model : Elements.AngRayUniqueHyp ℂ := Elements.angRayUniqueHyp

/-- **`AngTrichotomyHyp ℂ`** — `Elements.angTrichotomyHyp_of_sss_tri` at ℂ.
**[V6, WS-B1–B2.]** `angTrichotomyHyp_of_sss_tri` no longer takes an explicit argument at
all — WS-B1 removed `sss` (applied internally as `Elements.sssHyp_neutral`) and WS-B2
removed `tri` (applied internally as `Elements.triIneqHyp_order`) — so this call supplies
nothing; `sssHyp_model`/`triIneqHyp_model` above are otherwise unused by this file's own
wiring but kept as the ℂ instances of their hypotheses, per the file's
one-liner-per-hypothesis discipline. -/
theorem angTrichotomyHyp_model : Elements.AngTrichotomyHyp ℂ :=
  Elements.angTrichotomyHyp_of_sss_tri

/-- **`AngTotalityHyp ℂ`** — the re-association of the previous one
(`Elements.angTotalityHyp_of_angTrichotomyHyp`). -/
theorem angTotalityHyp_model : Elements.AngTotalityHyp ℂ :=
  Elements.angTotalityHyp_of_angTrichotomyHyp angTrichotomyHyp_model

/-! ## §3  `ApexHyp` — proved analytically

> Triangles standing on equal bases of one of two parallels, with their apexes on the other,
> are equal.

`FigEq` in this model is equality of the absolute shoelace sum, so the proposition is
"equal base, equal height ⟹ equal area" and the proof is three lines of bilinear algebra
once the configuration is in coordinates:

* `m` is the span of `B`, `C`; put `u := C - B`.  Then `E - B = a • u` and `F - B = b • u`
  for reals `a`, `b` (`mem_line_iff`, `exists_smul_of_cross_eq_zero`).
* `g ∥ m` forces `Y - X = lam • u` — this is `cross_eq_zero_of_parallel`, whose proof is the
  only real work of the section: two coplanar lines with independent directions *meet*, and
  the meet is written down explicitly by Cramer, contradicting `Parallel`.
* Twice the signed area of `[X,B,C]` is `cross (B - X) u`; twice that of `[Y,E,F]` is
  `(b - a) * cross (B - X) u`.  `SegCong B C E F` says `|b - a| = 1`.  Take absolute values.

`ApexHyp` is now the sole named hypothesis still burdening numbered propositions (I.39, I.40)
— `SquareLtHyp`, its former companion, was discharged generically at stage V6 (WS-A6) — which
is why this section is analytic and not a one-liner.
-/

/-- Twice the signed area of a triangle, as a cross product. -/
theorem shoe_triangle (a b c : ℂ) : shoe [a, b, c] = cross (b - a) (c - a) := by
  show chain [a, b, c, a] = _
  simp only [chain_cons₂, chain_one, add_zero, cross, Complex.sub_re, Complex.sub_im]
  ring

theorem cross_combo (w u : ℂ) (a b : ℝ) :
    cross (w + a • u) (w + b • u) = (b - a) * cross w u := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cross_combo' (w u : ℂ) (b : ℝ) : cross w (w + b • u) = b * cross w u := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cross_eq_zero_of_parallel {g m : Elements.Line ℂ} (hpar : Elements.Parallel g m)
    {B C X Y : ℂ} (hB : Elements.On B m) (hC : Elements.On C m) (hBC : B ≠ C)
    (hX : Elements.On X g) (hY : Elements.On Y g) :
    cross (C - B) (Y - X) = 0 := by
  by_cases hXY : X = Y
  · subst hXY; simp
  by_contra hne
  obtain ⟨sg, pg, qg, hpqg, rfl⟩ := g
  obtain ⟨sm, pm, qm, hpqm, rfl⟩ := m
  have hgm : line[ℝ, pg, qg] = line[ℝ, X, Y] :=
    line_eq_of_mem hpqg hXY hX hY
  have hmm : line[ℝ, pm, qm] = line[ℝ, B, C] :=
    line_eq_of_mem hpqm hBC hB hC
  set u : ℂ := C - B with hu
  set v : ℂ := Y - X with hv
  have hcuv : cross u v ≠ 0 := hne
  set s : ℝ := cross (X - B) v / cross u v with hs
  refine hpar.2 ⟨B + s • u, ?_, ?_⟩
  · show B + s • u ∈ line[ℝ, pg, qg]
    rw [hgm, mem_line_iff hXY]
    have hrw : B + s • u - X = s • u - (X - B) := by abel
    rw [hrw, cross_sub_right, cross_smul_right, hs, cross_swap v u, cross_swap v (X - B)]
    field_simp
    ring
  · show B + s • u ∈ line[ℝ, pm, qm]
    rw [hmm, mem_line_iff hBC]
    have hrw : B + s • u - B = s • u := by abel
    rw [hrw, cross_smul_right, ← hu, cross_self, mul_zero]

theorem apexHyp_model : Elements.ApexHyp ℂ := by
  intro g m X Y B C E F hpar hX hY hB hC hE hF hBC hEF hcong
  show |shoe [X, B, C]| = |shoe [Y, E, F]|
  obtain ⟨sm, pm, qm, hpqm, rfl⟩ := m
  have hmm : line[ℝ, pm, qm] = line[ℝ, B, C] := line_eq_of_mem hpqm hBC hB hC
  set u : ℂ := C - B with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hBC)
  have hE0 : E ∈ line[ℝ, pm, qm] := hE
  have hF0 : F ∈ line[ℝ, pm, qm] := hF
  have hE' : cross u (E - B) = 0 := (mem_line_iff hBC).mp (hmm ▸ hE0)
  have hF' : cross u (F - B) = 0 := (mem_line_iff hBC).mp (hmm ▸ hF0)
  obtain ⟨a, ha⟩ := exists_smul_of_cross_eq_zero hu0 hE'
  obtain ⟨b, hb⟩ := exists_smul_of_cross_eq_zero hu0 hF'
  obtain ⟨lam, hlam⟩ := exists_smul_of_cross_eq_zero hu0
    (cross_eq_zero_of_parallel hpar hB hC hBC hX hY)
  -- the two shoelace sums
  have e1 : shoe [X, B, C] = cross (B - X) u := by
    rw [shoe_triangle]
    have h2 : C - X = (B - X) + (1 : ℝ) • u := by rw [hu, one_smul]; abel
    rw [h2, cross_combo', one_mul]
  have e2 : shoe [Y, E, F] = (b - a) * cross (B - X) u := by
    rw [shoe_triangle]
    have h1 : E - Y = (B - X) + (a - lam) • u := by rw [sub_smul, ← ha, ← hlam]; abel
    have h2 : F - Y = (B - X) + (b - lam) • u := by rw [sub_smul, ← hb, ← hlam]; abel
    rw [h1, h2, cross_combo]
    ring
  -- the base lengths
  have hFE : F - E = (b - a) • u := by rw [sub_smul, ← ha, ← hb]; abel
  have hnorm : ‖u‖ = |b - a| * ‖u‖ := by
    have hd : dist B C = dist E F := hcong
    rw [dist_eq_norm, dist_eq_norm] at hd
    have h1 : ‖B - C‖ = ‖u‖ := by rw [hu]; exact norm_sub_rev B C
    have h2 : ‖E - F‖ = |b - a| * ‖u‖ := by
      rw [norm_sub_rev, hFE, norm_smul, Real.norm_eq_abs]
    rw [h1, h2] at hd
    exact hd
  have hup : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
  have hba : |b - a| = 1 := by
    have hcancel : ‖u‖ * 1 = ‖u‖ * |b - a| := by rw [mul_one, mul_comm]; exact hnorm
    exact (mul_left_cancel₀ (ne_of_gt hup) hcancel).symm
  rw [e1, e2, abs_mul, hba, one_mul]

/-! ## §4  What a `Square` is over ℂ

`Elements.Square E F G H` (Def. 1.22) is stated with no coordinates and no measure: four
`SegCong` links and four `IsRight` corners.  `square_param` reads that back as a
parametrisation — `F = E + w`, `G = F + c·w`, `H = E + c·w` with `c = ±i` — which is what
both §5 and the area computations need.  The two facts doing the work are:

* `isRight_value` (`ElementsModel/Angles.lean`): Euclid's Def. 1.10 right angle has measure
  `π/2` in this model, hence zero inner product;
* `perp_param`: a vector perpendicular to `w` and of the same length is `±i·w`.  Proved by
  hand from Lagrange's identity rather than pulled from `Mathlib`, because the statement is
  two-dimensional and the library form is not.

The **orientation** of the two right angles at `E` and at `F` must be shown to agree; that
is the last third of `square_param`, and it is forced by the *fourth* side: with opposite
orientations `‖G - H‖` would be `√5 ‖w‖`, not `‖w‖`.
-/

theorem ne_of_not_collinear {A B C : ℂ} (h : ¬ Elements.Collinear A B C) : B ≠ C := by
  rintro rfl
  by_cases hAB : A = B
  · subst hAB
    exact h ⟨mkLine A (A + 1) (by simp), left_mem_affineSpan_pair ℝ _ _,
      left_mem_affineSpan_pair ℝ _ _, left_mem_affineSpan_pair ℝ _ _⟩
  · exact h ⟨mkLine A B hAB, left_mem_affineSpan_pair ℝ A B,
      right_mem_affineSpan_pair ℝ A B, right_mem_affineSpan_pair ℝ A B⟩

theorem perp_param {w z : ℂ} (hw : w ≠ 0) (hperp : w.re * z.re + w.im * z.im = 0)
    (hnorm : Complex.normSq z = Complex.normSq w) :
    z = Complex.I * w ∨ z = -(Complex.I * w) := by
  have hnw : (0 : ℝ) < w.re ^ 2 + w.im ^ 2 := by
    have := Complex.normSq_pos.mpr hw
    rw [Complex.normSq_apply] at this; nlinarith
  have hn : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply] at hnorm; nlinarith
  set d : ℝ := z.re * w.im - z.im * w.re with hd
  have key : d ^ 2 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
    have hid : d ^ 2 + (w.re * z.re + w.im * z.im) ^ 2
        = (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by rw [hd]; ring
    rw [hperp, hn] at hid; nlinarith
  have hfac : (d - (w.re ^ 2 + w.im ^ 2)) * (d + (w.re ^ 2 + w.im ^ 2)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with hc | hc
  · right
    have hsum : (z.re - w.im) ^ 2 + (z.im + w.re) ^ 2 = 0 := by rw [hd] at hc; nlinarith
    have h1 : z.re - w.im = 0 := by nlinarith [sq_nonneg (z.re - w.im), sq_nonneg (z.im + w.re)]
    have h2 : z.im + w.re = 0 := by nlinarith [sq_nonneg (z.re - w.im), sq_nonneg (z.im + w.re)]
    apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im] <;> linarith
  · left
    have hsum : (z.re + w.im) ^ 2 + (z.im - w.re) ^ 2 = 0 := by rw [hd] at hc; nlinarith
    have h1 : z.re + w.im = 0 := by nlinarith [sq_nonneg (z.re + w.im), sq_nonneg (z.im - w.re)]
    have h2 : z.im - w.re = 0 := by nlinarith [sq_nonneg (z.re + w.im), sq_nonneg (z.im - w.re)]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> linarith

theorem normSq_eq_of_norm_eq {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    Complex.normSq a = Complex.normSq b := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

theorem square_param {E F G H : ℂ} (h : Elements.Square E F G H) :
    E ≠ F ∧ ∃ c : ℂ, (c = Complex.I ∨ c = -Complex.I) ∧
      G = F + c * (F - E) ∧ H = E + c * (F - E) := by
  obtain ⟨d1, d2, d3, r0, r1, r2, r3⟩ := h
  have hEF : E ≠ F := ne_of_not_collinear r0.1
  refine ⟨hEF, ?_⟩
  set w : ℂ := F - E with hwdef
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hEF)
  -- the three side lengths, as norms
  have e1 : dist E F = dist F G := d1
  have e2 : dist F G = dist G H := d2
  have e3 : dist G H = dist H E := d3
  have hnw : ‖w‖ = dist E F := by rw [hwdef, dist_eq_norm]; exact norm_sub_rev F E
  -- perpendicularity at `E`
  have hp0 : ⟪H - E, F - E⟫_ℝ = 0 :=
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mpr (isRight_value r0)
  have hp1 : ⟪E - F, G - F⟫_ℝ = 0 :=
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mpr (isRight_value r1)
  have hz0 : H - E = Complex.I * w ∨ H - E = -(Complex.I * w) := by
    refine perp_param hw ?_ ?_
    · rw [real_inner_eq] at hp0; rw [hwdef]; linarith [hp0]
    · exact normSq_eq_of_norm_eq (by rw [hnw, ← dist_eq_norm, e1, e2, e3])
  have hz1 : G - F = Complex.I * w ∨ G - F = -(Complex.I * w) := by
    refine perp_param hw ?_ ?_
    · rw [real_inner_eq] at hp1
      have : (E - F).re * (G - F).re + (E - F).im * (G - F).im = 0 := hp1
      simp only [Complex.sub_re, Complex.sub_im] at this ⊢
      rw [hwdef]; simp only [Complex.sub_re, Complex.sub_im]; linarith
    · refine normSq_eq_of_norm_eq ?_
      rw [hnw, ← dist_eq_norm, e1]
      exact dist_comm G F
  -- the two signs agree
  have hGH : ∀ c₀ c₁ : ℂ, H = E + c₀ * w → G = F + c₁ * w →
      Complex.normSq ((1 : ℂ) + c₁ - c₀) = 1 := by
    intro c₀ c₁ hH hG
    have hne : ‖G - H‖ = ‖w‖ := by rw [hnw, ← dist_eq_norm, e1, e2]
    have hrw : G - H = ((1 : ℂ) + c₁ - c₀) * w := by rw [hH, hG, hwdef]; ring
    have h2 : Complex.normSq (G - H) = Complex.normSq w := normSq_eq_of_norm_eq hne
    rw [hrw, Complex.normSq_mul] at h2
    have hwn : (0 : ℝ) < Complex.normSq w := Complex.normSq_pos.mpr hw
    have h3 : Complex.normSq ((1 : ℂ) + c₁ - c₀) * Complex.normSq w = 1 * Complex.normSq w := by
      rw [one_mul]; exact h2
    exact mul_right_cancel₀ (ne_of_gt hwn) h3
  have hHc : ∀ c₀ : ℂ, H - E = c₀ * w → H = E + c₀ * w := by
    intro c₀ hc; rw [← hc]; ring
  have hGc : ∀ c₁ : ℂ, G - F = c₁ * w → G = F + c₁ * w := by
    intro c₁ hc; rw [← hc]; ring
  rcases hz0 with h0 | h0 <;> rcases hz1 with h1 | h1
  · exact ⟨Complex.I, Or.inl rfl, hGc _ h1, hHc _ h0⟩
  · exfalso
    have hH := hHc Complex.I h0
    have hG := hGc (-Complex.I) (by rw [h1]; ring)
    have := hGH _ _ hH hG
    rw [show (1 : ℂ) + -Complex.I - Complex.I = 1 - 2 * Complex.I by ring] at this
    norm_num [Complex.normSq_apply] at this
  · exfalso
    have hH := hHc (-Complex.I) (by rw [h0]; ring)
    have hG := hGc Complex.I h1
    have := hGH _ _ hH hG
    rw [show (1 : ℂ) + Complex.I - -Complex.I = 1 + 2 * Complex.I by ring] at this
    norm_num [Complex.normSq_apply] at this
  · refine ⟨-Complex.I, Or.inr rfl, hGc _ (by rw [h1]; ring), hHc _ (by rw [h0]; ring)⟩

/-! ### Parallelograms in the model

`convexFig_parallelogram` is the generic counterpart of `ElementsModel/Area.lean`'s
`convexFig_square` / `convexFig_tri1` / `convexFig_tri2`, which are stated at *concrete*
coordinates.  The whole convexity obligation of a parallelogram collapses to a single
positive quantity, `(cross a b)²`: every one of the sixteen same-side products is that
number, which is why the proof below can dispatch them all with one `convert`.
-/

theorem cross_neg_right (u v : ℂ) : cross u (-v) = -cross u v := by simp [cross]; ring

theorem cross_ofReal_mul (k : ℝ) (z y : ℂ) : cross ((k : ℂ) * z) y = k * cross z y := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cross_I_mul (w : ℂ) : cross w (Complex.I * w) = ‖w‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem cross_negI_mul (w : ℂ) : cross w (-Complex.I * w) = -‖w‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im]
  ring

theorem abs_cross_square {c w : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    |cross w (c * w)| = ‖w‖ ^ 2 := by
  rcases hc with rfl | rfl
  · rw [cross_I_mul]; exact abs_of_nonneg (sq_nonneg _)
  · rw [cross_negI_mul, abs_neg]; exact abs_of_nonneg (sq_nonneg _)

theorem shoe_parallelogram (p a b : ℂ) : shoe [p, p + a, p + a + b, p + b] = 2 * cross a b := by
  show chain [p, p + a, p + a + b, p + b, p] = _
  simp only [chain_cons₂, chain_one, add_zero, cross, Complex.add_re, Complex.add_im]
  ring

theorem convexFig_parallelogram {p a b : ℂ} (h : cross a b ≠ 0) :
    Elements.ConvexFig [p, p + a, p + a + b, p + b] := by
  have ha : a ≠ 0 := by rintro rfl; exact h (by simp [cross])
  have hb : b ≠ 0 := by rintro rfl; exact h (by simp [cross])
  have hab : a - b ≠ 0 := by
    intro hc
    exact h (by rw [show b = a from (sub_eq_zero.mp hc).symm]; exact cross_self a)
  have hab' : a + b ≠ 0 := by
    intro hc
    have : b = -a := by linear_combination hc
    rw [this] at h
    exact h (by rw [cross_neg_right]; simp)
  have hk : (0 : ℝ) < cross a b * cross a b := mul_self_pos.mpr h
  have hne : ∀ x y : ℂ, x - y ≠ 0 → x ≠ y := fun _ _ hxy => sub_ne_zero.mp hxy
  have n1 : p ≠ p + a := hne _ _ (by rw [show p - (p + a) = -a by ring]; exact neg_ne_zero.mpr ha)
  have n2 : p ≠ p + a + b :=
    hne _ _ (by rw [show p - (p + a + b) = -(a + b) by ring]; exact neg_ne_zero.mpr hab')
  have n3 : p ≠ p + b := hne _ _ (by rw [show p - (p + b) = -b by ring]; exact neg_ne_zero.mpr hb)
  have n4 : p + a ≠ p + a + b :=
    hne _ _ (by rw [show p + a - (p + a + b) = -b by ring]; exact neg_ne_zero.mpr hb)
  have n5 : p + a ≠ p + b := hne _ _ (by rw [show p + a - (p + b) = a - b by ring]; exact hab)
  have n6 : p + a + b ≠ p + b :=
    hne _ _ (by rw [show p + a + b - (p + b) = a by ring]; exact ha)
  refine convexFig_of_cross (by simp) (by simp [n1, n2, n3, n4, n5, n6]) ?_
  have hE : Elements.figEdges [p, p + a, p + a + b, p + b]
      = [(p, p + a), (p + a, p + a + b), (p + a + b, p + b), (p + b, p)] := rfl
  intro e he
  rw [hE] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨by simp only []; first | exact n1 | exact n4 | exact n6 | exact (Ne.symm n3), ?_⟩ <;>
    · intro X hX Y hY h1 h2 h3 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | exact absurd rfl h4
          | · convert hk using 1
              simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
              ring

theorem convexFig_para {p a b q1 q2 q3 : ℂ} (h : cross a b ≠ 0)
    (h1 : q1 = p + a) (h2 : q2 = p + a + b) (h3 : q3 = p + b) :
    Elements.ConvexFig [p, q1, q2, q3] := by
  subst h1; subst h2; subst h3; exact convexFig_parallelogram h

theorem shoe_para {p a b q1 q2 q3 : ℂ}
    (h1 : q1 = p + a) (h2 : q2 = p + a + b) (h3 : q3 = p + b) :
    shoe [p, q1, q2, q3] = 2 * cross a b := by
  subst h1; subst h2; subst h3; exact shoe_parallelogram p a b

/-! ## §5  `SquareLtHyp` — proved analytically

> The square on the lesser straight-line is less than the square on the greater.

This is the only one of the thirteen whose statement needs a **`Dissect` witness** rather
than an area computation: `FigLt F G` unfolds (`Elements/Axioms.lean`) to "`G` is divided
into at least two parts, one of which is `FigEq` to `F`", and `Dissect` is a definition, so
the division has to be produced, with its betweenness and convexity obligations discharged.

The construction, and why one chord is enough.  Write the greater square as
`E`, `E+w`, `E+w+c·w`, `E+c·w` (§4), of side `s = ‖w‖`, and the lesser as
`A`, `A+a`, …, of side `t = ‖a‖ < s`.  Put `r = t²/s² ∈ (0,1)` and cut the greater square by
the chord from `P = (E+w) + r·c·w` on the side `FG` to `Q = E + r·c·w` on the side `HE`.  The
piece `[Q, E, E+w, P]` is a **rectangle** of area `r·s² = t²`.  It is not a square, and it
does not have to be: `FigEq` in this model is equality of absolute shoelace area, so a
rectangle of the right area is `FigEq` to the lesser square.  A single chord therefore
suffices where Euclid's own construction (cut off a part equal to the lesser, draw the two
parallels, obtain corner square plus gnomon) draws two.

The obligations, and where each is met:

| obligation | discharged by |
|---|---|
| the greater square is convex | `convexFig_para`, `cross w (c·w) = ±s² ≠ 0` |
| both pieces are convex | `convexFig_para` at `(1-r)·c·w, -w` and at `-r·c·w, w` |
| `P` strictly inside the side `FG`, `Q` inside `HE` | `sbtw_iff_param` at the parameter `r` |
| the boundary really splits as the two arcs | `CutChain`, fourth clause (edge point to edge point) |
| the rectangle has the area of the lesser square | `shoe_para`: `2·r·s² = 2·t²` |

`SquareLtHyp` was, when this section was written, the second of the two hypotheses still
burdening a numbered proposition (I.48), and the more expensive of the two — which is why §5
is the longest section of this file.  Stage V6's WS-A6 has since discharged it generically
(`Elements.squareLtHyp_neutral`, `Elements/BookI_SquareLt.lean`), so `prop_I_48` no longer
carries it; `squareLtHyp_model` below is unchanged and remains as independent evidence at ℂ.
-/

theorem squareLtHyp_model : Elements.SquareLtHyp ℂ := by
  intro A B C D E F G H hsq1 hsq2 hlt
  obtain ⟨hAB, ca, hca, hC, hD⟩ := square_param hsq1
  obtain ⟨hEF, c, hc, hG, hH⟩ := square_param hsq2
  have hdlt : dist A B < dist E F := segLt_dist hlt
  obtain ⟨a, hane, rfl⟩ : ∃ a : ℂ, a ≠ 0 ∧ B = A + a :=
    ⟨B - A, sub_ne_zero.mpr (Ne.symm hAB), by ring⟩
  obtain ⟨w, hwne, rfl⟩ : ∃ w : ℂ, w ≠ 0 ∧ F = E + w :=
    ⟨F - E, sub_ne_zero.mpr (Ne.symm hEF), by ring⟩
  have hC' : C = A + a + ca * a := by rw [hC]; ring
  have hD' : D = A + ca * a := by rw [hD]; ring
  have hG' : G = E + w + c * w := by rw [hG]; ring
  have hH' : H = E + c * w := by rw [hH]; ring
  subst hC'; subst hD'; subst hG'; subst hH'
  -- the two side lengths
  have hta : dist A (A + a) = ‖a‖ := by
    rw [dist_eq_norm, show A - (A + a) = -a by ring, norm_neg]
  have hts : dist E (E + w) = ‖w‖ := by
    rw [dist_eq_norm, show E - (E + w) = -w by ring, norm_neg]
  rw [hta, hts] at hdlt
  have hna : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr hane
  have hnw : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hwne
  set r : ℝ := ‖a‖ ^ 2 / ‖w‖ ^ 2 with hrdef
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (by positivity)]
    nlinarith
  -- the two cut points
  set P : ℂ := (E + w) + (r : ℂ) * (c * w) with hPdef
  set Q : ℂ := E + (r : ℂ) * (c * w) with hQdef
  -- the cross products
  have hcw : c * w ≠ 0 := by
    rcases hc with rfl | rfl <;>
      exact mul_ne_zero (by simp [Complex.ext_iff]) hwne
  have hkabs : |cross w (c * w)| = ‖w‖ ^ 2 := abs_cross_square hc
  have hkne : cross w (c * w) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hkabs
    exact absurd hkabs.symm (by positivity)
  -- the three convex figures
  have hconv : Elements.ConvexFig [E, E + w, E + w + c * w, E + c * w] :=
    convexFig_para (a := w) (b := c * w) hkne rfl rfl rfl
  have hconv1 : Elements.ConvexFig [P, E + w + c * w, E + c * w, Q] := by
    refine convexFig_para (a := ((1 - r : ℝ) : ℂ) * (c * w)) (b := -w) ?_ ?_ ?_ ?_
    · rw [cross_ofReal_mul, cross_neg_right, cross_swap (c * w) w]
      simp only [neg_neg]
      exact mul_ne_zero (by linarith) hkne
    · rw [hPdef]; push_cast; ring
    · rw [hPdef]; push_cast; ring
    · rw [hPdef, hQdef]; ring
  have hconv2 : Elements.ConvexFig [Q, E, E + w, P] := by
    refine convexFig_para (a := ((-r : ℝ) : ℂ) * (c * w)) (b := w) ?_ ?_ ?_ ?_
    · rw [cross_ofReal_mul, cross_swap (c * w) w]
      exact mul_ne_zero (by simpa using (ne_of_gt hr0)) (neg_ne_zero.mpr hkne)
    · rw [hQdef]; push_cast; ring
    · rw [hQdef]; push_cast; ring
    · rw [hQdef, hPdef]; ring
  -- the chord
  have hPQ : P ≠ Q := by
    refine sub_ne_zero.mp ?_
    rw [hPdef, hQdef, show E + w + (r : ℂ) * (c * w) - (E + (r : ℂ) * (c * w)) = w by ring]
    exact hwne
  have hbtw1 : Elements.Btw (E + w) P (E + w + c * w) := by
    show Sbtw ℝ (E + w) P (E + w + c * w)
    rw [sbtw_iff_param]
    refine ⟨?_, r, hr0, hr1, ?_⟩
    · intro hcon
      exact hcw (by linear_combination -hcon)
    · rw [hPdef, Complex.real_smul]; ring
  have hbtw2 : Elements.Btw (E + c * w) Q E := by
    have hs : Sbtw ℝ E Q (E + c * w) := by
      rw [sbtw_iff_param]
      refine ⟨?_, r, hr0, hr1, ?_⟩
      · intro hcon
        exact hcw (by linear_combination -hcon)
      · rw [hQdef, Complex.real_smul]; ring
    exact hs.symm
  have hcut : Elements.Cut [E, E + w, E + w + c * w, E + c * w] P Q
      [P, E + w + c * w, E + c * w, Q] [Q, E, E + w, P] := by
    refine ⟨Or.inl hconv, hconv1, hconv2, hPQ, [E + w + c * w, E + c * w], [E, E + w],
      rfl, rfl, ?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨E + w, E + w + c * w, [], E + c * w, E, [],
      ⟨[E], [E + w, E + w + c * w, E + c * w], rfl, rfl⟩, rfl, rfl, hbtw1, hbtw2⟩))
  have hdis : Elements.Dissect [E, E + w, E + w + c * w, E + c * w]
      [[P, E + w + c * w, E + c * w, Q], [Q, E, E + w, P]] := by
    have h := Elements.Dissect.cut (pre := []) (post := [])
      (Elements.Dissect.refl hconv) hcut
    simpa using h
  -- the areas
  have hshoe1 : shoe [A, A + a, A + a + ca * a, A + ca * a] = 2 * cross a (ca * a) :=
    shoe_para rfl rfl rfl
  have hshoe2 : shoe [Q, E, E + w, P] = 2 * cross (((-r : ℝ) : ℂ) * (c * w)) w := by
    refine shoe_para (a := ((-r : ℝ) : ℂ) * (c * w)) (b := w) ?_ ?_ ?_
    · rw [hQdef]; push_cast; ring
    · rw [hQdef]; push_cast; ring
    · rw [hQdef, hPdef]; ring
  have hfigEq : Elements.FigEq ([A, A + a, A + a + ca * a, A + ca * a] : Elements.Fig ℂ)
      [Q, E, E + w, P] := by
    show |shoe [A, A + a, A + a + ca * a, A + ca * a]| = |shoe [Q, E, E + w, P]|
    rw [hshoe1, hshoe2, cross_ofReal_mul, cross_swap (c * w) w]
    rw [abs_mul, abs_mul, abs_cross_square hca]
    rw [show -r * -cross w (c * w) = r * cross w (c * w) by ring, abs_mul, hkabs,
      abs_of_pos hr0, hrdef]
    field_simp
  exact ⟨[[P, E + w + c * w, E + c * w, Q], [Q, E, E + w, P]], hdis, by simp,
    [Q, E, E + w, P], by simp, hfigEq⟩

/-! ## §6  Audit

Two guards, and they check different things.

**`#print axioms`, for every declaration of this file.**  It detects an `axiom` or a `sorry`
reaching a theorem, and nothing else.  All thirty print Lean's own three and no more.

**`#check`, for the thirteen.**  Lesson L4 of this repository (`Elements/BookI_08_neutral.lean`
§Audit): `#print axioms` cannot see a surviving named hypothesis, because a hypothesis is an
ordinary function parameter, not an axiom.  The `#check`s below print the *fully elaborated*
type of each of the thirteen.  Read them: each is the bare named `abbrev` applied to `ℂ`,
with **no** premise, **no** instance binder, and **no** second named hypothesis in front of
it.  That is what makes "thirteen of thirteen, unconditionally at ℂ" a checked claim rather
than a described one.
-/

/--
info: 'ElementsModel.segNondegHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms segNondegHyp_model

/--
info: 'ElementsModel.equidistOffLineHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equidistOffLineHyp_model

/--
info: 'ElementsModel.sssHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sssHyp_model

/--
info: 'ElementsModel.angleTransferHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angleTransferHyp_model

/--
info: 'ElementsModel.triIneqHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms triIneqHyp_model

/--
info: 'ElementsModel.i18Hyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms i18Hyp_model

/--
info: 'ElementsModel.angSumCongrHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angSumCongrHyp_model

/--
info: 'ElementsModel.angDiffCongrHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angDiffCongrHyp_model

/--
info: 'ElementsModel.angRayUniqueHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angRayUniqueHyp_model

/--
info: 'ElementsModel.angTrichotomyHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angTrichotomyHyp_model

/--
info: 'ElementsModel.angTotalityHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms angTotalityHyp_model

/--
info: 'ElementsModel.shoe_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shoe_triangle

/--
info: 'ElementsModel.cross_combo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_combo

/--
info: 'ElementsModel.cross_combo'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_combo'

/--
info: 'ElementsModel.cross_eq_zero_of_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_eq_zero_of_parallel

/--
info: 'ElementsModel.apexHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms apexHyp_model

/--
info: 'ElementsModel.ne_of_not_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ne_of_not_collinear

/--
info: 'ElementsModel.perp_param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms perp_param

/--
info: 'ElementsModel.normSq_eq_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms normSq_eq_of_norm_eq

/--
info: 'ElementsModel.square_param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms square_param

/--
info: 'ElementsModel.cross_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_neg_right

/--
info: 'ElementsModel.cross_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_ofReal_mul

/--
info: 'ElementsModel.cross_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_I_mul

/--
info: 'ElementsModel.cross_negI_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cross_negI_mul

/--
info: 'ElementsModel.abs_cross_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_cross_square

/--
info: 'ElementsModel.shoe_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shoe_parallelogram

/--
info: 'ElementsModel.convexFig_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms convexFig_parallelogram

/--
info: 'ElementsModel.convexFig_para' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms convexFig_para

/--
info: 'ElementsModel.shoe_para' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms shoe_para

/--
info: 'ElementsModel.squareLtHyp_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms squareLtHyp_model

/-! ### The thirteen, with their elaborated types -/

/-- info: @segNondegHyp_model : Elements.SegNondegHyp ℂ -/
#guard_msgs in
#check @segNondegHyp_model

/-- info: @equidistOffLineHyp_model : Elements.EquidistOffLineHyp ℂ -/
#guard_msgs in
#check @equidistOffLineHyp_model

/-- info: @sssHyp_model : Elements.SSSHyp ℂ -/
#guard_msgs in
#check @sssHyp_model

/-- info: @angleTransferHyp_model : Elements.AngleTransferHyp ℂ -/
#guard_msgs in
#check @angleTransferHyp_model

/-- info: @triIneqHyp_model : Elements.TriIneqHyp ℂ -/
#guard_msgs in
#check @triIneqHyp_model

/-- info: @i18Hyp_model : Elements.I18Hyp ℂ -/
#guard_msgs in
#check @i18Hyp_model

/-- info: @angSumCongrHyp_model : Elements.AngSumCongrHyp ℂ -/
#guard_msgs in
#check @angSumCongrHyp_model

/-- info: @angDiffCongrHyp_model : CopiedCrossbar.AngDiffCongrHyp ℂ -/
#guard_msgs in
#check @angDiffCongrHyp_model

/-- info: @angRayUniqueHyp_model : Elements.AngRayUniqueHyp ℂ -/
#guard_msgs in
#check @angRayUniqueHyp_model

/-- info: @angTrichotomyHyp_model : Elements.AngTrichotomyHyp ℂ -/
#guard_msgs in
#check @angTrichotomyHyp_model

/-- info: @angTotalityHyp_model : Elements.AngTotalityHyp ℂ -/
#guard_msgs in
#check @angTotalityHyp_model

/-- info: @apexHyp_model : Elements.ApexHyp ℂ -/
#guard_msgs in
#check @apexHyp_model

/-- info: @squareLtHyp_model : Elements.SquareLtHyp ℂ -/
#guard_msgs in
#check @squareLtHyp_model

end

end ElementsModel
