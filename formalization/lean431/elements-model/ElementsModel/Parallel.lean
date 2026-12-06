import ElementsModel.Continuity

/-!
# Postulate 5 over ℂ

`ElemParallel`.  The `elements/` rendering of Post. 5 keeps Euclid's **"they meet on that
side"** clause, which the other track deliberately drops; so this instance cannot be
imported from `model/` and is proved here from scratch.

The computation.  Put `u = Q - Pp`, `a = A - Pp`, `b = B - Q`, and write `p = u × a`,
`r = u × b`, `A₁ = ⟪u,a⟫`, `B₁ = ⟪u,b⟫`.  Then

* `A` and `B` on the same side of `i` says `p * r > 0`;
* the angle hypothesis says `cos ∠A Pp Q + cos ∠B Q Pp > 0`, i.e. `A₁‖b‖ - B₁‖a‖ > 0`;
* the identity `‖u‖² (a × b) = r A₁ - p B₁` together with Lagrange's identity
  `A₁² + p² = ‖u‖²‖a‖²` forces `a × b` to have the **same sign as** `r`;
* hence the meet parameter `t = r / (a × b)` is **positive**, which is exactly the
  "on that side" clause.

Geometrically `a × b = ‖a‖‖b‖ sin(α+β)`; the algebraic lemma `sign_key` is that statement
with the trigonometry eliminated.
-/

namespace ElementsModel

noncomputable section

open Complex EuclidModel
open scoped NNReal InnerProductSpace Real

/-! ## The algebraic core -/

/-- With `A₁² + p² = ν²α²` and `B₁² + r² = ν²β²` (Lagrange) and `p, r > 0`, the inequality
`A₁β - B₁α > 0` forces `r A₁ - p B₁ > 0`.  This is `sin (α + β) > 0` with the trigonometry
eliminated. -/
theorem sign_key {A1 B1 p r na nb nu : ℝ} (hna : 0 < na) (hnb : 0 < nb) (hnu : 0 < nu)
    (h1 : A1 ^ 2 + p ^ 2 = nu ^ 2 * na ^ 2) (h2 : B1 ^ 2 + r ^ 2 = nu ^ 2 * nb ^ 2)
    (hp : 0 < p) (hr : 0 < r) (hgt : 0 < A1 * nb - B1 * na) :
    0 < r * A1 - p * B1 := by
  have er : r ^ 2 = nu ^ 2 * nb ^ 2 - B1 ^ 2 := by linarith
  have ep : p ^ 2 = nu ^ 2 * na ^ 2 - A1 ^ 2 := by linarith
  rcases lt_trichotomy A1 0 with hA | hA | hA
  · have hB : B1 < 0 := by nlinarith
    have hf1 : na * B1 - nb * A1 < 0 := by nlinarith
    have hf2 : na * B1 + nb * A1 < 0 := by
      nlinarith [mul_neg_of_pos_of_neg hna hB, mul_neg_of_pos_of_neg hnb hA]
    have hprod : 0 < (na * B1 - nb * A1) * (na * B1 + nb * A1) :=
      mul_pos_of_neg_of_neg hf1 hf2
    have hid : (p * (-B1)) ^ 2 - (r * (-A1)) ^ 2
        = nu ^ 2 * ((na * B1 - nb * A1) * (na * B1 + nb * A1)) := by
      rw [mul_pow, mul_pow, er, ep]; ring
    have hpos : 0 < nu ^ 2 * ((na * B1 - nb * A1) * (na * B1 + nb * A1)) :=
      mul_pos (pow_pos hnu 2) hprod
    have h3 : 0 < p * (-B1) := mul_pos hp (by linarith)
    have h4 : 0 < r * (-A1) := mul_pos hr (by linarith)
    nlinarith [hid, hpos, h3, h4]
  · subst hA
    have hB : B1 < 0 := by nlinarith
    nlinarith
  · rcases le_or_gt B1 0 with hB | hB
    · nlinarith
    · have hsum : 0 < A1 * nb + B1 * na := by positivity
      have hprod : 0 < (A1 * nb - B1 * na) * (A1 * nb + B1 * na) := mul_pos hgt hsum
      have hid : (r * A1) ^ 2 - (p * B1) ^ 2
          = nu ^ 2 * ((A1 * nb - B1 * na) * (A1 * nb + B1 * na)) := by
        rw [mul_pow, mul_pow, er, ep]; ring
      have hpos : 0 < nu ^ 2 * ((A1 * nb - B1 * na) * (A1 * nb + B1 * na)) :=
        mul_pos (pow_pos hnu 2) hprod
      have h3 : 0 < r * A1 := mul_pos hr hA
      have h4 : 0 < p * B1 := mul_pos hp hB
      nlinarith [hid, hpos, h3, h4]

/-- A 2-D Cramer identity: the cross product of two vectors, resolved against a third. -/
theorem cross_resolve (u a b : ℂ) :
    ‖u‖ ^ 2 * cross a b = cross u b * ⟪u, a⟫_ℝ - cross u a * ⟪u, b⟫_ℝ := by
  rw [norm_sq_eq, real_inner_eq, real_inner_eq]
  simp only [cross]
  ring

/-! ## Postulate 5 -/

set_option maxHeartbeats 1000000 in
/-- **The `ElemParallel` instance over ℂ** — Euclid's Post. 5, *including* the "they meet on
that side" clause that the `elements/` rendering keeps. -/
instance instElemParallel : Elements.ElemParallel ℂ where
  post_5 {g h i Pp Q A B D} _hgh hPpg hPpi hQh hQi hPpQ _hQg _hPph hAg hBh hside _hDg
      hbtw hlt := by
    -- ## the transversal, as a span
    have hi1 : i.1 = line[ℝ, Pp, Q] := by
      obtain ⟨s, p, q, hpq, rfl⟩ := i
      exact line_eq_of_mem hpq hPpQ hPpi hQi
    -- ## the same-side hypothesis, in signs
    have hside2 : Euclid.SameSide (P := ℂ) i A B := hside
    have hsign : 0 < cross (Q - Pp) (A - Pp) * cross (Q - Pp) (B - Pp) :=
      (sameSide_iff' hPpQ hi1).mp hside2
    have hp0ne : cross (Q - Pp) (A - Pp) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign
    have hq0ne : cross (Q - Pp) (B - Pp) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
    -- `B - Q` and `B - Pp` have the same cross product against `Q - Pp`
    have hbB : cross (Q - Pp) (B - Q) = cross (Q - Pp) (B - Pp) := by
      have he : B - Pp = (B - Q) + (Q - Pp) := by ring
      rw [he, cross_add_right, cross_self, add_zero]
    -- ## non-degeneracy
    have hAPp : A ≠ Pp := fun he => hp0ne (by rw [he, sub_self]; simp [cross])
    have hBQ : B ≠ Q := fun he => hq0ne (by rw [he, cross_self])
    have hu0 : Q - Pp ≠ 0 := sub_ne_zero.mpr (Ne.symm hPpQ)
    have ha0 : A - Pp ≠ 0 := sub_ne_zero.mpr hAPp
    have hb0 : B - Q ≠ 0 := sub_ne_zero.mpr hBQ
    have hna : 0 < ‖A - Pp‖ := norm_pos_iff.mpr ha0
    have hnb : 0 < ‖B - Q‖ := norm_pos_iff.mpr hb0
    have hnu : 0 < ‖Q - Pp‖ := norm_pos_iff.mpr hu0
    -- ## the two other lines, as spans
    have hg1 : g.1 = line[ℝ, Pp, A] := by
      obtain ⟨s, p, q, hpq, rfl⟩ := g
      exact line_eq_of_mem hpq (Ne.symm hAPp) hPpg hAg
    have hh1 : h.1 = line[ℝ, Q, B] := by
      obtain ⟨s, p, q, hpq, rfl⟩ := h
      exact line_eq_of_mem hpq (Ne.symm hBQ) hQh hBh
    -- ## the angle hypothesis, in cosines
    have hpi : EuclideanGeometry.angle A Pp D = π :=
      (show Sbtw ℝ A Pp D from hbtw).angle₁₂₃_eq_pi
    have hsum : EuclideanGeometry.angle Q Pp A + EuclideanGeometry.angle Q Pp D = π :=
      EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi Q hpi
    have hlt' : EuclideanGeometry.angle B Q Pp < EuclideanGeometry.angle D Pp Q :=
      angLt_measure hlt
    have hβlt : EuclideanGeometry.angle B Q Pp < π - EuclideanGeometry.angle A Pp Q := by
      rw [EuclideanGeometry.angle_comm D Pp Q] at hlt'
      rw [EuclideanGeometry.angle_comm Q Pp A] at hsum
      linarith
    have hcos : -Real.cos (EuclideanGeometry.angle A Pp Q)
        < Real.cos (EuclideanGeometry.angle B Q Pp) := by
      have hx := Real.cos_lt_cos_of_nonneg_of_le_pi
        (EuclideanGeometry.angle_nonneg B Q Pp)
        (by linarith [EuclideanGeometry.angle_nonneg A Pp Q]) hβlt
      rwa [Real.cos_pi_sub] at hx
    -- ## the cosines, in inner products
    have hcosα : Real.cos (EuclideanGeometry.angle A Pp Q)
        = ⟪A - Pp, Q - Pp⟫_ℝ / (‖A - Pp‖ * ‖Q - Pp‖) := InnerProductGeometry.cos_angle _ _
    have hPQ : Pp - Q = -(Q - Pp) := by ring
    have hcosβ : Real.cos (EuclideanGeometry.angle B Q Pp)
        = ⟪B - Q, -(Q - Pp)⟫_ℝ / (‖B - Q‖ * ‖-(Q - Pp)‖) := by
      have e : EuclideanGeometry.angle B Q Pp
          = InnerProductGeometry.angle (B - Q) (Pp - Q) := rfl
      rw [e, hPQ]
      exact InnerProductGeometry.cos_angle _ _
    have hcomm1 : ⟪A - Pp, Q - Pp⟫_ℝ = ⟪Q - Pp, A - Pp⟫_ℝ := by rw [real_inner_comm]
    have hcomm2 : ⟪B - Q, Q - Pp⟫_ℝ = ⟪Q - Pp, B - Q⟫_ℝ := by rw [real_inner_comm]
    have hane : ‖A - Pp‖ ≠ 0 := ne_of_gt hna
    have hbne : ‖B - Q‖ ≠ 0 := ne_of_gt hnb
    have hune : ‖Q - Pp‖ ≠ 0 := ne_of_gt hnu
    have key1 : Real.cos (EuclideanGeometry.angle A Pp Q) * (‖A - Pp‖ * ‖Q - Pp‖)
        = ⟪Q - Pp, A - Pp⟫_ℝ := by
      rw [hcosα, ← hcomm1]; field_simp
    have key2 : -(Real.cos (EuclideanGeometry.angle B Q Pp) * (‖B - Q‖ * ‖Q - Pp‖))
        = ⟪Q - Pp, B - Q⟫_ℝ := by
      rw [hcosβ, inner_neg_right, norm_neg, ← hcomm2]; field_simp
    have hgt : 0 < ⟪Q - Pp, A - Pp⟫_ℝ * ‖B - Q‖ - ⟪Q - Pp, B - Q⟫_ℝ * ‖A - Pp‖ := by
      have expand : ⟪Q - Pp, A - Pp⟫_ℝ * ‖B - Q‖ - ⟪Q - Pp, B - Q⟫_ℝ * ‖A - Pp‖
          = (‖A - Pp‖ * ‖B - Q‖ * ‖Q - Pp‖) *
            (Real.cos (EuclideanGeometry.angle A Pp Q)
              + Real.cos (EuclideanGeometry.angle B Q Pp)) := by
        rw [← key1, ← key2]; ring
      rw [expand]
      exact mul_pos (by positivity) (by linarith)
    -- ## the sign of the cross product of the two directions
    have hlagA : ⟪Q - Pp, A - Pp⟫_ℝ ^ 2 + cross (Q - Pp) (A - Pp) ^ 2
        = ‖Q - Pp‖ ^ 2 * ‖A - Pp‖ ^ 2 := lagrange _ _
    have hlagB : ⟪Q - Pp, B - Q⟫_ℝ ^ 2 + cross (Q - Pp) (B - Q) ^ 2
        = ‖Q - Pp‖ ^ 2 * ‖B - Q‖ ^ 2 := lagrange _ _
    have hres : ‖Q - Pp‖ ^ 2 * cross (A - Pp) (B - Q)
        = cross (Q - Pp) (B - Q) * ⟪Q - Pp, A - Pp⟫_ℝ
          - cross (Q - Pp) (A - Pp) * ⟪Q - Pp, B - Q⟫_ℝ := cross_resolve _ _ _
    have hnu2 : 0 < ‖Q - Pp‖ ^ 2 := pow_pos hnu 2
    have htpos : 0 < cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q) := by
      rcases lt_or_gt_of_ne hp0ne with hneg | hpos
      · have hrneg : cross (Q - Pp) (B - Q) < 0 := by rw [hbB]; nlinarith
        have key : 0 < -cross (Q - Pp) (B - Q) * ⟪Q - Pp, A - Pp⟫_ℝ
            - -cross (Q - Pp) (A - Pp) * ⟪Q - Pp, B - Q⟫_ℝ :=
          sign_key hna hnb hnu (by nlinarith) (by nlinarith) (by linarith) (by linarith)
            (by nlinarith)
        have hcneg : cross (A - Pp) (B - Q) < 0 := by nlinarith
        exact div_pos_of_neg_of_neg hrneg hcneg
      · have hrpos : 0 < cross (Q - Pp) (B - Q) := by rw [hbB]; nlinarith
        have key : 0 < cross (Q - Pp) (B - Q) * ⟪Q - Pp, A - Pp⟫_ℝ
            - cross (Q - Pp) (A - Pp) * ⟪Q - Pp, B - Q⟫_ℝ :=
          sign_key hna hnb hnu hlagA hlagB hpos hrpos hgt
        have hcpos : 0 < cross (A - Pp) (B - Q) := by nlinarith
        exact div_pos hrpos hcpos
    have hcabne : cross (A - Pp) (B - Q) ≠ 0 := by
      intro h0; rw [h0, div_zero] at htpos; exact lt_irrefl 0 htpos
    -- ## the meeting point
    refine ⟨Pp + (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp), ?_, ?_, ?_⟩
    · show _ ∈ g.1
      rw [hg1, mem_line_iff (Ne.symm hAPp)]
      have he : Pp + (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) - Pp
          = (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) := by ring
      rw [he, cross_smul_right, cross_self, mul_zero]
    · show _ ∈ h.1
      rw [hh1, mem_line_iff (Ne.symm hBQ)]
      have he : Pp + (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) - Q
          = (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) - (Q - Pp) := by
        ring
      rw [he, cross_sub_right, cross_smul_right, cross_swap (B - Q) (A - Pp),
        cross_swap (B - Q) (Q - Pp)]
      field_simp
      ring
    · refine (sameSide_iff' hPpQ hi1).mpr ?_
      have he : Pp + (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) - Pp
          = (cross (Q - Pp) (B - Q) / cross (A - Pp) (B - Q)) • (A - Pp) := by ring
      rw [he, cross_smul_right]
      have hsq : 0 < cross (Q - Pp) (A - Pp) * cross (Q - Pp) (A - Pp) :=
        mul_self_pos.mpr hp0ne
      nlinarith [htpos, hsq]

end

end ElementsModel
