import E37P13_Unc_v2

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

lemma smallK_sub_one_nn : 0 ≤ smallK - 1 := by
  unfold smallK
  have : 0 ≤ 4 * π ^ 2 * (3 * K0 2) * (4 / (16 * π ^ 4)) * (2 / (4 * π ^ 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (K0_nn 2))) (by positivity)) (by positivity)
  linarith

lemma amgm_lam {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    a * b ≤ 1 / 2 * (l * a ^ 2 + l⁻¹ * b ^ 2) := by
  have hli : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
  have key : l * a ^ 2 + l⁻¹ * b ^ 2 - 2 * (a * b) = l⁻¹ * (l * a - b) ^ 2 := by
    linear_combination (2 * a * b - l * a ^ 2) * hli
  have h := mul_nonneg (inv_nonneg.2 hl.le) (sq_nonneg (l * a - b))
  linarith

theorem nonlin_sq_le_small {f : Field} (hf3 : InHs 3 f) (h0 : f 0 = 0) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (smallK - 1) * lapSq f * gradSq f := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hf0 : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf1
  obtain ⟨hnS, hnB⟩ := nonlin_l2 hf2
  have hAs := P_bound 2 (by norm_num) f hf2
  have hH2 := hsNormSq2_le hf2 h0
  have h1b := hsNormSq1_le hf1 hf0 h0
  have hGn := gradSq_nn f
  have hHn := lapSq_nn f
  have hK0 : 0 ≤ K0 2 := K0_nn 2
  have hK3 : 0 ≤ 3 * K0 2 := mul_nonneg (by norm_num) (K0_nn 2)
  refine hnB.trans ?_
  have hX2' : (∑' j, Acomp f j) ^ 2 ≤ 3 * K0 2 * (4 / (16 * π ^ 4) * lapSq f) :=
    hAs.2.trans (mul_le_mul_of_nonneg_left hH2 hK3)
  have h4 := mul_le_mul_of_nonneg_left hX2' (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)
  have hpos : 0 ≤ 4 * π ^ 2 * (3 * K0 2 * (4 / (16 * π ^ 4) * lapSq f)) := by positivity
  have e1 : 4 * π ^ 2 * (∑' j, Acomp f j) ^ 2 * hsNormSq 1 f ≤
      4 * π ^ 2 * (3 * K0 2 * (4 / (16 * π ^ 4) * lapSq f)) * (2 * gradSq f / (4 * π ^ 2)) :=
    mul_le_mul h4 h1b (hsNormSq_nn 1 f) hpos
  refine e1.trans (le_of_eq ?_)
  unfold smallK
  field_simp
  ring

theorem stretching_le_lam {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0)
    {l : ℝ} (hl : 0 < l) :
    stretching f ≤ 1 / 2 * (l * lapSq f + l⁻¹ * ((smallK - 1) * gradSq f * lapSq f)) := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hS := stretching_survives hf3 hd hr
  obtain ⟨hnS, -⟩ := nonlin_l2 hf2
  have hN := nonlin_sq_le_small hf3 h0
  have hLap : HasSum (fun k => waveSq k ^ 2 * modeE f k) (lapSq f) := (lap_split hf2).summable.hasSum
  have hMaj := ((hLap.mul_left l).add (hnS.hasSum.mul_left l⁻¹)).mul_left (1 / 2)
  have hpt : ∀ k, ‖waveSq k * transfer f k‖ ≤
      1 / 2 * (l * (waveSq k ^ 2 * modeE f k) + l⁻¹ * ∑ a, ‖nonlin f k a‖ ^ 2) := by
    intro k
    have hw := waveSq_nn k
    have e1 : ‖waveSq k * transfer f k‖ = waveSq k * |transfer f k| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
    have e2 : |transfer f k| ≤ ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := by
      unfold transfer
      calc |(∑ a, star (f k a) * nonlin f k a).re| ≤ ‖∑ a, star (f k a) * nonlin f k a‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ a, ‖star (f k a) * nonlin f k a‖ := norm_sum_le _ _
        _ = ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star]
    have hsq : ∑ a, (waveSq k * ‖f k a‖) ^ 2 = waveSq k ^ 2 * modeE f k := by
      unfold modeE
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1]
    calc waveSq k * |transfer f k| ≤ waveSq k * ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := mul_le_mul_of_nonneg_left e2 hw
      _ = ∑ a, (waveSq k * ‖f k a‖) * ‖nonlin f k a‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a, 1 / 2 * (l * (waveSq k * ‖f k a‖) ^ 2 + l⁻¹ * ‖nonlin f k a‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => amgm_lam hl _ _
      _ = 1 / 2 * (l * (waveSq k ^ 2 * modeE f k) + l⁻¹ * ∑ a, ‖nonlin f k a‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsq]
  have hnorm := tsum_of_norm_bounded hMaj hpt
  rw [hS.tsum_eq, norm_neg, Real.norm_eq_abs] at hnorm
  have habs := le_abs_self (stretching f)
  have hli : 0 ≤ l⁻¹ := inv_nonneg.2 hl.le
  have h5 := mul_le_mul_of_nonneg_left hN hli
  linarith [hnorm, habs, h5]

theorem stretching_le_small1 {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    stretching f ≤ 1 / 2 * lapSq f * ((smallK - 1) * gradSq f + 1) := by
  have h := stretching_le_lam hf3 hd hr h0 one_pos
  rw [inv_one] at h
  linarith

theorem sqrt_of_family {S H y : ℝ} (hH : 0 ≤ H) (hy : 0 ≤ y)
    (h : ∀ l : ℝ, 0 < l → S ≤ 1 / 2 * (l * H + l⁻¹ * (y * H))) :
    S ≤ Real.sqrt y * H := by
  rcases hy.eq_or_lt with hy0 | hypos
  · have hy' : y = 0 := hy0.symm
    subst hy'
    rw [Real.sqrt_zero, zero_mul]
    by_contra hcon
    have hS : 0 < S := not_le.1 hcon
    rcases hH.eq_or_lt with hH0 | hHpos
    · have h1 := h 1 one_pos
      rw [← hH0] at h1
      norm_num at h1
      linarith
    · have hl : 0 < S / H := div_pos hS hHpos
      have h1 := h (S / H) hl
      have e : S / H * H = S := div_mul_cancel₀ S hHpos.ne'
      simp only [zero_mul, mul_zero, add_zero] at h1
      rw [e] at h1
      linarith
  · have hx : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
    have hx' : Real.sqrt y ≠ 0 := hx.ne'
    have hxx : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
    have h1 := h (Real.sqrt y) hx
    have e : (Real.sqrt y)⁻¹ * (y * H) = Real.sqrt y * H := by
      calc (Real.sqrt y)⁻¹ * (y * H) = (Real.sqrt y)⁻¹ * (Real.sqrt y * Real.sqrt y * H) := by rw [hxx]
        _ = Real.sqrt y * H := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx', one_mul]
    rw [e] at h1
    linarith

theorem stretching_le_sqrt {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    stretching f ≤ Real.sqrt ((smallK - 1) * gradSq f) * lapSq f := by
  refine sqrt_of_family (lapSq_nn f) (mul_nonneg smallK_sub_one_nn (gradSq_nn f)) ?_
  intro l hl
  exact stretching_le_lam hf3 hd hr h0 hl

theorem stretching_le_sqrt_any {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f ≤ Real.sqrt ((smallK - 1) * gradSq f) * lapSq f := by
  have h := stretching_le_sqrt (noMean_inHs hf3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
  rw [stretching_noMean hf3 hd hr, lapSq_noMean, gradSq_noMean] at h
  exact h

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.smallK_sub_one_nn
#print axioms OpenObligations.Torus.Energy.amgm_lam
#print axioms OpenObligations.Torus.Energy.nonlin_sq_le_small
#print axioms OpenObligations.Torus.Energy.stretching_le_lam
#print axioms OpenObligations.Torus.Energy.stretching_le_small1
#print axioms OpenObligations.Torus.Energy.sqrt_of_family
#print axioms OpenObligations.Torus.Energy.stretching_le_sqrt
#print axioms OpenObligations.Torus.Energy.stretching_le_sqrt_any
