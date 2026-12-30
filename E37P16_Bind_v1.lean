import E37_WhatSurvives
import E37P15_Direct_v2
import E37P16_Spread_v1

namespace E37P16

open OpenObligations.Torus OpenObligations.Torus.Energy

theorem nonlin_modeE_summable {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) :
    Summable (modeE (nonlin f)) := by
  obtain ⟨hAs, hAl⟩ := aEu_l1 hf2 h0
  have hA0 : ∀ j, 0 ≤ aEu f j := fun j => Real.sqrt_nonneg _
  have hcomp : ∀ a : Fin 3, Summable (fun k => ‖nonlin f k a‖ ^ 2) := by
    intro a
    have hB0 : ∀ m, 0 ≤ bC f a m := fun m => by unfold bC; positivity
    obtain ⟨hP, hS2, hY⟩ := E37P15.young_l1_l2 hA0 hB0 hAs (bC_sq_summable hf2 a)
    have hpt : ∀ k, ‖nonlin f k a‖ ^ 2 ≤ (∑' j, aEu f j * bC f a (k - j)) ^ 2 := fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (nonlin_norm_le f k a (hP k)) 2
    exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) hpt hS2
  have hdef : modeE (nonlin f) = fun k => ∑ a, ‖nonlin f k a‖ ^ 2 := rfl
  rw [hdef]
  exact summable_sum fun a _ => hcomp a

theorem cs3 (x y : Fin 3 → ℂ) :
    ((∑ a, star (x a) * y a).re) ^ 2 ≤ (∑ a, ‖y a‖ ^ 2) * ∑ a, ‖x a‖ ^ 2 := by
  have h1 : ((∑ a, star (x a) * y a).re) ^ 2 ≤ ‖∑ a, star (x a) * y a‖ ^ 2 := by
    have := Complex.abs_re_le_norm (∑ a, star (x a) * y a)
    calc ((∑ a, star (x a) * y a).re) ^ 2 = |(∑ a, star (x a) * y a).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖∑ a, star (x a) * y a‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : ‖∑ a, star (x a) * y a‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    rw [norm_mul, norm_star]
  have h3 : ‖∑ a, star (x a) * y a‖ ^ 2 ≤ (∑ a, ‖x a‖ * ‖y a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun a => ‖x a‖) (fun a => ‖y a‖)
  calc ((∑ a, star (x a) * y a).re) ^ 2 ≤ _ := h1
    _ ≤ _ := h3
    _ ≤ (∑ a, ‖x a‖ ^ 2) * ∑ a, ‖y a‖ ^ 2 := h4
    _ = _ := mul_comm _ _

theorem transfer_sq_le (f : Field) (k : Mode) :
    (transfer f k) ^ 2 ≤ modeE (nonlin f) k * modeE f k := by
  unfold transfer modeE
  exact cs3 (f k) (nonlin f k)

theorem gap_of_zero_mean {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) :
    4 * Real.pi ^ 2 * ∑' k, modeE f k ≤ ∑' k, modeE f k * waveSq k := by
  have hm : Summable (modeE f) :=
    (hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0 : ℝ) ≤ 2) hf2)).summable
  have hlm : Summable (fun k => modeE f k * waveSq k) :=
    (gradSum_summable hf2).congr fun k => mul_comm _ _
  rw [← tsum_mul_left]
  refine (hm.mul_left (4 * Real.pi ^ 2)).tsum_le_tsum (fun k => ?_) hlm
  by_cases hk : k = 0
  · subst hk
    have : modeE f 0 = 0 := by simp [modeE, h0]
    rw [this]; simp
  · have hw : 4 * Real.pi ^ 2 ≤ waveSq k := by
      rw [waveSq_eq']
      nlinarith [one_le_modeSq' hk, Real.pi_pos]
    have hE := modeE_nn f k
    nlinarith [mul_nonneg hE (sub_nonneg.2 hw)]

theorem stretching_centred_bound {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) (he : 0 < ∑' k, modeE f k) (hx1 : cDir * gradSq f ≤ 1) :
    stretching f - lapSq f ≤
      -((1 + Real.sqrt (1 - cDir * gradSq f)) / 2 * (4 * Real.pi ^ 2 * gradSq f)) := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  have hm : Summable (modeE f) :=
    (hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0 : ℝ) ≤ 3) h3)).summable
  have hn : Summable (modeE (nonlin f)) := nonlin_modeE_summable h2 h0
  have hlm : Summable (fun k => modeE f k * waveSq k) :=
    (gradSum_summable h2).congr fun k => mul_comm _ _
  have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
    (lap_split h2).summable.congr fun k => mul_comm _ _
  have htt0 : HasSum (transfer f) 0 := transfer_cancels h2 hd hr
  have htt : Summable (fun k => -transfer f k) := htt0.summable.neg
  have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) :=
    stretching_survives h3 hd hr
  have hlt : Summable (fun k => waveSq k * -transfer f k) :=
    (hss.summable.neg).congr fun k => by ring
  have hz : ∑' k, -transfer f k = 0 := by rw [tsum_neg, htt0.tsum_eq, neg_zero]
  have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
    have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [this, hss.tsum_eq, neg_neg]
  have hG : ∑' k, modeE f k * waveSq k = gradSq f := tsum_congr fun k => mul_comm _ _
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  have hcD : 0 ≤ cDir := by
    unfold cDir Zlat
    refine div_nonneg (tsum_nonneg fun k => ?_) (by positivity)
    split_ifs <;> positivity
  have hSn : ∑' k, modeE (nonlin f) k ≤
      cDir * (∑' k, modeE f k * waveSq k ^ 2) * (∑' k, modeE f k * waveSq k) := by
    rw [hH, hG]
    exact nonlin_sq_le_direct h2 h0
  have hgap : 4 * Real.pi ^ 2 * (∑' k, modeE f k) ≤ ∑' k, modeE f k * waveSq k :=
    gap_of_zero_mean h2 h0
  have key := centred_rate (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
    (w := waveSq) (k := cDir) (c0 := 4 * Real.pi ^ 2)
    (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k) (fun k => waveSq_nn k)
    (fun k => by simpa using transfer_sq_le f k) hn hm hlm hllm htt hlt hz he hcD
    (by positivity) hSn (by rw [hG]; exact hx1) hgap
  rw [hS, hH, hG] at key
  exact key

end E37P16

#print axioms E37P16.nonlin_modeE_summable
#print axioms E37P16.cs3
#print axioms E37P16.transfer_sq_le
#print axioms E37P16.gap_of_zero_mean
#print axioms E37P16.stretching_centred_bound
