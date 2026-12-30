import E37_WhatSurvives
import E37P15_Direct_v2
import E37P16_Spread_v1
import E37P16_Bind_v1

namespace E37P17

open OpenObligations.Torus OpenObligations.Torus.Energy

theorem cDir_nonneg : 0 ≤ cDir := by
  unfold cDir Zlat
  refine div_nonneg (tsum_nonneg fun k => ?_) (by positivity)
  split_ifs <;> positivity

theorem stretching_le_sqrt_direct {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) :
    stretching f ≤ Real.sqrt (cDir * gradSq f) * lapSq f := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  have hn : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable h2 h0
  have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
    (lap_split h2).summable.congr fun k => mul_comm _ _
  have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) :=
    stretching_survives h3 hd hr
  have hlt : Summable (fun k => waveSq k * -transfer f k) :=
    (hss.summable.neg).congr fun k => by ring
  have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
    have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [this, hss.tsum_eq, neg_neg]
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  have hcD := cDir_nonneg

  have hu2 : Summable (fun k => (Real.sqrt (modeE (nonlin f) k)) ^ 2) :=
    hn.congr fun k => (Real.sq_sqrt (modeE_nn (nonlin f) k)).symm
  have hv2 : ∀ k, (waveSq k * Real.sqrt (modeE f k)) ^ 2 = modeE f k * waveSq k ^ 2 := by
    intro k
    rw [mul_pow, Real.sq_sqrt (modeE_nn f k)]
    ring
  have hvs : Summable (fun k => (waveSq k * Real.sqrt (modeE f k)) ^ 2) :=
    hllm.congr fun k => (hv2 k).symm
  obtain ⟨hsuv, hcs⟩ := E37P15.cs_tsum_sq
    (u := fun k => Real.sqrt (modeE (nonlin f) k))
    (v := fun k => waveSq k * Real.sqrt (modeE f k))
    (fun k => Real.sqrt_nonneg _) (fun k => mul_nonneg (waveSq_nn k) (Real.sqrt_nonneg _)) hu2 hvs

  have hpt : ∀ k, waveSq k * -transfer f k ≤
      Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) := by
    intro k
    have hw := waveSq_nn k
    have habs : |transfer f k| ≤ Real.sqrt (modeE (nonlin f) k * modeE f k) :=
      Real.abs_le_sqrt (E37P16.transfer_sq_le f k)
    have hsq : Real.sqrt (modeE (nonlin f) k * modeE f k) =
        Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k) :=
      Real.sqrt_mul (modeE_nn (nonlin f) k) _
    rw [hsq] at habs
    have h1 : -transfer f k ≤ Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k) :=
      (neg_le_abs _).trans habs
    have h2' := mul_le_mul_of_nonneg_left h1 hw
    calc waveSq k * -transfer f k
        ≤ waveSq k * (Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k)) := h2'
      _ = Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) := by ring
  have hmajor : ∑' k, waveSq k * -transfer f k ≤
      ∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) :=
    hlt.tsum_le_tsum hpt hsuv
  rw [hS] at hmajor

  have hU : ∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2 ≤ cDir * lapSq f * gradSq f := by
    have e1 : ∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2 = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 :=
      tsum_congr fun k => Real.sq_sqrt (modeE_nn (nonlin f) k)
    rw [e1]
    exact nonlin_sq_le_direct h2 h0
  have hV : ∑' k, (waveSq k * Real.sqrt (modeE f k)) ^ 2 = lapSq f := by
    rw [tsum_congr hv2, hH]
  rw [hV] at hcs
  have hHn := lapSq_nn f
  have hGn := gradSq_nn f
  have hcs2 : (∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k))) ^ 2 ≤
      (cDir * gradSq f) * lapSq f ^ 2 := by
    calc _ ≤ (∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2) * lapSq f := hcs
      _ ≤ (cDir * lapSq f * gradSq f) * lapSq f := mul_le_mul_of_nonneg_right hU hHn
      _ = (cDir * gradSq f) * lapSq f ^ 2 := by ring
  have habs : |∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k))| ≤
      Real.sqrt ((cDir * gradSq f) * lapSq f ^ 2) := Real.abs_le_sqrt hcs2
  have hsr : Real.sqrt ((cDir * gradSq f) * lapSq f ^ 2) = Real.sqrt (cDir * gradSq f) * lapSq f := by
    rw [Real.sqrt_mul (mul_nonneg hcD hGn), Real.sqrt_sq hHn]
  rw [hsr] at habs
  exact hmajor.trans ((le_abs_self _).trans habs)

theorem prod_bound_sqrt_direct {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) :
    stretching f - lapSq f ≤ (Real.sqrt (cDir * gradSq f) - 1) * lapSq f := by
  have h := stretching_le_sqrt_direct h3 hd hr h0
  linarith

theorem prod_bound_quad_direct {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) :
    2 * (stretching f - lapSq f) ≤ (cDir * gradSq f - 1) * lapSq f := by
  have hcD := cDir_nonneg
  have hp := prod_bound_sqrt_direct h3 hd hr h0
  have hH := lapSq_nn f
  have hx2 : Real.sqrt (cDir * gradSq f) ^ 2 = cDir * gradSq f :=
    Real.sq_sqrt (mul_nonneg hcD (gradSq_nn _))
  have hx2H : Real.sqrt (cDir * gradSq f) ^ 2 * lapSq f = cDir * gradSq f * lapSq f := by rw [hx2]
  nlinarith [mul_nonneg hH (sq_nonneg (Real.sqrt (cDir * gradSq f) - 1)), hx2H, hp]

end E37P17

#print axioms E37P17.cDir_nonneg
#print axioms E37P17.stretching_le_sqrt_direct
#print axioms E37P17.prod_bound_sqrt_direct
#print axioms E37P17.prod_bound_quad_direct
