import E37P29_Preserve_v2
import E37P13_Small_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

theorem hsNormSq2_le {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) :
    hsNormSq 2 f ≤ 4 / (16 * π ^ 4) * lapSq f := by
  have hs := hasSum_hs 2 hf2
  have hl := lap_split hf2
  have hl' := hl.mul_left (4 / (16 * π ^ 4))
  have hle : ∀ k, weight 2 k ^ 2 * modeE f k ≤ 4 / (16 * π ^ 4) * (waveSq k ^ 2 * modeE f k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [modeE, h0]
    · have h1 := p13_one_le_modeSq hk
      have hm := modeE_nn f k
      rw [w2]
      have h4 : (1 + modeSq k) ^ 2 ≤ 4 * modeSq k ^ 2 := by nlinarith
      have e : 4 / (16 * π ^ 4) * (waveSq k ^ 2 * modeE f k) = 4 * modeSq k ^ 2 * modeE f k := by
        unfold waveSq
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h4 hm
  have := hasSum_le hle hs hl'
  have e : lapSq f = 16 * π ^ 4 * (hsNormSq 2 f - 2 * hsNormSq 1 f + hsNormSq 0 f) := hl.tsum_eq
  rw [e]
  exact this

theorem hsNormSq1_le {f : Field} (hf1 : InHs 1 f) (hf0 : InHs 0 f) (h0 : f 0 = 0) :
    hsNormSq 1 f ≤ 2 * gradSq f / (4 * π ^ 2) := by
  have hsp := (h1_split hf1 hf0).2
  have hg := gradSq_gap hf1 hf0
  have hm : modeE f 0 = 0 := by simp [modeE, h0]
  rw [hm, sub_zero] at hg
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have h2 : hsNormSq 0 f ≤ gradSq f / (4 * π ^ 2) := by
    rw [le_div_iff₀ hp]
    linarith
  have h3 : 2 * gradSq f / (4 * π ^ 2) = gradSq f / (4 * π ^ 2) + gradSq f / (4 * π ^ 2) := by ring
  rw [hsp, h3]
  linarith

theorem stretching_le_small {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    stretching f ≤ 1 / 2 * lapSq f * (smallK * gradSq f + 1) := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hf0 : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf1
  have hS := stretching_survives hf3 hd hr
  obtain ⟨hnS, hnB⟩ := nonlin_l2 hf2
  have hAs := P_bound 2 (by norm_num) f hf2
  have hH2 := hsNormSq2_le hf2 h0
  have h1b := hsNormSq1_le hf1 hf0 h0
  have hGn := gradSq_nn f
  have hHn := lapSq_nn f
  have hK3 : 0 ≤ 3 * K0 2 := mul_nonneg (by norm_num) (K0_nn 2)
  have hN : ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (smallK - 1) * lapSq f * gradSq f := by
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
  have hLap : HasSum (fun k => waveSq k ^ 2 * modeE f k) (lapSq f) := (lap_split hf2).summable.hasSum
  have hMaj : HasSum (fun k => 1 / 2 * (waveSq k ^ 2 * modeE f k + ∑ a, ‖nonlin f k a‖ ^ 2))
      (1 / 2 * (lapSq f + ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2)) :=
    (hLap.add hnS.hasSum).mul_left (1 / 2)
  have hpt : ∀ k, ‖waveSq k * transfer f k‖ ≤ 1 / 2 * (waveSq k ^ 2 * modeE f k + ∑ a, ‖nonlin f k a‖ ^ 2) := by
    intro k
    have hw := waveSq_nn k
    have e1 : ‖waveSq k * transfer f k‖ = waveSq k * |transfer f k| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
    have e2 : |transfer f k| ≤ ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := by
      unfold transfer
      calc |(∑ a, star (f k a) * nonlin f k a).re| ≤ ‖∑ a, star (f k a) * nonlin f k a‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ a, ‖star (f k a) * nonlin f k a‖ := norm_sum_le _ _
        _ = ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star]
    rw [e1]
    calc waveSq k * |transfer f k| ≤ waveSq k * ∑ a, ‖f k a‖ * ‖nonlin f k a‖ := mul_le_mul_of_nonneg_left e2 hw
      _ = ∑ a, (waveSq k * ‖f k a‖) * ‖nonlin f k a‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a, 1 / 2 * ((waveSq k * ‖f k a‖) ^ 2 + ‖nonlin f k a‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (waveSq k * ‖f k a‖ - ‖nonlin f k a‖)]
      _ = 1 / 2 * (waveSq k ^ 2 * modeE f k + ∑ a, ‖nonlin f k a‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 2
          unfold modeE
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hnorm := tsum_of_norm_bounded hMaj hpt
  rw [hS.tsum_eq, norm_neg, Real.norm_eq_abs] at hnorm
  have habs := le_abs_self (stretching f)
  have hGH : 0 ≤ lapSq f * gradSq f := mul_nonneg hHn hGn
  nlinarith [hnorm, habs, hN, hGH]

theorem meanZero_preserved {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u) (h0 : u₀ 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : u t 0 = 0 := by
  rw [zero_mode_const hu ht, h0]

theorem gradSq_nonincreasing_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (h0 : u₀ 0 = 0) (hT : 0 ≤ T)
    (hsmall : smallK * gradSq u₀ < 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤ gradSq u₀ := by
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 1 T u₀ u hu hd
  have hrt := Jacobs.Geometry.Preserve.real_preserved 2 1 T u₀ u (by norm_num) one_pos hu hr
  have h3 := OpenObligations.Torus.Smooth.K6_smoothing 2 1 T (by norm_num) one_pos u₀ u hu 3
  have hK : 0 < smallK := by
    unfold smallK
    have : 0 ≤ 4 * π ^ 2 * (3 * K0 2) * (4 / (16 * π ^ 4)) * (2 / (4 * π ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (K0_nn 2))) (by positivity)) (by positivity)
    linarith
  have hbar := E37P13.barrier (G := fun t => gradSq (u t)) (D := fun s => stretching (u s) - lapSq (u s))
    (T := T) (θ := 1 / smallK) hT (gradSq_cont hu) (E37P11.D_intervalIntegrable hu hd hr hT)
    (fun t ht => by
      have := E37P11.gradSq_increment hu hd hr (le_refl 0) ht.1 ht.2
      simp only [hu.initial] at this ⊢
      linarith)
    (fun t ht hle => by
      have htI : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
      have hf3 := h3 t ht
      have hst := stretching_le_small hf3 (hdt t htI) (hrt t htI) (meanZero_preserved hu h0 htI)
      have hH := lapSq_nn (u t)
      have h1 : smallK * gradSq (u t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hle hK.le
        rw [mul_one_div_cancel hK.ne'] at this
        exact this
      show stretching (u t) - lapSq (u t) ≤ 0
      nlinarith [mul_nonneg hH (sub_nonneg.2 h1)])
    (by
      show gradSq (u 0) < 1 / smallK
      rw [hu.initial, lt_div_iff₀ hK]
      linarith)
  intro t ht
  have := hbar t ht
  rw [hu.initial] at this
  exact this

theorem hsNorm_nonincreasing_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (h0 : u₀ 0 = 0) (hT : 0 ≤ T)
    (hsmall : smallK * gradSq u₀ < 1) :
    hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
  obtain ⟨hL, hR, hE, hET, -, -⟩ := shortBound_data hs hd hr hT hu
  have hG := gradSq_nonincreasing_small hs hu hd hr h0 hT hsmall T ⟨hT, le_rfl⟩
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hGT := gradSq_nn (u T)
  have hG0 := gradSq_nn u₀
  have hE0 := hsNormSq_nn 0 u₀
  rw [hL, hR]
  apply Real.sqrt_le_sqrt
  have : gradSq (u T) / (4 * π ^ 2) ≤ gradSq u₀ / (4 * π ^ 2) := div_le_div_of_nonneg_right hG hp.le
  linarith

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.hsNormSq2_le
#print axioms OpenObligations.Torus.Energy.hsNormSq1_le
#print axioms OpenObligations.Torus.Energy.stretching_le_small
#print axioms OpenObligations.Torus.Energy.gradSq_nonincreasing_small
#print axioms OpenObligations.Torus.Energy.hsNorm_nonincreasing_small
