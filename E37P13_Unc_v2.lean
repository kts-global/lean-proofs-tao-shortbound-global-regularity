import E37P13_Small2_v1
import E37P9_Comp_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def noMean (f : Field) : Field := fun k a => if k = 0 then 0 else f k a

lemma noMean_zero (f : Field) : noMean f 0 = 0 := by
  funext a
  simp [noMean]

lemma noMean_ne (f : Field) {k : Mode} (hk : k ≠ 0) (a : Fin 3) : noMean f k a = f k a := by
  simp [noMean, hk]

lemma noMean_inHs {s : ℝ} {f : Field} (hf : InHs s f) : InHs s (noMean f) := by
  intro i
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hf i)
  by_cases hk : k = 0
  · subst hk
    have h : noMean f 0 i = 0 := by simp [noMean]
    show weight s 0 ^ 2 * ‖noMean f 0 i‖ ^ 2 ≤ weight s 0 ^ 2 * ‖f 0 i‖ ^ 2
    rw [h, norm_zero]
    simp
    positivity
  · show weight s k ^ 2 * ‖noMean f k i‖ ^ 2 ≤ weight s k ^ 2 * ‖f k i‖ ^ 2
    rw [noMean_ne f hk i]

lemma noMean_divFree {f : Field} (hd : DivFree f) : DivFree (noMean f) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp [noMean]
  · simpa [noMean, hk] using hd k

lemma noMean_real {f : Field} (hr : IsRealField f) : IsRealField (noMean f) := by
  intro k i
  by_cases hk : k = 0
  · subst hk
    simp [noMean]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [noMean, hk, hk', if_false]
    exact hr k i

lemma galF_noMean {f : Field} (hr : IsRealField f) :
    E37P8.galF (fun a => (f 0 a).re) 0 (noMean f) = f := by
  rw [E37P8.galF_time_zero]
  funext k a
  by_cases hk : k = 0
  · subst hk
    have him : (f 0 a).im = 0 := by
      have h := hr 0 a
      rw [neg_zero] at h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
    have hre : f 0 a = (((f 0 a).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    simp only [noMean, if_true, zero_add]
    exact hre.symm
  · simp [noMean, hk]

theorem stretching_noMean {f : Field} (hf : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching (noMean f) = stretching f := by
  have h := E37P9.stretching_galF (fun a => (f 0 a).re) 0 (noMean_inHs hf) (noMean_divFree hd) (noMean_real hr)
  rw [galF_noMean hr] at h
  exact h.symm

lemma lapSq_noMean (f : Field) : lapSq (noMean f) = lapSq f := by
  unfold lapSq
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]
    rw [this]
    simp
  · have : modeE (noMean f) k = modeE f k := by
      unfold modeE
      exact Finset.sum_congr rfl fun a _ => by rw [noMean_ne f hk a]
    rw [this]

lemma gradSq_noMean (f : Field) : gradSq (noMean f) = gradSq f := by
  unfold gradSq
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]
    rw [this]
    simp
  · have : modeE (noMean f) k = modeE f k := by
      unfold modeE
      exact Finset.sum_congr rfl fun a _ => by rw [noMean_ne f hk a]
    rw [this]

lemma hsNormSq1_noMean_le {f : Field} (hf1 : InHs 1 f) : hsNormSq 1 (noMean f) ≤ hsNormSq 1 f := by
  have h1 := hasSum_hs 1 hf1
  have h2 := hasSum_hs 1 (noMean_inHs hf1)
  refine hasSum_le (fun k => ?_) h2 h1
  by_cases hk : k = 0
  · subst hk
    have : modeE (noMean f) 0 = 0 := by simp [modeE, noMean]
    rw [this, mul_zero]
    exact mul_nonneg (sq_nonneg _) (modeE_nn f 0)
  · have : modeE (noMean f) k = modeE f k := by
      unfold modeE
      exact Finset.sum_congr rfl fun a _ => by rw [noMean_ne f hk a]
    rw [this]

theorem stretching_le_half {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f ≤ 1 / 2 * (lapSq f + ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hS := stretching_survives hf3 hd hr
  obtain ⟨hnS, -⟩ := nonlin_l2 hf2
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
  exact (le_abs_self _).trans hnorm

lemma rpow74_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a ^ (7 / 4 : ℝ) ≤ 1 / 4 * r ^ 3 * a + 3 / 4 * r⁻¹ * a ^ 2 := by
  set y := a ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg ha _
  have h4 : y ^ 4 = a := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have h7 : a ^ (7 / 4 : ℝ) = y ^ 7 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  rw [h7, ← h4]
  have key : 0 ≤ 1 / 4 * r ^ 4 + 3 / 4 * y ^ 4 - r * y ^ 3 := by
    have e : 1 / 4 * r ^ 4 + 3 / 4 * y ^ 4 - r * y ^ 3 = 1 / 4 * ((r - y) ^ 2 * (r ^ 2 + 2 * r * y + 3 * y ^ 2)) := by ring
    rw [e]
    positivity
  have key2 : 0 ≤ 1 / 4 * r ^ 3 + 3 / 4 * r⁻¹ * y ^ 4 - y ^ 3 := by
    have e : 1 / 4 * r ^ 3 + 3 / 4 * r⁻¹ * y ^ 4 - y ^ 3 = r⁻¹ * (1 / 4 * r ^ 4 + 3 / 4 * y ^ 4 - r * y ^ 3) := by
      field_simp
    rw [e]
    exact mul_nonneg (inv_nonneg.2 hr.le) key
  have h5 : 0 ≤ y ^ 4 * (1 / 4 * r ^ 3 + 3 / 4 * r⁻¹ * y ^ 4 - y ^ 3) := mul_nonneg (by positivity) key2
  nlinarith [h5]

theorem hsNormSq74_le {f : Field} (hf2 : InHs 2 f) {r : ℝ} (hr : 0 < r) :
    hsNormSq (7 / 4) f ≤ 1 / 4 * r ^ 3 * hsNormSq 1 f + 3 / 4 * r⁻¹ * hsNormSq 2 f := by
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hf74 : InHs (7 / 4) f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hs74 := hasSum_hs (7 / 4) hf74
  have hs1 := hasSum_hs 1 hf1
  have hs2 := hasSum_hs 2 hf2
  have hcomb := (hs1.mul_left (1 / 4 * r ^ 3)).add (hs2.mul_left (3 / 4 * r⁻¹))
  have hle : ∀ k, weight (7 / 4) k ^ 2 * modeE f k ≤
      1 / 4 * r ^ 3 * (weight 1 k ^ 2 * modeE f k) + 3 / 4 * r⁻¹ * (weight 2 k ^ 2 * modeE f k) := by
    intro k
    have hm := modeE_nn f k
    have ha : (0 : ℝ) ≤ 1 + modeSq k := by linarith [OpenObligations.Torus.K5.Closed.modeSq_nn k]
    rw [OpenObligations.Torus.Lowreg.wsq, w1, w2]
    have h := rpow74_le ha hr
    calc (1 + modeSq k) ^ (7 / 4 : ℝ) * modeE f k
        ≤ (1 / 4 * r ^ 3 * (1 + modeSq k) + 3 / 4 * r⁻¹ * (1 + modeSq k) ^ 2) * modeE f k :=
          mul_le_mul_of_nonneg_right h hm
      _ = _ := by ring
  exact hasSum_le hle hs74 hcomb

def c1 : ℝ := 4 * π ^ 2 * (3 * K0 (7 / 4))
def c2 : ℝ := 4 / (16 * π ^ 4)

lemma c1_nn : 0 ≤ c1 := by
  unfold c1
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (K0_nn _))

lemma c2_nn : 0 ≤ c2 := by
  unfold c2
  positivity

theorem diff_le_meanZero {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    stretching f - lapSq f ≤ 1 / 8 * c1 * (1 + 3 / 4 * c1 * c2 * hsNormSq 1 f) ^ 3 * hsNormSq 1 f ^ 2 := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hAs := P_bound (7 / 4) (by norm_num) f (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2)
  obtain ⟨-, hnB⟩ := nonlin_l2 hf2
  have hS := stretching_le_half hf3 hd hr
  have hH2 := hsNormSq2_le hf2 h0
  have hM0 := hsNormSq_nn 1 f
  have hH0 := lapSq_nn f
  have hc1 := c1_nn
  have hc2 := c2_nn
  set M := hsNormSq 1 f with hM
  set θ : ℝ := 3 / 4 * c1 * c2 * M with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set r : ℝ := 1 + θ with hr1
  have hrpos : 0 < r := by linarith
  have hXs := hsNormSq74_le hf2 hrpos
  have hK3 : 0 ≤ 3 * K0 (7 / 4) := mul_nonneg (by norm_num) (K0_nn _)
  have hNb : ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ c1 * M * (1 / 4 * r ^ 3 * M + 3 / 4 * r⁻¹ * (c2 * lapSq f)) := by
    have e1 : 4 * π ^ 2 * (∑' j, Acomp f j) ^ 2 * M ≤ 4 * π ^ 2 * (3 * K0 (7 / 4) * hsNormSq (7 / 4) f) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAs.2 (by positivity)) hM0
    have e2 : 4 * π ^ 2 * (3 * K0 (7 / 4) * hsNormSq (7 / 4) f) * M = c1 * M * hsNormSq (7 / 4) f := by
      unfold c1
      ring
    have hX2 : hsNormSq 2 f ≤ c2 * lapSq f := hH2
    have e3 : hsNormSq (7 / 4) f ≤ 1 / 4 * r ^ 3 * M + 3 / 4 * r⁻¹ * (c2 * lapSq f) :=
      hXs.trans (by
        have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ 3 / 4 * r⁻¹)
        linarith)
    calc ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ 4 * π ^ 2 * (∑' j, Acomp f j) ^ 2 * M := hnB
      _ ≤ 4 * π ^ 2 * (3 * K0 (7 / 4) * hsNormSq (7 / 4) f) * M := e1
      _ = c1 * M * hsNormSq (7 / 4) f := e2
      _ ≤ c1 * M * (1 / 4 * r ^ 3 * M + 3 / 4 * r⁻¹ * (c2 * lapSq f)) :=
          mul_le_mul_of_nonneg_left e3 (mul_nonneg hc1 hM0)
  have hθr : θ * r⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hrpos]
    linarith
  have hfinal : 1 / 2 * (c1 * M * (1 / 4 * r ^ 3 * M + 3 / 4 * r⁻¹ * (c2 * lapSq f))) =
      1 / 8 * c1 * r ^ 3 * M ^ 2 + 1 / 2 * (θ * r⁻¹) * lapSq f := by
    rw [hθ]
    ring
  have hH' : 1 / 2 * (θ * r⁻¹) * lapSq f ≤ 1 / 2 * lapSq f := by
    have := mul_le_mul_of_nonneg_right hθr hH0
    linarith
  show stretching f - lapSq f ≤ 1 / 8 * c1 * r ^ 3 * M ^ 2
  linarith [hS, hNb, hfinal, hH']

theorem diff_le_general {f : Field} (hf3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f - lapSq f ≤
      c1 / (2 * (4 * π ^ 2) ^ 2) * (1 + 3 / 4 * c1 * c2) ^ 3 * (1 + hsNormSq 1 f) ^ 3 * gradSq f ^ 2 := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf3
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hf0 : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf1
  have hf1' := noMean_inHs hf1
  have hf0' := noMean_inHs hf0
  have h := diff_le_meanZero (noMean_inHs hf3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
  rw [stretching_noMean hf3 hd hr, lapSq_noMean] at h
  have hP := hsNormSq1_le hf1' hf0' (noMean_zero f)
  rw [gradSq_noMean] at hP
  have hmono := hsNormSq1_noMean_le hf1
  have hMn := hsNormSq_nn 1 (noMean f)
  have hM := hsNormSq_nn 1 f
  have hc1 := c1_nn
  have hc2 := c2_nn
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hG := gradSq_nn f
  have hβ : 0 ≤ 3 / 4 * c1 * c2 := by positivity

  have h1 : 1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f) ≤ (1 + 3 / 4 * c1 * c2) * (1 + hsNormSq 1 f) := by
    have := mul_le_mul_of_nonneg_left hmono hβ
    nlinarith [mul_nonneg hβ hM]
  have h1' : 0 ≤ 1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f) := by positivity
  have h2 : (1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f)) ^ 3 ≤
      ((1 + 3 / 4 * c1 * c2) * (1 + hsNormSq 1 f)) ^ 3 := pow_le_pow_left₀ h1' h1 3

  have h3 : hsNormSq 1 (noMean f) ^ 2 ≤ (2 * gradSq f / (4 * π ^ 2)) ^ 2 := pow_le_pow_left₀ hMn hP 2
  have h4 : 1 / 8 * c1 * (1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f)) ^ 3 * hsNormSq 1 (noMean f) ^ 2 ≤
      1 / 8 * c1 * ((1 + 3 / 4 * c1 * c2) * (1 + hsNormSq 1 f)) ^ 3 * (2 * gradSq f / (4 * π ^ 2)) ^ 2 := by
    have hA : 0 ≤ 1 / 8 * c1 := by positivity
    have hB : 0 ≤ (1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f)) ^ 3 := by positivity
    calc 1 / 8 * c1 * (1 + 3 / 4 * c1 * c2 * hsNormSq 1 (noMean f)) ^ 3 * hsNormSq 1 (noMean f) ^ 2
        ≤ 1 / 8 * c1 * ((1 + 3 / 4 * c1 * c2) * (1 + hsNormSq 1 f)) ^ 3 * hsNormSq 1 (noMean f) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg hA (by positivity))
  refine h.trans (h4.trans (le_of_eq ?_))
  field_simp
  ring

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.stretching_noMean
#print axioms OpenObligations.Torus.Energy.stretching_le_half
#print axioms OpenObligations.Torus.Energy.hsNormSq74_le
#print axioms OpenObligations.Torus.Energy.diff_le_meanZero
#print axioms OpenObligations.Torus.Energy.diff_le_general
