import Mathlib

open Set MeasureTheory intervalIntegral
open scoped BigOperators Real

namespace E37P11

lemma conv_alg {p ET E0 GT G0 IS IH IG B R2 : ℝ} (hp : 0 < p) (hE : ET + 2 * IG = E0)
    (hB : GT + 2 * IH = G0 + 2 * IS) (hIG : IG ≤ R2 / 2)
    (hg : (ET + GT / p) - (E0 + G0 / p) ≤ B) (hX : (B + R2 + 1) * p / 2 < IS - IH) : False := by
  have h1 : (ET + GT / p) - (E0 + G0 / p) = (ET - E0) + (GT - G0) / p := by ring
  have h2 : ET - E0 = -2 * IG := by linarith
  have h3 : GT - G0 = 2 * IS - 2 * IH := by linarith
  rw [h1, h2, h3] at hg
  have h4 : (2 * IS - 2 * IH) / p ≤ B + R2 := by linarith
  have h5 : 2 * IS - 2 * IH ≤ (B + R2) * p := (div_le_iff₀ hp).1 h4
  nlinarith

theorem partition_le_of_increment {G D : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hD : IntervalIntegrable D volume 0 T)
    (hinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → G b - G a = 2 * ∫ s in a..b, D s)
    {n : ℕ} {t : ℕ → ℝ} (ht : Monotone t) (h0 : 0 ≤ t 0) (hn : t n ≤ T) :
    ∑ i ∈ Finset.range n, |G (t (i + 1)) - G (t i)| ≤ 2 * ∫ s in (0 : ℝ)..T, |D s| := by
  have hle : ∀ i, i ≤ n → t i ≤ T := fun i hi => (ht hi).trans hn
  have hnn : ∀ i, 0 ≤ t i := fun i => h0.trans (ht (Nat.zero_le i))
  have step : ∀ i ∈ Finset.range n,
      |G (t (i + 1)) - G (t i)| ≤ 2 * ∫ s in t i..t (i + 1), |D s| := by
    intro i hi
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    have hab : t i ≤ t (i + 1) := ht (Nat.le_succ i)
    rw [hinc _ _ (hnn i) hab (hle _ hi'), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab) (by norm_num)
  have hint : ∀ i < n, IntervalIntegrable (fun s => |D s|) volume (t i) (t (i + 1)) := by
    intro i hi
    have h1 : t i ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT]; exact ⟨hnn i, hle i hi.le⟩
    have h2 : t (i + 1) ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT]; exact ⟨hnn (i + 1), hle (i + 1) hi⟩
    exact hD.abs.mono_set (Set.uIcc_subset_uIcc h1 h2)
  calc ∑ i ∈ Finset.range n, |G (t (i + 1)) - G (t i)|
      ≤ ∑ i ∈ Finset.range n, 2 * ∫ s in t i..t (i + 1), |D s| := Finset.sum_le_sum step
    _ = 2 * ∑ i ∈ Finset.range n, ∫ s in t i..t (i + 1), |D s| := by rw [Finset.mul_sum]
    _ = 2 * ∫ s in t 0..t n, |D s| := by rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    _ ≤ 2 * ∫ s in (0 : ℝ)..T, |D s| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact intervalIntegral.integral_mono_interval h0 (ht (Nat.zero_le n)) hn
          (Filter.Eventually.of_forall fun s => abs_nonneg _) hD.abs

theorem partition_le_four_P {G D : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hD : IntervalIntegrable D volume 0 T)
    (hinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → G b - G a = 2 * ∫ s in a..b, D s)
    {n : ℕ} {t : ℕ → ℝ} (ht : Monotone t) (h0 : 0 ≤ t 0) (hn : t n ≤ T) :
    ∑ i ∈ Finset.range n, |G (t (i + 1)) - G (t i)|
      ≤ 4 * (∫ s in (0 : ℝ)..T, max (D s) 0) + G 0 - G T := by
  have hpart := partition_le_of_increment hT hD hinc ht h0 hn
  have hmax : (fun s => max (D s) 0) = fun s => (|D s| + D s) / 2 := by
    funext s
    rcases le_total (D s) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hpos : IntervalIntegrable (fun s => max (D s) 0) volume 0 T := by
    rw [hmax]; exact (hD.abs.add hD).div_const 2
  have habsf : (fun s => |D s|) = fun s => 2 * max (D s) 0 - D s := by
    funext s
    rcases le_total (D s) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have habs : ∫ s in (0 : ℝ)..T, |D s| =
      2 * (∫ s in (0 : ℝ)..T, max (D s) 0) - ∫ s in (0 : ℝ)..T, D s := by
    rw [habsf, intervalIntegral.integral_sub (hpos.const_mul 2) hD, intervalIntegral.integral_const_mul]
  have hbal := hinc 0 T le_rfl hT le_rfl
  linarith

theorem log_gain_le {f D φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f (2 * D t) t)
    (hD : IntervalIntegrable D volume a b) (hφ : IntervalIntegrable φ volume a b)
    (hsev : ∀ t ∈ Icc a b, D t ≤ φ t * f t) :
    Real.log (f b) - Real.log (f a) ≤ 2 * ∫ t in a..b, φ t := by
  have hlogc : ContinuousOn (fun t => Real.log (f t)) (Icc a b) :=
    hfc.log (fun t ht => (hpos t ht).ne')
  have hder' : ∀ t ∈ Ioo a b, HasDerivAt (fun t => Real.log (f t)) (2 * D t / f t) t :=
    fun t ht => (hder t ht).log (hpos t (Ioo_subset_Icc_self ht)).ne'
  have hinvc : ContinuousOn (fun t => (f t)⁻¹) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hfc.inv₀ (fun t ht => (hpos t ht).ne')
  have hint : IntervalIntegrable (fun t => 2 * D t / f t) volume a b := by
    have h1 : IntervalIntegrable (fun t => (2 * D t) * (f t)⁻¹) volume a b :=
      (hD.const_mul 2).mul_continuousOn hinvc
    simpa [div_eq_mul_inv] using h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hlogc hder' hint
  have hmono : ∫ t in a..b, 2 * D t / f t ≤ ∫ t in a..b, 2 * φ t := by
    apply intervalIntegral.integral_mono_on hab hint (hφ.const_mul 2)
    intro t ht
    have h1 := hsev t ht
    have hp := hpos t ht
    rw [div_le_iff₀ hp]
    nlinarith
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

theorem doubling_cost {G D : ℝ → ℝ} {a b q K : ℝ} (hab : a ≤ b)
    (hGc : ContinuousOn G (Icc a b)) (hK : 0 < K) (hpos : ∀ t ∈ Icc a b, 0 < G t)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt G (2 * D t) t) (hD : IntervalIntegrable D volume a b)
    (hsev : ∀ t ∈ Icc a b, D t ≤ q * G t ^ 2) (hGa : G a = K) (hGb : G b = 2 * K) :
    Real.log 2 ≤ 2 * q * ∫ t in a..b, G t := by
  have hφ : IntervalIntegrable (fun t => q * G t) volume a b :=
    (hGc.intervalIntegrable_of_Icc hab).const_mul q
  have h := log_gain_le hab hGc hpos hder hD hφ
    (fun t ht => le_of_le_of_eq (hsev t ht) (by ring))
  rw [hGa, hGb, Real.log_mul (by norm_num) hK.ne', intervalIntegral.integral_const_mul] at h
  linarith

theorem quadratic_criterion {G D : ℝ → ℝ} {a b C R2 : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt G (2 * D t) t) (hD : IntervalIntegrable D volume a b)
    (hsev : ∀ t ∈ Icc a b, D t ≤ C * G t ^ 2) (hbudget : ∫ t in a..b, G t ≤ R2 / 2) :
    1 + G b ≤ (1 + G a) * Real.exp (C * R2) := by
  have hfc : ContinuousOn (fun t => 1 + G t) (Icc a b) := continuousOn_const.add hGc
  have hfpos : ∀ t ∈ Icc a b, 0 < 1 + G t := fun t ht => by
    have := hG0 t ht; linarith
  have hfder : ∀ t ∈ Ioo a b, HasDerivAt (fun t => 1 + G t) (2 * D t) t := fun t ht =>
    (hder t ht).const_add 1
  have hφ : IntervalIntegrable (fun t => C * G t) volume a b :=
    (hGc.intervalIntegrable_of_Icc hab).const_mul C
  have hlog : Real.log (1 + G b) - Real.log (1 + G a) ≤ 2 * ∫ t in a..b, C * G t :=
    log_gain_le (f := fun t => 1 + G t) hab hfc hfpos hfder hD hφ (fun t ht => by
      have h1 := hsev t ht
      have h2 := hG0 t ht
      show D t ≤ C * G t * (1 + G t)
      nlinarith [mul_nonneg hC h2])
  rw [intervalIntegral.integral_const_mul] at hlog
  have hfa : 0 < 1 + G a := hfpos a ⟨le_rfl, hab⟩
  have hfb : 0 < 1 + G b := hfpos b ⟨hab, le_rfl⟩
  have hle : Real.log (1 + G b) ≤ Real.log (1 + G a) + C * R2 := by
    have : 2 * (C * ∫ t in a..b, G t) ≤ C * R2 := by nlinarith [hbudget, hC]
    linarith
  calc 1 + G b = Real.exp (Real.log (1 + G b)) := (Real.exp_log hfb).symm
    _ ≤ Real.exp (Real.log (1 + G a) + C * R2) := Real.exp_le_exp.2 hle
    _ = (1 + G a) * Real.exp (C * R2) := by rw [Real.exp_add, Real.exp_log hfa]

theorem highset_measure_le {G : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hG0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G t) (hGi : IntervalIntegrable G volume 0 T) :
    K * (volume.restrict (Icc (0 : ℝ) T)).real {t | K ≤ G t} ≤ ∫ t in (0 : ℝ)..T, G t := by
  have hint : Integrable G (volume.restrict (Icc (0 : ℝ) T)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hGi
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) T)] G :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hG0)
  have h := mul_meas_ge_le_integral_of_nonneg hnn hint K
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  exact h

end E37P11

#print axioms E37P11.conv_alg
#print axioms E37P11.partition_le_of_increment
#print axioms E37P11.partition_le_four_P
#print axioms E37P11.log_gain_le
#print axioms E37P11.doubling_cost
#print axioms E37P11.quadratic_criterion
#print axioms E37P11.highset_measure_le
