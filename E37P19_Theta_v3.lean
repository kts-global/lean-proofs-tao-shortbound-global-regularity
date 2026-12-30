import Mathlib

open Real Complex

namespace E37P19

noncomputable def Th (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2)

lemma jacobiTheta_real {t : ℝ} (_ht : 0 < t) :
    jacobiTheta (((t / π : ℝ) : ℂ) * I) = ((Th t : ℝ) : ℂ) := by
  unfold jacobiTheta Th
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcancel : (π : ℂ) * ((t : ℂ) / π) = t := by field_simp
  calc (π : ℂ) * I * (n : ℂ) ^ 2 * ((t : ℂ) / π * I)
      = ((π : ℂ) * ((t : ℂ) / π)) * (n : ℂ) ^ 2 * (I * I) := by ring
    _ = -(t : ℂ) * (n : ℂ) ^ 2 := by
        rw [hcancel, Complex.I_mul_I]; ring

theorem theta_reflect {t : ℝ} (ht : 0 < t) : Th (π ^ 2 / t) = Real.sqrt (t / π) * Th t := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpos : 0 < ((((t / π : ℝ) : ℂ) * I)).im := by
    simp
    exact div_pos ht Real.pi_pos
  let τ : UpperHalfPlane := UpperHalfPlane.mk (((t / π : ℝ) : ℂ) * I) hpos
  have hτc : (τ : ℂ) = ((t / π : ℝ) : ℂ) * I := rfl
  have h1 := jacobiTheta_S_smul τ
  have hS : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = (((π ^ 2 / t) / π : ℝ) : ℂ) * I := by
    rw [UpperHalfPlane.modular_S_smul]
    show (-(τ : ℂ))⁻¹ = _
    rw [hτc]
    apply inv_eq_of_mul_eq_one_right
    have : -(((t / π : ℝ) : ℂ) * I) * ((((π ^ 2 / t) / π : ℝ) : ℂ) * I)
        = (((t / π : ℝ) : ℂ) * (((π ^ 2 / t) / π : ℝ) : ℂ)) * (-(I * I)) := by ring
    rw [this, Complex.I_mul_I, neg_neg]
    push_cast
    field_simp
  rw [hS, jacobiTheta_real (div_pos (pow_pos Real.pi_pos 2) ht)] at h1
  rw [hτc, jacobiTheta_real ht] at h1
  have h2 : -I * (((t / π : ℝ) : ℂ) * I) = ((t / π : ℝ) : ℂ) := by
    have : -I * (((t / π : ℝ) : ℂ) * I) = ((t / π : ℝ) : ℂ) * (-(I * I)) := by ring
    rw [this, Complex.I_mul_I]; ring
  rw [h2] at h1
  have h3 : (((t / π : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (t / π) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos ht Real.pi_pos).le]
    norm_num
  rw [h3] at h1
  exact_mod_cast h1

theorem theta_reflect' {t : ℝ} (ht : 0 < t) : Th t = Real.sqrt (π / t) * Th (π ^ 2 / t) := by
  have hs : 0 < π ^ 2 / t := div_pos (pow_pos Real.pi_pos 2) ht
  have h := theta_reflect hs
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  have e1 : π ^ 2 / (π ^ 2 / t) = t := by field_simp
  have e2 : (π ^ 2 / t) / π = π / t := by field_simp
  rw [e1, e2] at h
  exact h

theorem theta_cube_reflect {t : ℝ} (ht : 0 < t) :
    Th t ^ 3 - 1 = Real.sqrt (π / t) ^ 3 * (Th (π ^ 2 / t) ^ 3 - 1) + (Real.sqrt (π / t) ^ 3 - 1) := by
  have h := theta_reflect' ht
  rw [h]
  ring

lemma Th_bound {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) ∧
    Th t ≤ (1 + Real.exp (-t)) / (1 - Real.exp (-t)) := by
  set q : ℝ := Real.exp (-t) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    rw [Real.exp_zero] at this
    exact this
  have hq1' : (1 - q) ≠ 0 := (sub_pos.2 hq1).ne'
  have hg : HasSum (fun n : ℤ => q ^ n.natAbs) ((1 + q) / (1 - q)) := by
    have h1 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0.le hq1
    have h2 : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
      have := h1.mul_left q
      convert this using 1
      funext n
      ring
    have h3 := h1.int_rec h2
    have hfun : (fun n : ℤ => q ^ n.natAbs) =
        @Int.rec (fun _ => ℝ) (fun n : ℕ => q ^ n) (fun n : ℕ => q ^ (n + 1)) := by
      funext n
      cases n <;> simp
    rw [hfun]
    convert h3 using 1
    rw [div_eq_mul_inv]
    ring
  have hle : ∀ n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) ≤ q ^ n.natAbs := by
    intro n
    have h1 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h := Int.natAbs_le_self_sq n
      have h' : (((n.natAbs : ℤ)) : ℝ) ≤ ((n ^ 2 : ℤ) : ℝ) := Int.cast_le.2 h
      simpa using h'
    rw [hq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left h1 ht.le
    linarith
  have hsum : Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle hg.summable
  refine ⟨hsum, ?_⟩
  calc Th t = ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) := rfl
    _ ≤ ∑' n : ℤ, q ^ n.natAbs := Summable.tsum_le_tsum hle hsum hg.summable
    _ = (1 + q) / (1 - q) := hg.tsum_eq

lemma Th_nonneg (t : ℝ) : 0 ≤ Th t := tsum_nonneg (fun n => (Real.exp_pos _).le)

lemma q_small {t : ℝ} (ht : π ≤ t) : Real.exp (-t) ≤ 1 / 20 := by
  have h3 : (3 : ℝ) ≤ t := by linarith [Real.pi_gt_three]
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
  have h20 : (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (20 : ℝ) ≤ Real.exp t := by
    have : Real.exp 3 ≤ Real.exp t := Real.exp_le_exp.2 h3
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma cube_bound {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 20) :
    ((1 + q) / (1 - q)) ^ 3 - 1 ≤ 8 * q := by
  have hq : 0 < 1 - q := by linarith
  rw [div_pow, div_sub_one (pow_pos hq 3).ne', div_le_iff₀ (pow_pos hq 3)]
  have hq2 : q ^ 2 ≤ q * (1 / 20) := by nlinarith
  have hq3 : q ^ 3 ≤ q ^ 2 * (1 / 20) := by nlinarith [pow_nonneg h0 2]
  have hin : 0 ≤ 2 - 24 * q + 22 * q ^ 2 - 8 * q ^ 3 := by
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
  nlinarith [mul_nonneg h0 hin]

lemma theta_cube_large {t : ℝ} (ht : π ≤ t) :
    Th t ^ 3 - 1 ≤ Real.sqrt (π / t) ^ 3 := by
  have htpos : 0 < t := lt_of_lt_of_le Real.pi_pos ht
  obtain ⟨_, hTh⟩ := Th_bound htpos
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 := q_small ht
  have hcube : Th t ^ 3 ≤ ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) ^ 3 :=
    pow_le_pow_left₀ (Th_nonneg t) hTh 3
  have hb := cube_bound hq0 hq1
  have h8 : 8 * Real.exp (-t) ≤ (π / t) ^ 2 := by
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have h314 : (3.14 : ℝ) ≤ t := by linarith
    have hexp : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
      have := Real.sum_le_exp_of_nonneg (x := t) htpos.le 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hexp' : t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by linarith
    have hA : t ^ 2 * (1 / 2 + 3.14 / 6) ≤ t ^ 2 / 2 + t ^ 3 / 6 := by
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 h314)]
    have hpi2 : (9.8 : ℝ) ≤ π ^ 2 := by nlinarith
    have hB : 8 * t ^ 2 ≤ π ^ 2 * Real.exp t := by
      have h1 : π ^ 2 * (t ^ 2 / 2 + t ^ 3 / 6) ≤ π ^ 2 * Real.exp t :=
        mul_le_mul_of_nonneg_left hexp' (sq_nonneg π)
      have h2 : 9.8 * (t ^ 2 * (1 / 2 + 3.14 / 6)) ≤ π ^ 2 * (t ^ 2 / 2 + t ^ 3 / 6) :=
        mul_le_mul hpi2 hA (by positivity) (sq_nonneg π)
      nlinarith [sq_nonneg t]
    have h8e : 8 * Real.exp (-t) = 8 / Real.exp t := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [h8e, div_pow, div_le_div_iff₀ (Real.exp_pos t) (pow_pos htpos 2)]
    exact hB
  have hu1 : π / t ≤ 1 := (div_le_one htpos).2 ht
  have hu0 : 0 ≤ π / t := div_nonneg Real.pi_pos.le htpos.le
  have hr0 : 0 ≤ Real.sqrt (π / t) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (π / t) ^ 2 = π / t := Real.sq_sqrt hu0
  have hr1 : Real.sqrt (π / t) ≤ 1 := by nlinarith
  have h43 : (π / t) ^ 2 ≤ Real.sqrt (π / t) ^ 3 := by
    have e : (π / t) ^ 2 = Real.sqrt (π / t) ^ 4 := by
      calc (π / t) ^ 2 = (Real.sqrt (π / t) ^ 2) ^ 2 := by rw [hr2]
        _ = Real.sqrt (π / t) ^ 4 := by ring
    rw [e]
    nlinarith [pow_nonneg hr0 3, mul_nonneg (pow_nonneg hr0 3) (sub_nonneg.2 hr1)]
  linarith

theorem theta_cube_le {t : ℝ} (ht : 0 < t) : Th t ^ 3 - 1 ≤ Real.sqrt (π / t) ^ 3 := by
  rcases le_total π t with h | h
  · exact theta_cube_large h
  · have hs : π ≤ π ^ 2 / t := by
      rw [le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
    have hL := theta_cube_large hs
    have e : π / (π ^ 2 / t) = t / π := by
      have := Real.pi_ne_zero
      field_simp
    rw [e] at hL
    have hid := theta_cube_reflect ht
    have hc : Real.sqrt (π / t) ^ 3 * Real.sqrt (t / π) ^ 3 = 1 := by
      rw [← mul_pow, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le ht.le)]
      have : π / t * (t / π) = 1 := by
        have := Real.pi_ne_zero
        have := ht.ne'
        field_simp
      rw [this]
      simp
    have hc0 : 0 ≤ Real.sqrt (π / t) ^ 3 := by positivity
    have hm := mul_le_mul_of_nonneg_left hL hc0
    rw [hid]
    linarith

#print axioms Th_bound
#print axioms Th_nonneg
#print axioms q_small
#print axioms cube_bound
#print axioms theta_cube_large
#print axioms theta_cube_le
#print axioms jacobiTheta_real
#print axioms theta_reflect
#print axioms theta_reflect'
#print axioms theta_cube_reflect

end E37P19
