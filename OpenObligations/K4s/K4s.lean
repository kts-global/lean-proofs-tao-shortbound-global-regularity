import Mathlib
import OpenObligations.Torus.Core

/-!
# K4, smoothing part (S480): the heat multiplier gains `r` derivatives at the cost `(1 + (ν t)^(-r))`.
Scalar fact: `y^r e^(-y) ≤ (r/e)^r` for `y ≥ 0, r ≥ 0` (from `1 + z ≤ e^z` at `z = y/r - 1`).
Mode bound: `(1+x)^r e^(-8π²νt x) ≤ 2^r (1 + c₀ (ν t)^(-r))` with `c₀ = (r/e)^r / (8π²)^r`.
`K4_heat_smoothing_closed` has exactly the statement of `OpenObligations.Torus.K4_heat_smoothing` (checked by `example … := rfl`).
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.K4s

lemma modeSq_nonneg' (k : Mode) : 0 ≤ modeSq k := by
  unfold modeSq; positivity

lemma weight_sq (s : ℝ) (k : Mode) : weight s k ^ 2 = (1 + modeSq k) ^ s := by
  have h : 0 ≤ 1 + modeSq k := by have := modeSq_nonneg' k; linarith
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  congr 1; push_cast; ring

lemma rpow_exp_le_pos (r y : ℝ) (hr : 0 < r) (hy : 0 ≤ y) :
    y ^ r * Real.exp (-y) ≤ (r / Real.exp 1) ^ r := by
  have h1 : y / r ≤ Real.exp (y / r - 1) := by
    have := Real.add_one_le_exp (y / r - 1); linarith
  have h2 : (y / r) ^ r ≤ (Real.exp (y / r - 1)) ^ r :=
    Real.rpow_le_rpow (div_nonneg hy hr.le) h1 hr.le
  have h3 : (Real.exp (y / r - 1)) ^ r = Real.exp (y - r) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have h6 : (y / r) ^ r ≤ Real.exp (y - r) := by rw [← h3]; exact h2
  have h4 : y ^ r = r ^ r * (y / r) ^ r := by
    rw [← Real.mul_rpow hr.le (div_nonneg hy hr.le)]; congr 1; field_simp
  have h5 : (r / Real.exp 1) ^ r = r ^ r * Real.exp (-r) := by
    rw [Real.div_rpow hr.le (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_neg, div_eq_mul_inv]
  rw [h5, h4]
  calc r ^ r * (y / r) ^ r * Real.exp (-y) ≤ r ^ r * Real.exp (y - r) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hr.le r)) (Real.exp_pos _).le
    _ = r ^ r * Real.exp (-r) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma rpow_exp_le (r y : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y) :
    y ^ r * Real.exp (-y) ≤ (r / Real.exp 1) ^ r := by
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [Real.rpow_zero, Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.2 (by linarith)
  · exact rpow_exp_le_pos r y h hy

lemma one_add_rpow_le (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) : (1 + x) ^ r ≤ 2 ^ r * (1 + x ^ r) := by
  have h2 : (0 : ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) r
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg hx r
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ r ≤ 2 ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr
      _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith [mul_nonneg h2 hxr]
  · calc (1 + x) ^ r ≤ (2 * x) ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr
      _ = 2 ^ r * x ^ r := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith [mul_nonneg h2 hxr]

lemma mode_bound (r ν t : ℝ) (hr : 0 ≤ r) (hν : 0 < ν) (ht : 0 < t) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x)) ≤
      2 ^ r * (1 + ((r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r) * ((ν * t)⁻¹) ^ r) := by
  have hl : 0 < 8 * π ^ 2 * ν * t := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) r
  have hE : Real.exp (-(8 * π ^ 2 * ν * t * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hA : 0 < (8 * π ^ 2) ^ r := Real.rpow_pos_of_pos (by positivity) r
  have hB : 0 < (ν * t) ^ r := Real.rpow_pos_of_pos (by positivity) r
  have hxe : x ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x)) ≤
      ((r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r) * ((ν * t)⁻¹) ^ r := by
    have key := rpow_exp_le r ((8 * π ^ 2 * ν * t) * x) hr (by positivity)
    have hmul : ((8 * π ^ 2 * ν * t) * x) ^ r = (8 * π ^ 2 * ν * t) ^ r * x ^ r := Real.mul_rpow hl.le hx
    have hsplit : (8 * π ^ 2 * ν * t) ^ r = (8 * π ^ 2) ^ r * (ν * t) ^ r := by
      rw [show 8 * π ^ 2 * ν * t = (8 * π ^ 2) * (ν * t) by ring]
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [hmul, hsplit] at key
    have hinv : ((ν * t)⁻¹) ^ r = ((ν * t) ^ r)⁻¹ := Real.inv_rpow (by positivity) r
    rw [hinv]
    have hP : 0 < (8 * π ^ 2) ^ r * (ν * t) ^ r := mul_pos hA hB
    have hq : x ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x)) ≤ (r / Real.exp 1) ^ r / ((8 * π ^ 2) ^ r * (ν * t) ^ r) := by
      rw [le_div_iff₀ hP]
      calc x ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x)) * ((8 * π ^ 2) ^ r * (ν * t) ^ r)
          = ((8 * π ^ 2) ^ r * (ν * t) ^ r * x ^ r) * Real.exp (-(8 * π ^ 2 * ν * t * x)) := by ring
        _ ≤ (r / Real.exp 1) ^ r := key
    calc _ ≤ _ := hq
      _ = (r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r * ((ν * t) ^ r)⁻¹ := by field_simp
  calc (1 + x) ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x))
      ≤ (2 ^ r * (1 + x ^ r)) * Real.exp (-(8 * π ^ 2 * ν * t * x)) :=
        mul_le_mul_of_nonneg_right (one_add_rpow_le x r hx hr) (Real.exp_pos _).le
    _ = 2 ^ r * (Real.exp (-(8 * π ^ 2 * ν * t * x)) + x ^ r * Real.exp (-(8 * π ^ 2 * ν * t * x))) := by ring
    _ ≤ 2 ^ r * (1 + ((r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r) * ((ν * t)⁻¹) ^ r) :=
        mul_le_mul_of_nonneg_left (by linarith [hE, hxe]) h2

theorem K4_heat_smoothing_closed (s r ν : ℝ) (hr : 0 ≤ r) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ u : Field, InHs s u →
      InHs (s + r) (heat ν t u) ∧
      hsNormSq (s + r) (heat ν t u) ≤ C * (1 + ((ν * t)⁻¹) ^ r) * hsNormSq s u := by
  have hc0nn : 0 ≤ (r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r :=
    div_nonneg (Real.rpow_nonneg (div_nonneg hr (Real.exp_pos 1).le) r) (Real.rpow_nonneg (by positivity) r)
  set c0 : ℝ := (r / Real.exp 1) ^ r / (8 * π ^ 2) ^ r with hc0
  have h2pos : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos (by norm_num) r
  refine ⟨2 ^ r * (1 + c0), mul_pos h2pos (by linarith), ?_⟩
  intro t ht u hu
  set w : ℝ := ((ν * t)⁻¹) ^ r with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (inv_nonneg.2 (by positivity)) r
  have key : ∀ (i : Fin 3) (k : Mode),
      weight (s + r) k ^ 2 * ‖heat ν t u k i‖ ^ 2 ≤ (2 ^ r * (1 + c0) * (1 + w)) * (weight s k ^ 2 * ‖u k i‖ ^ 2) := by
    intro i k
    have hx := modeSq_nonneg' k
    have hpos : 0 < 1 + modeSq k := by linarith
    have hm : 0 < heatMult ν t k := Real.exp_pos _
    have hn : ‖heat ν t u k i‖ = heatMult ν t k * ‖u k i‖ := by
      simp only [heat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have hhm : heatMult ν t k ^ 2 = Real.exp (-(8 * π ^ 2 * ν * t * modeSq k)) := by
      unfold heatMult waveSq; rw [sq, ← Real.exp_add]; congr 1; ring
    have e1 : weight (s + r) k ^ 2 = (1 + modeSq k) ^ s * (1 + modeSq k) ^ r := by
      rw [weight_sq, Real.rpow_add hpos]
    have e2 : weight s k ^ 2 = (1 + modeSq k) ^ s := weight_sq s k
    have e3 : ‖heat ν t u k i‖ ^ 2 = Real.exp (-(8 * π ^ 2 * ν * t * modeSq k)) * ‖u k i‖ ^ 2 := by
      rw [hn, mul_pow, hhm]
    have hmb := mode_bound r ν t hr hν ht (modeSq k) hx
    have hCb : 2 ^ r * (1 + c0 * w) ≤ 2 ^ r * (1 + c0) * (1 + w) := by
      nlinarith [mul_nonneg h2pos.le (add_nonneg hc0nn hw0)]
    have hq : 0 ≤ (1 + modeSq k) ^ s * ‖u k i‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hpos.le s) (sq_nonneg _)
    rw [e1, e3, e2]
    calc (1 + modeSq k) ^ s * (1 + modeSq k) ^ r * (Real.exp (-(8 * π ^ 2 * ν * t * modeSq k)) * ‖u k i‖ ^ 2)
        = ((1 + modeSq k) ^ s * ‖u k i‖ ^ 2) * ((1 + modeSq k) ^ r * Real.exp (-(8 * π ^ 2 * ν * t * modeSq k))) := by ring
      _ ≤ ((1 + modeSq k) ^ s * ‖u k i‖ ^ 2) * (2 ^ r * (1 + c0) * (1 + w)) :=
          mul_le_mul_of_nonneg_left (hmb.trans hCb) hq
      _ = (2 ^ r * (1 + c0) * (1 + w)) * ((1 + modeSq k) ^ s * ‖u k i‖ ^ 2) := by ring
  have hs : ∀ i : Fin 3, InHsS (s + r) fun k => heat ν t u k i := fun i =>
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => key i k) ((hu i).mul_left _)
  refine ⟨hs, ?_⟩
  unfold hsNormSq hsNormSqS
  calc ∑ i : Fin 3, ∑' k : Mode, weight (s + r) k ^ 2 * ‖heat ν t u k i‖ ^ 2
      ≤ ∑ i : Fin 3, (2 ^ r * (1 + c0) * (1 + w)) * ∑' k : Mode, weight s k ^ 2 * ‖u k i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← tsum_mul_left]
        exact Summable.tsum_le_tsum (key i) (hs i) ((hu i).mul_left _)
    _ = (2 ^ r * (1 + c0) * (1 + w)) * ∑ i : Fin 3, ∑' k : Mode, weight s k ^ 2 * ‖u k i‖ ^ 2 := by
        rw [Finset.mul_sum]


end OpenObligations.Torus.K4s
