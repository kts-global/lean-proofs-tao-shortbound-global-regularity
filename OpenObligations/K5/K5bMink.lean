import Mathlib

/-!
# Integral Minkowski inequality, finite form (S487), for K5(b).
For finitely many complex-valued integrands `f i` on `[0,t]` with `Σ_i w_i² ‖f i τ‖² ≤ g(τ)²` on the open interval, `Σ_i w_i² ‖∫ f i‖² ≤ (∫ g)²`.
Duality proof: with `a_i = ∫ f_i` and `S = Σ w_i² ‖a_i‖²`, the function `h = Σ_i w_i² conj(a_i) f_i` has `∫ h = S` and `‖h τ‖ ≤ √S · g τ` by Cauchy–Schwarz, so `S ≤ √S ∫ g`.
Only interval integrability of each `f i` and of `g` is assumed; the bound is needed on the open interval only (the endpoint is a null set).
-/

set_option maxHeartbeats 800000

open MeasureTheory Set intervalIntegral
open scoped BigOperators

namespace OpenObligations.Torus.K5.Closed

theorem minkowski_fin {ι : Type*} (I : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 t) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 t)
    (hbd : ∀ τ ∈ Ioo 0 t, ∑ i ∈ I, w i ^ 2 * ‖f i τ‖ ^ 2 ≤ g τ ^ 2) (hg0 : ∀ τ ∈ Ioo 0 t, 0 ≤ g τ) :
    ∑ i ∈ I, w i ^ 2 * ‖∫ τ in (0 : ℝ)..t, f i τ‖ ^ 2 ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
  set a : ι → ℂ := fun i => ∫ τ in (0 : ℝ)..t, f i τ with ha
  set S : ℝ := ∑ i ∈ I, w i ^ 2 * ‖a i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  set c : ι → ℂ := fun i => ((w i ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (a i) with hc
  have hci : ∀ i ∈ I, IntervalIntegrable (fun τ => c i * f i τ) volume 0 t := fun i hi => (hf i hi).const_mul (c i)
  have hhi : IntervalIntegrable (fun τ => ∑ i ∈ I, c i * f i τ) volume 0 t := by
    have e : (fun τ => ∑ i ∈ I, c i * f i τ) = ∑ i ∈ I, (fun τ => c i * f i τ) := by
      ext τ; simp [Finset.sum_apply]
    rw [e]; exact IntervalIntegrable.sum I hci
  have hint : ∫ τ in (0 : ℝ)..t, ∑ i ∈ I, c i * f i τ = (S : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (f := fun i τ => c i * f i τ) hci]
    rw [hS]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_const_mul]
    have e : starRingEnd ℂ (a i) * a i = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    show ((w i ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (a i) * a i = _
    rw [mul_assoc, e]; push_cast; ring
  have hbound : ∀ τ ∈ Ioo 0 t, ‖∑ i ∈ I, c i * f i τ‖ ≤ Real.sqrt S * g τ := by
    intro τ hτ
    have e1 : ∑ i ∈ I, (w i * ‖a i‖) ^ 2 = S := by simp only [hS, mul_pow]
    have e2 : Real.sqrt (∑ i ∈ I, (w i * ‖f i τ‖) ^ 2) ≤ g τ := by
      calc Real.sqrt (∑ i ∈ I, (w i * ‖f i τ‖) ^ 2) ≤ Real.sqrt (g τ ^ 2) :=
            Real.sqrt_le_sqrt (by simpa [mul_pow] using hbd τ hτ)
        _ = g τ := Real.sqrt_sq (hg0 τ hτ)
    calc ‖∑ i ∈ I, c i * f i τ‖ ≤ ∑ i ∈ I, ‖c i * f i τ‖ := norm_sum_le _ _
      _ = ∑ i ∈ I, (w i * ‖a i‖) * (w i * ‖f i τ‖) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ‖c i‖ = w i ^ 2 * ‖a i‖ := by simp [hc, sq_abs]
          rw [norm_mul, this]; ring
      _ ≤ Real.sqrt (∑ i ∈ I, (w i * ‖a i‖) ^ 2) * Real.sqrt (∑ i ∈ I, (w i * ‖f i τ‖) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt I _ _
      _ ≤ Real.sqrt S * g τ := by
          rw [e1]; exact mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg _)
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
    rw [MeasureTheory.ae_iff]; simpa using MeasureTheory.measure_singleton t
  have hae : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc 0 t → ‖∑ i ∈ I, c i * f i τ‖ ≤ Real.sqrt S * g τ := by
    filter_upwards [hne] with τ hτ hmem
    exact hbound τ ⟨hmem.1, lt_of_le_of_ne hmem.2 hτ⟩
  have hn := intervalIntegral.norm_integral_le_of_norm_le ht hae (hg.const_mul (Real.sqrt S))
  rw [hint, Complex.norm_real, Real.norm_of_nonneg hS0, intervalIntegral.integral_const_mul] at hn
  rcases eq_or_lt_of_le (Real.sqrt_nonneg S) with h0 | hpos
  · have : S = 0 := (Real.sqrt_eq_zero hS0).mp h0.symm
    rw [this]; positivity
  · have hrB : Real.sqrt S ≤ ∫ τ in (0 : ℝ)..t, g τ := by
      have h2 : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * ∫ τ in (0 : ℝ)..t, g τ := by
        rw [Real.mul_self_sqrt hS0]; exact hn
      exact le_of_mul_le_mul_left h2 hpos
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) hrB 2

#print axioms minkowski_fin

end OpenObligations.Torus.K5.Closed
