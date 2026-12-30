import E37P12_Gron_v1

open Set MeasureTheory intervalIntegral
open scoped Real

namespace E37P14

theorem decay_of_two_time {f : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hfc : ContinuousOn f (Icc 0 T))
    (h : ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, r ≤ t →
      f t + c * ∫ x in r..t, f x ≤ f r) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ f 0 * Real.exp (-(c * t)) := by
  intro t0 ht0
  have hsubc : ContinuousOn (fun ρ : ℝ => t0 - ρ) (Icc 0 t0) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo (fun ρ : ℝ => t0 - ρ) (Icc 0 t0) (Icc 0 T) := by
    intro ρ hρ
    exact ⟨by linarith [hρ.2], by linarith [hρ.1, ht0.2]⟩
  have hcont : ContinuousOn (fun ρ : ℝ => -f (t0 - ρ)) (Icc 0 t0) :=
    (hfc.comp hsubc hmaps).neg
  have key := E37P12.gronwall_int (f := fun ρ : ℝ => -f (t0 - ρ)) (c := fun _ : ℝ => c)
    (a := 0) (b := t0) (A := -f t0) ht0.1 hcont continuousOn_const (fun _ _ => hc) ?_
  · have hk : -f (t0 - t0) ≤ -f t0 * Real.exp (∫ s in (0 : ℝ)..t0, c) := key t0 ⟨ht0.1, le_rfl⟩
    have e : (∫ s in (0 : ℝ)..t0, c) = t0 * c := by simp
    rw [e, sub_self] at hk
    have hk' : f t0 * Real.exp (t0 * c) ≤ f 0 := by linarith
    have hpos := Real.exp_pos (t0 * c)
    have e2 : Real.exp (-(c * t0)) = (Real.exp (t0 * c))⁻¹ := by
      rw [Real.exp_neg, mul_comm]
    rw [e2, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hk'
  · intro ρ hρ
    have hr : t0 - ρ ∈ Icc (0 : ℝ) T := ⟨by linarith [hρ.2], by linarith [hρ.1, ht0.2]⟩
    have h1 := h (t0 - ρ) hr t0 ht0 (by linarith [hρ.1])
    have e1 : (∫ σ in (0 : ℝ)..ρ, f (t0 - σ)) = ∫ x in (t0 - ρ)..(t0 - 0), f x := by
      rw [intervalIntegral.integral_comp_sub_left]
    rw [sub_zero] at e1
    have e2 : (∫ s in (0 : ℝ)..ρ, c * (-f (t0 - s))) = -(c * ∫ s in (0 : ℝ)..ρ, f (t0 - s)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
      ring
    show -f (t0 - ρ) ≤ -f t0 + ∫ s in (0 : ℝ)..ρ, c * (-f (t0 - s))
    rw [e2, e1]
    linarith

end E37P14

#print axioms E37P14.decay_of_two_time
