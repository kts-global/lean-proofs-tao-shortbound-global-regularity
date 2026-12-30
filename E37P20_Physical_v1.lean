import E37P20_Boundary_v3
import E35P4H
import OpenObligations.Split.Scaling

set_option autoImplicit false

open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.Scaling
open scoped BigOperators Real

namespace E37P20

lemma eng_fscale (c : ℝ) (u : Field) : eng (fscale c u) = c ^ 2 * eng u := by
  unfold eng
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : noMean (fscale c u) = fscale c (noMean u) := by
    funext k a
    simp only [noMean, fscale]
    split_ifs <;> simp
  rw [e]
  unfold modeE fscale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma gradSq_fscale (c : ℝ) (u : Field) : gradSq (fscale c u) = c ^ 2 * gradSq u := by
  unfold gradSq
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : modeE (fscale c u) k = c ^ 2 * modeE u k := by
    unfold modeE fscale
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e]
  ring

theorem global_of_region_viscosity {ν : ℝ} (hν : 0 < ν) {u₀ : Field} (hs : ∀ r, InHs r u₀)
    (hd : DivFree u₀) (hr : IsRealField u₀) (h : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2 * ν ^ 4) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hd0 : DivFree (fscale ν⁻¹ u₀) := fun k => by
    have : (∑ i, (k i : ℂ) * (fscale ν⁻¹ u₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u₀ k i := by
      unfold fscale
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hd k, mul_zero]
  have hr0 : IsRealField (fscale ν⁻¹ u₀) := fun k i => by
    show (ν⁻¹ : ℝ) * u₀ (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u₀ k i)
    rw [hr k i]
    simp [star_mul']
  have h0 : eng (fscale ν⁻¹ u₀) * gradSq (fscale ν⁻¹ u₀) ≤ 144 * π ^ 2 := by
    rw [eng_fscale, gradSq_fscale]
    have e : (ν⁻¹) ^ 2 * eng u₀ * ((ν⁻¹) ^ 2 * gradSq u₀) = (eng u₀ * gradSq u₀) / ν ^ 4 := by
      have hne : ν ≠ 0 := hν.ne'
      field_simp
    rw [e, div_le_iff₀ (pow_pos hν 4)]
    exact h
  obtain ⟨w, hw⟩ := global_of_closed_region (fun r => inHs_fscale r _ _ (hs r)) hd0 hr0 h0
  refine ⟨fun t => fscale ν (w (ν * t)), fun T hT => ?_⟩
  have := mild_scale_up 2 ν T hν hT (fscale ν⁻¹ u₀) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : fscale ν (fscale ν⁻¹ u₀) = u₀ := by
    funext k a
    simp only [fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  rwa [e] at this

theorem physical_of_region {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (hsmall : eng (coeff (E34P4.shiftMean c3)) * gradSq (coeff (E34P4.shiftMean c3))
      ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce := by
  have e1 := E34P6.child_1_of_K10 E34P6.K10_proved c3 h1 h2
  have e2 := E34P6.child_2_of_K10 E34P6.K10_proved c3 h1 h2
  have e4 := E34P6.child_4_of_K10 E34P6.K10_proved c3 h1 h2
  obtain ⟨s1, s2, _, s4⟩ := (E34P4.shifted_hypotheses_iff c3).mpr ⟨e1, e2, e4⟩
  obtain ⟨w, hw⟩ := global_of_region_viscosity hν s1 s2 s4 hsmall
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c3) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  obtain ⟨hall, hdf, hreal, hsyn⟩ := E34P6.K10_proved _ hcmp
  obtain ⟨p, hp⟩ := E35P4H.K12_proved ν hν _ hall hdf hreal w hw
  rw [hsyn] at hp
  have hk := E34P5K11.K11 ν c3 (E34P4.meanOf c3) (fun x t => synth (w t) x) p hp
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := E34P5C0.cmp_to_clay ν c3 _ _ hk
  exact ⟨_, _, hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩

end E37P20

#print axioms E37P20.global_of_region_viscosity
#print axioms E37P20.physical_of_region
