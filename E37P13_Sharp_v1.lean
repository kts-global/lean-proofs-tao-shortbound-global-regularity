import E37P12_AE_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

theorem gradSq_energy_comparison_ae {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      gradSq (u t) ≤ gradSq u₀ * Real.exp (C * (hsNormSq 0 u₀ - hsNormSq 0 (u t))) := by
  intro t ht
  have h := gradSq_quadratic_comparison_ae hu hd hr hT hC hsev t ht
  rw [hu.initial] at h
  obtain ⟨-, hen⟩ := energy_identity ht.1 one_pos (E37P11.mild_restrict' ht.2 hu) hd hr
  have e : 2 * C * ∫ s in (0 : ℝ)..t, gradSq (u s) = C * (hsNormSq 0 u₀ - hsNormSq 0 (u t)) := by
    have h3 : hsNormSq 0 u₀ - hsNormSq 0 (u t) = 2 * ∫ s in (0 : ℝ)..t, gradSq (u s) := by linarith
    rw [h3]
    ring
  rw [e] at h
  exact h

theorem hsNorm_le_of_severityAE {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2) :
    hsNorm 1 (u T) ≤ hsNorm 1 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2 / 2) := by
  obtain ⟨hL, hR, hE, hET, -, -⟩ := shortBound_data hs hd hr hT hu
  have hmain := gradSq_energy_comparison_ae hu hd hr hT hC hsev T ⟨hT, le_rfl⟩
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hG0 := gradSq_nn u₀
  have hGT := gradSq_nn (u T)
  have hE0 := hsNormSq_nn 0 u₀
  have hnn : 0 ≤ hsNorm 1 u₀ := by rw [hR]; exact Real.sqrt_nonneg _
  have hG0n : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hG0 hp.le
  have hA2 : hsNorm 1 u₀ ^ 2 = hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2) := by
    rw [hR, Real.sq_sqrt (add_nonneg hE0 hG0n)]
  have hE0le : hsNormSq 0 u₀ ≤ hsNorm 1 u₀ ^ 2 := by linarith
  have hexp1 : Real.exp (C * (hsNormSq 0 u₀ - hsNormSq 0 (u T))) ≤ Real.exp (C * hsNorm 1 u₀ ^ 2) := by
    apply Real.exp_le_exp.2
    have h5 : hsNormSq 0 u₀ - hsNormSq 0 (u T) ≤ hsNorm 1 u₀ ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left h5 hC
  have hone : 1 ≤ Real.exp (C * hsNorm 1 u₀ ^ 2) := Real.one_le_exp (mul_nonneg hC (sq_nonneg _))
  have hh : gradSq (u T) ≤ gradSq u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2) :=
    hmain.trans (mul_le_mul_of_nonneg_left hexp1 hG0)
  have h1 : gradSq (u T) / (4 * π ^ 2) ≤ gradSq u₀ / (4 * π ^ 2) * Real.exp (C * hsNorm 1 u₀ ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh hp.le
  have h2 : hsNormSq 0 (u T) ≤ hsNormSq 0 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2) := by
    calc hsNormSq 0 (u T) ≤ hsNormSq 0 u₀ := hET
      _ = hsNormSq 0 u₀ * 1 := (mul_one _).symm
      _ ≤ hsNormSq 0 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2) := mul_le_mul_of_nonneg_left hone hE0
  have h3 : hsNorm 1 u₀ ^ 2 * Real.exp (C * hsNorm 1 u₀ ^ 2) =
      hsNormSq 0 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2) +
        gradSq u₀ / (4 * π ^ 2) * Real.exp (C * hsNorm 1 u₀ ^ 2) := by
    rw [hA2]
    ring
  have hLsq : hsNorm 1 (u T) ^ 2 = hsNormSq 0 (u T) + gradSq (u T) / (4 * π ^ 2) := by
    rw [hL, Real.sq_sqrt (add_nonneg hE (div_nonneg hGT hp.le))]
  have hex2 : Real.exp (C * hsNorm 1 u₀ ^ 2 / 2) ^ 2 = Real.exp (C * hsNorm 1 u₀ ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hsq : hsNorm 1 (u T) ^ 2 ≤ (hsNorm 1 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2 / 2)) ^ 2 := by
    rw [mul_pow, hex2, hLsq]
    linarith
  have hy : 0 ≤ hsNorm 1 u₀ * Real.exp (C * hsNorm 1 u₀ ^ 2 / 2) := mul_nonneg hnn (Real.exp_pos _).le
  by_contra hcon
  push_neg at hcon
  nlinarith [hsq, hcon, hy]

theorem shortBound_of_severityAE_sharp : QuadraticSeverityAE → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => max a 0 * Real.exp (c a * max a 0 ^ 2 / 2), ?_, ?_⟩
  · intro a b hab
    have h1 : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    have h1' : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
    have h2 : c a * max a 0 ^ 2 ≤ c b * max b 0 ^ 2 := mul_le_mul (hcm hab) h1' (by positivity) (hc0 b)
    have h3 : Real.exp (c a * max a 0 ^ 2 / 2) ≤ Real.exp (c b * max b 0 ^ 2 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    exact mul_le_mul h1 h3 (Real.exp_pos _).le ((le_max_right a 0).trans h1)
  · intro u₀ hs hd hr T hT hT1 u hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hmain := hsNorm_le_of_severityAE hs hu hd hr hT.le (hc0 (hsNorm 1 u₀)) hq'
    have hnn : 0 ≤ hsNorm 1 u₀ := by
      obtain ⟨-, hR, -⟩ := shortBound_data hs hd hr hT.le hu
      rw [hR]
      exact Real.sqrt_nonneg _
    show hsNorm 1 (u T) ≤ max (hsNorm 1 u₀) 0 * Real.exp (c (hsNorm 1 u₀) * max (hsNorm 1 u₀) 0 ^ 2 / 2)
    rw [max_eq_left hnn]
    exact hmain

theorem sharp_le_old (c : ℝ → ℝ) (a : ℝ) :
    max a 0 * Real.exp (c a * max a 0 ^ 2 / 2) ≤
      Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)) := by
  have hx : 0 ≤ max a 0 * Real.exp (c a * max a 0 ^ 2 / 2) :=
    mul_nonneg ((le_max_right a 0)) (Real.exp_pos _).le
  have hex2 : Real.exp (c a * max a 0 ^ 2 / 2) ^ 2 = Real.exp (c a * max a 0 ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc max a 0 * Real.exp (c a * max a 0 ^ 2 / 2)
      = Real.sqrt ((max a 0 * Real.exp (c a * max a 0 ^ 2 / 2)) ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow, hex2]
        nlinarith [sq_nonneg (max a 0)]

theorem sharp_lt_old (c : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    max a 0 * Real.exp (c a * max a 0 ^ 2 / 2) <
      Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)) := by
  have hma : max a 0 = a := max_eq_left ha.le
  have hx : 0 ≤ max a 0 * Real.exp (c a * max a 0 ^ 2 / 2) :=
    mul_nonneg ((le_max_right a 0)) (Real.exp_pos _).le
  have hex2 : Real.exp (c a * max a 0 ^ 2 / 2) ^ 2 = Real.exp (c a * max a 0 ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hapos : 0 < max a 0 ^ 2 := by rw [hma]; positivity
  calc max a 0 * Real.exp (c a * max a 0 ^ 2 / 2)
      = Real.sqrt ((max a 0 * Real.exp (c a * max a 0 ^ 2 / 2)) ^ 2) := (Real.sqrt_sq hx).symm
    _ < Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)) := by
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        rw [mul_pow, hex2]
        linarith

theorem sharp_of_zero (c : ℝ → ℝ) {a : ℝ} (h : c a = 0) :
    max a 0 * Real.exp (c a * max a 0 ^ 2 / 2) = max a 0 := by
  rw [h]
  simp

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.gradSq_energy_comparison_ae
#print axioms OpenObligations.Torus.Energy.hsNorm_le_of_severityAE
#print axioms OpenObligations.Torus.Energy.shortBound_of_severityAE_sharp
#print axioms OpenObligations.Torus.Energy.sharp_le_old
#print axioms OpenObligations.Torus.Energy.sharp_lt_old
#print axioms OpenObligations.Torus.Energy.sharp_of_zero
