import E37_WhatSurvives
import E37P4_Core_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def AccumulatedExcessBound : Prop :=
  ∃ C : ℝ → ℝ, Monotone C ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      (∫ t in (0 : ℝ)..T, stretching (u t)) ≤ (∫ t in (0 : ℝ)..T, lapSq (u t)) + C (hsNorm 1 u₀)

def PositiveExcessBound : Prop :=
  ∃ C : ℝ → ℝ, Monotone C ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      (∫ t in (0 : ℝ)..T, max (stretching (u t) - lapSq (u t)) 0) ≤ C (hsNorm 1 u₀)

def QuadraticGrowth : Prop :=
  ∃ c : ℝ → ℝ, Monotone c ∧ (∀ a, 0 ≤ c a) ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      ∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun s => gradSq (u s)) t ∧
        deriv (fun s => gradSq (u s)) t ≤ c (hsNorm 1 u₀) * gradSq (u t) ^ 2

lemma shortBound_data {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u) :
    hsNorm 1 (u T) = Real.sqrt (hsNormSq 0 (u T) + gradSq (u T) / (4 * π ^ 2)) ∧
    hsNorm 1 u₀ = Real.sqrt (hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2)) ∧
    0 ≤ hsNormSq 0 (u T) ∧ hsNormSq 0 (u T) ≤ hsNormSq 0 u₀ ∧
    gradSq (u T) + 2 * 1 * ∫ t in (0 : ℝ)..T, lapSq (u t) = gradSq u₀ + 2 * ∫ t in (0 : ℝ)..T, stretching (u t) ∧
    (∫ t in (0 : ℝ)..T, gradSq (u t)) ≤ hsNormSq 0 u₀ / 2 := by
  have hin : ∀ s : ℝ, s ≤ 2 → InHs s (u T) := fun s hs2 =>
    OpenObligations.Torus.Smooth.inHs_mono hs2 (hu.inHs T ⟨hT, le_rfl⟩)
  have hn1 : ∀ f : Field, hsNorm 1 f = Real.sqrt (hsNormSq 1 f) := fun f => rfl
  obtain ⟨-, -, hbal⟩ := gradient_balance hT one_pos hu hd hr
  obtain ⟨-, hen⟩ := energy_identity hT one_pos hu hd hr
  have hI : 0 ≤ ∫ t in (0 : ℝ)..T, gradSq (u t) :=
    intervalIntegral.integral_nonneg hT fun τ _ => gradSq_nn _
  have hE : 0 ≤ hsNormSq 0 (u T) := hsNormSq_nn 0 _
  refine ⟨?_, ?_, hE, by linarith, hbal, by linarith⟩
  · rw [hn1, (h1_split (hin 1 (by norm_num)) (hin 0 (by norm_num))).2]
  · rw [hn1, (h1_split (hs 1) (hs 0)).2]

theorem shortBound_of_excess : AccumulatedExcessBound → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨C, hCm, hC⟩
  refine ⟨fun a => Real.sqrt (max a 0 ^ 2 + max (C a) 0 / (2 * π ^ 2)), E37P4.gf_monotone hCm, ?_⟩
  intro u₀ hs hd hr T hT hT1 u hu
  obtain ⟨hL, hR, -, hET, hbal, -⟩ := shortBound_data hs hd hr hT.le hu
  have hexc := hC u₀ hs hd hr T hT hT1 u hu
  have key := E37P4.norm_le_of_form1 (hsNormSq_nn 0 u₀) (gradSq_nn u₀) hET hbal hexc
  have hnn : 0 ≤ hsNorm 1 u₀ := by rw [hR]; exact Real.sqrt_nonneg _
  rw [← hR] at key
  show hsNorm 1 (u T) ≤ Real.sqrt (max (hsNorm 1 u₀) 0 ^ 2 + max (C (hsNorm 1 u₀)) 0 / (2 * π ^ 2))
  rw [max_eq_left hnn, hL]
  exact key

theorem excess_of_shortBound : OpenObligations.Torus.Tao.ShortBound → AccumulatedExcessBound := by
  rintro ⟨G, hGm, hG⟩
  refine ⟨fun a => 2 * π ^ 2 * max (G a) 0 ^ 2, E37P4.c_monotone hGm, ?_⟩
  intro u₀ hs hd hr T hT hT1 u hu
  obtain ⟨hL, -, hE, -, hbal, -⟩ := shortBound_data hs hd hr hT.le hu
  have h := hG u₀ hs hd hr T hT hT1 u hu
  rw [hL] at h
  exact E37P4.form1_of_norm_le hE (gradSq_nn u₀) hbal (h.trans (le_max_left _ _))

theorem shortBound_iff_excess : OpenObligations.Torus.Tao.ShortBound ↔ AccumulatedExcessBound :=
  ⟨excess_of_shortBound, shortBound_of_excess⟩

private lemma max_zero_eq' (x : ℝ) : max x 0 = (|x| + x) / 2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

lemma form2_endpoint {ν t C : ℝ} {H S : ℝ → ℝ} (ht0 : 0 ≤ t)
    (hH : IntervalIntegrable H volume 0 t) (hS : IntervalIntegrable S volume 0 t)
    (h : (∫ s in (0 : ℝ)..t, max (S s - ν * H s) 0) ≤ C) :
    (∫ s in (0 : ℝ)..t, S s) ≤ ν * (∫ s in (0 : ℝ)..t, H s) + C := by
  have hD : IntervalIntegrable (fun s => S s - ν * H s) volume 0 t := hS.sub (hH.const_mul ν)
  have hP : IntervalIntegrable (fun s => max (S s - ν * H s) 0) volume 0 t := by
    have e : (fun s => max (S s - ν * H s) 0) = fun s => (|S s - ν * H s| + (S s - ν * H s)) / 2 :=
      funext fun s => max_zero_eq' _
    rw [e]
    exact (hD.abs.add hD).div_const 2
  have h1 : (∫ s in (0 : ℝ)..t, (S s - ν * H s)) ≤ ∫ s in (0 : ℝ)..t, max (S s - ν * H s) 0 :=
    intervalIntegral.integral_mono_on ht0 hD hP fun s _ => le_max_left _ _
  have h2 : (∫ s in (0 : ℝ)..t, (S s - ν * H s)) = (∫ s in (0 : ℝ)..t, S s) - ν * ∫ s in (0 : ℝ)..t, H s := by
    rw [intervalIntegral.integral_sub hS (hH.const_mul ν), intervalIntegral.integral_const_mul]
  linarith

theorem excess_of_positive : PositiveExcessBound → AccumulatedExcessBound := by
  rintro ⟨C, hCm, hC⟩
  refine ⟨C, hCm, ?_⟩
  intro u₀ hs hd hr T hT hT1 u hu
  obtain ⟨hH, hS, -⟩ := gradient_balance hT.le one_pos hu hd hr
  have h : (∫ s in (0 : ℝ)..T, max (stretching (u s) - 1 * lapSq (u s)) 0) ≤ C (hsNorm 1 u₀) := by
    simp only [one_mul]
    exact hC u₀ hs hd hr T hT hT1 u hu
  have := form2_endpoint (ν := 1) hT.le hH hS h
  rw [one_mul] at this
  exact this

theorem shortBound_of_positive : PositiveExcessBound → OpenObligations.Torus.Tao.ShortBound :=
  fun h => shortBound_of_excess (excess_of_positive h)

theorem shortBound_of_quadratic : QuadraticGrowth → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2 / 2)), ?_, ?_⟩
  · intro a b hab
    apply Real.sqrt_le_sqrt
    have h1 : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
    have h2 : c a * max a 0 ^ 2 ≤ c b * max b 0 ^ 2 := mul_le_mul (hcm hab) h1 (by positivity) (hc0 b)
    have h3 : Real.exp (c a * max a 0 ^ 2 / 2) ≤ Real.exp (c b * max b 0 ^ 2 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 := mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
    linarith
  · intro u₀ hs hd hr T hT hT1 u hu
    obtain ⟨hL, hR, hE, hET, -, hIle⟩ := shortBound_data hs hd hr hT.le hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hmain : gradSq (u T) ≤ gradSq (u 0) * Real.exp (c (hsNorm 1 u₀) * (hsNormSq 0 u₀ / 2)) :=
      E37P4.quad_gronwall (G := fun t => gradSq (u t)) (c := c (hsNorm 1 u₀)) (K := hsNormSq 0 u₀ / 2)
        hT.le (hc0 _) (gradSq_nn _) (gradSq_cont hu) (fun t ht => (hq' t ht).1) (fun t ht => (hq' t ht).2) hIle
    rw [hu.initial] at hmain
    have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
    have hnn : 0 ≤ hsNorm 1 u₀ := by rw [hR]; exact Real.sqrt_nonneg _
    have hA2 : hsNorm 1 u₀ ^ 2 = hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2) := by
      rw [hR, Real.sq_sqrt (add_nonneg (hsNormSq_nn 0 u₀) (div_nonneg (gradSq_nn u₀) hp.le))]
    have hG0nn : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn u₀) hp.le
    have hE0le : hsNormSq 0 u₀ ≤ hsNorm 1 u₀ ^ 2 := by linarith
    have hG0le : gradSq u₀ / (4 * π ^ 2) ≤ hsNorm 1 u₀ ^ 2 := by have := hsNormSq_nn 0 u₀; linarith
    have hexp : Real.exp (c (hsNorm 1 u₀) * (hsNormSq 0 u₀ / 2)) ≤ Real.exp (c (hsNorm 1 u₀) * hsNorm 1 u₀ ^ 2 / 2) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hE0le (hc0 (hsNorm 1 u₀))
      linarith
    have h1 : gradSq (u T) / (4 * π ^ 2) ≤ (gradSq u₀ / (4 * π ^ 2)) * Real.exp (c (hsNorm 1 u₀) * (hsNormSq 0 u₀ / 2)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmain hp.le
    have h2 := mul_le_mul hG0le hexp (Real.exp_pos _).le (sq_nonneg _)
    show hsNorm 1 (u T) ≤ Real.sqrt (max (hsNorm 1 u₀) 0 ^ 2 + max (hsNorm 1 u₀) 0 ^ 2 *
      Real.exp (c (hsNorm 1 u₀) * max (hsNorm 1 u₀) 0 ^ 2 / 2))
    rw [max_eq_left hnn, hL]
    apply Real.sqrt_le_sqrt
    linarith

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.shortBound_data
#print axioms OpenObligations.Torus.Energy.shortBound_of_excess
#print axioms OpenObligations.Torus.Energy.excess_of_shortBound
#print axioms OpenObligations.Torus.Energy.shortBound_iff_excess
#print axioms OpenObligations.Torus.Energy.form2_endpoint
#print axioms OpenObligations.Torus.Energy.excess_of_positive
#print axioms OpenObligations.Torus.Energy.shortBound_of_positive
#print axioms OpenObligations.Torus.Energy.shortBound_of_quadratic
set_option pp.fullNames true in
#print OpenObligations.Torus.Tao.ShortBound
