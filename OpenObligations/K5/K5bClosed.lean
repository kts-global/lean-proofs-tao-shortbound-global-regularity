import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.K5bMink
import OpenObligations.K4s.K4s

/-!
# K5(b) (S487): the √t bound for the Duhamel term, in the exact form of Core's `MildSolution.duhamel`.

`duhamelTerm ν t v k = ∫_0^t (a ↦ e^{-ν|2πk|²(t-τ)} (P (v(τ)·∇)v(τ))_{k,a}) dτ`, a `Vec`-valued interval integral, as in Core.
Statement: if every `v τ` (τ ∈ [0,T]) is divergence-free with `‖v τ‖²_{H^s} ≤ M²` (s > 3/2), then for t ∈ [0,T]:
`‖duhamelTerm ν t v‖²_{H^s} ≤ (C (t + √(t/ν)) M²)²`, `C = 2 √(C_K4 C_K5a)`.
No measurability or continuity of `v` is assumed: a non-integrable component integrates to 0 (Lean's convention), which only helps an upper bound.
Route: K5(a)+Leray (H^s → H^(s-1)), K4 smoothing with r = 1 (H^(s-1) → H^s, factor `1 + (ν(t-τ))⁻¹`), the pointwise bound
`g τ = c M² (1 + ν^(-1/2) (t-τ)^(-1/2))`, the finite integral Minkowski lemma, and a partial-sum argument for the infinite sum over modes.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral OpenObligations.Torus

namespace OpenObligations.Torus.K5.Closed

/-- Core's Duhamel integral term, as a function of the time-dependent field `v`. -/
noncomputable def duhamelTerm (ν t : ℝ) (v : ℝ → Field) : Field := fun k =>
  ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a) : Vec)

lemma hsNormSq_nn (s : ℝ) (u : Field) : 0 ≤ hsNormSq s u :=
  Finset.sum_nonneg fun a _ => tsum_nonneg fun k => by positivity

lemma sqrt_inv_mul (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    Real.sqrt ((ν * x)⁻¹) = ν ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), Real.mul_rpow hν.le hx.le,
    Real.rpow_neg hν.le, Real.rpow_neg hx.le, mul_inv]

lemma int_rpow_sub (t : ℝ) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(1 / 2 : ℝ)) = 2 * t ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  have e : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  rw [e, Real.zero_rpow (by norm_num)]
  ring

lemma ii_rpow_sub (t : ℝ) : IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t) (r := -(1 / 2 : ℝ)) (by norm_num))
  have := h.comp_sub_left t
  simpa using this.symm

/-- The pointwise H^s bound for the heat-smoothed, Leray-projected nonlinearity. -/
lemma pointwise_F (s ν : ℝ) (C4 CB : ℝ) (hν : 0 < ν) (hC4 : 0 < C4) (hCB : 0 < CB)
    (h4 : ∀ x > 0, ∀ u : Field, InHs (s - 1) u →
      InHs s (heat ν x u) ∧ hsNormSq s (heat ν x u) ≤ C4 * (1 + (ν * x)⁻¹) * hsNormSq (s - 1) u)
    (hB : ∀ u : Field, InHs s u → DivFree u →
      InHs (s - 1) (lerayField (nonlin u)) ∧ hsNormSq (s - 1) (lerayField (nonlin u)) ≤ CB * hsNormSq s u ^ 2)
    (v : Field) (M x : ℝ) (hx : 0 < x) (hv : InHs s v) (hd : DivFree v) (hM : hsNormSq s v ≤ M ^ 2) :
    InHs s (heat ν x (lerayField (nonlin v))) ∧
      hsNormSq s (heat ν x (lerayField (nonlin v))) ≤
        (Real.sqrt (C4 * CB) * M ^ 2 * (1 + ν ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  obtain ⟨hI, hN⟩ := hB v hv hd
  obtain ⟨hI4, hN4⟩ := h4 x hx _ hI
  refine ⟨hI4, ?_⟩
  have hn0 := hsNormSq_nn s v
  have h1 : hsNormSq (s - 1) (lerayField (nonlin v)) ≤ CB * (M ^ 2) ^ 2 :=
    hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 hM 2) hCB.le)
  have h2 : hsNormSq s (heat ν x (lerayField (nonlin v))) ≤ C4 * (1 + (ν * x)⁻¹) * (CB * (M ^ 2) ^ 2) :=
    hN4.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hr2 : Real.sqrt ((ν * x)⁻¹) ^ 2 = (ν * x)⁻¹ := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ C4 * CB * (M ^ 2) ^ 2 := by positivity
  have e : C4 * (1 + (ν * x)⁻¹) * (CB * (M ^ 2) ^ 2) = (C4 * CB * (M ^ 2) ^ 2) * (1 + Real.sqrt ((ν * x)⁻¹) ^ 2) := by
    rw [hr2]; ring
  have e2 : (Real.sqrt (C4 * CB) * M ^ 2 * (1 + Real.sqrt ((ν * x)⁻¹))) ^ 2
      = (C4 * CB * (M ^ 2) ^ 2) * (1 + Real.sqrt ((ν * x)⁻¹)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have key : C4 * (1 + (ν * x)⁻¹) * (CB * (M ^ 2) ^ 2) ≤ (Real.sqrt (C4 * CB) * M ^ 2 * (1 + Real.sqrt ((ν * x)⁻¹))) ^ 2 := by
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg ((ν * x)⁻¹)]) hp
  rw [sqrt_inv_mul ν x hν hx] at key
  exact h2.trans key

/-- K5(b): the √t bound for the Duhamel term. -/
theorem K5b_duhamel_bound (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ → Field) (T M : ℝ), 0 ≤ T → 0 ≤ M →
      (∀ τ ∈ Icc (0 : ℝ) T, InHs s (v τ) ∧ DivFree (v τ) ∧ hsNormSq s (v τ) ≤ M ^ 2) →
      ∀ t ∈ Icc (0 : ℝ) T, InHs s (duhamelTerm ν t v) ∧
        hsNormSq s (duhamelTerm ν t v) ≤ (C * (t + Real.sqrt (t / ν)) * M ^ 2) ^ 2 := by
  classical
  obtain ⟨CB, hCB, hB⟩ := K5a_leray_nonlin_closed s hs
  obtain ⟨C4, hC4, h4raw⟩ := K4s.K4_heat_smoothing_closed (s - 1) 1 ν zero_le_one hν
  have h4 : ∀ x > 0, ∀ u : Field, InHs (s - 1) u →
      InHs s (heat ν x u) ∧ hsNormSq s (heat ν x u) ≤ C4 * (1 + (ν * x)⁻¹) * hsNormSq (s - 1) u := by
    intro x hx u hu
    have := h4raw x hx u hu
    rw [sub_add_cancel, Real.rpow_one] at this
    exact this
  refine ⟨2 * Real.sqrt (C4 * CB), by positivity, fun v T M hT hM hv t ht => ?_⟩
  obtain ⟨ht0, htT⟩ := ht
  have hc0 : 0 ≤ Real.sqrt (C4 * CB) := Real.sqrt_nonneg _
  set c := Real.sqrt (C4 * CB) with hc
  let g : ℝ → ℝ := fun τ => c * M ^ 2 * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - τ) ^ (-(1 / 2 : ℝ)))
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun τ : ℝ => ν ^ (-(1 / 2 : ℝ)) * (t - τ) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (ii_rpow_sub t).const_mul _
  have hg_int : IntervalIntegrable g volume 0 t := (h1.add h2).const_mul (c * M ^ 2)
  have hgval : ∫ τ in (0 : ℝ)..t, g τ = c * M ^ 2 * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, int_rpow_sub t ht0]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    ring
  have hq : Real.sqrt (t / ν) = t ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow ht0 hν.le, div_eq_mul_inv, Real.rpow_neg hν.le]
  have hg0 : ∀ τ ∈ Ioo (0 : ℝ) t, 0 ≤ g τ := by
    intro τ hτ
    have : 0 ≤ t - τ := by linarith [hτ.2]
    exact mul_nonneg (mul_nonneg hc0 (sq_nonneg M))
      (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg this _)))
  let F : ℝ → Mode → Vec := fun τ k a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a
  have hpoint : ∀ τ ∈ Ioo (0 : ℝ) t, InHs s (F τ) ∧ hsNormSq s (F τ) ≤ g τ ^ 2 := by
    intro τ hτ
    have hmem : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.le.trans htT⟩
    obtain ⟨hvI, hvD, hvM⟩ := hv τ hmem
    exact pointwise_F s ν C4 CB hν hC4 hCB h4 hB (v τ) M (t - τ) (by linarith [hτ.2]) hvI hvD hvM
  have hbound_all : ∀ Fk : Finset Mode, ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2
      ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
    intro Fk
    let Fk' := Fk.filter (fun k => IntervalIntegrable (fun τ => ((fun a => F τ k a : Vec))) volume 0 t)
    have hmink := minkowski_fin (Fk' ×ˢ (Finset.univ : Finset (Fin 3))) (fun p => weight s p.1)
      (fun p τ => F τ p.1 p.2) t ht0
      (fun p hp => by
        have hvec := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) p.2
        have this : IntervalIntegrable (fun τ => L (fun a => F τ p.1 a)) volume 0 t :=
          ⟨L.integrable_comp hvec.1, L.integrable_comp hvec.2⟩
        simpa [L] using this)
      g hg_int
      (fun τ hτ => by
        have hFI := (hpoint τ hτ).1
        calc ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖F τ p.1 p.2‖ ^ 2
            = ∑ a : Fin 3, ∑ k ∈ Fk', weight s k ^ 2 * ‖F τ k a‖ ^ 2 := by
              rw [Finset.sum_product, Finset.sum_comm]
          _ ≤ ∑ a : Fin 3, ∑' k, weight s k ^ 2 * ‖F τ k a‖ ^ 2 :=
              Finset.sum_le_sum fun a _ => Summable.sum_le_tsum Fk' (fun k _ => by positivity) (hFI a)
          _ = hsNormSq s (F τ) := rfl
          _ ≤ g τ ^ 2 := (hpoint τ hτ).2)
      hg0
    calc ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2
        = ∑ k ∈ Fk', ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hk' => ?_)
          have hni : ¬ IntervalIntegrable (fun τ => ((fun a => F τ k a : Vec))) volume 0 t := fun h =>
            hk' (Finset.mem_filter.mpr ⟨hk, h⟩)
          have hz : duhamelTerm ν t v k = 0 := intervalIntegral.integral_undef hni
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hz]; simp
      _ = ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖∫ τ in (0 : ℝ)..t, F τ p.1 p.2‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ => ?_
          have hvec := (Finset.mem_filter.mp hk).2
          have hcomm := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).intervalIntegral_comp_comm hvec
          have : duhamelTerm ν t v k a = ∫ τ in (0 : ℝ)..t, F τ k a := by
            show (∫ τ in (0 : ℝ)..t, ((fun a => F τ k a : Vec))) a = _
            simpa using hcomm.symm
          rw [this]
      _ ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := hmink
  have hD0 : ∀ k a, 0 ≤ weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2 := fun k a => by positivity
  have hsumm : ∀ a, Summable fun k => weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2 := fun a =>
    summable_of_sum_le (fun k => hD0 k a) (c := (∫ τ in (0 : ℝ)..t, g τ) ^ 2) fun Fk =>
      (Finset.sum_le_sum (fun k _ => Finset.single_le_sum (f := fun a => weight s k ^ 2 * ‖duhamelTerm ν t v k a‖ ^ 2)
        (fun a' _ => hD0 k a') (Finset.mem_univ a))).trans (hbound_all Fk)
  refine ⟨hsumm, ?_⟩
  have hnorm : hsNormSq s (duhamelTerm ν t v) ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
    unfold hsNormSq hsNormSqS
    rw [← Summable.tsum_finsetSum (fun a _ => hsumm a)]
    exact Summable.tsum_le_of_sum_le (summable_sum fun a _ => hsumm a) hbound_all
  refine hnorm.trans ?_
  rw [hgval, hq]
  have hB0 : 0 ≤ c * M ^ 2 * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
    have : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg ht0 _)
    positivity
  have hle : c * M ^ 2 * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) ≤
      2 * c * (t + t ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ))) * M ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hc0 (sq_nonneg M)) ht0, mul_comm (ν ^ (-(1 / 2 : ℝ))) (t ^ (1 / 2 : ℝ))]
  exact pow_le_pow_left₀ hB0 hle 2

#print axioms K5b_duhamel_bound

end OpenObligations.Torus.K5.Closed
