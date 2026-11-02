import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Uniq
import OpenObligations.K5.K5c
import OpenObligations.K5.Picard1
import OpenObligations.K5.Picard3

/-!
# Explicit monotone existence time and uniform local existence (S499, Stream A; the K7 / blow-up blocker).

`tauOf K ν R = min 1 (1 / (4 K (1 + ν^(-1/2)) R)^2)` satisfies the Picard smallness condition `K (τ + √(τ/ν)) R ≤ 1/4` and is antitone in `R`.
`uniform_local_existence`: one antitone positive `τ` such that EVERY `u₀ ∈ H^s` with `hsNorm s u₀ ≤ r` has a mild solution on `[0, τ r]`
(Core's `K5_local_existence` only gives a time depending on the norm through `choose`; this one is explicit and monotone, which is what the blow-up criterion needs).
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Picard (Phi Cont Ball)

namespace OpenObligations.Torus.Tau

noncomputable def cst (ν : ℝ) : ℝ := 1 + ν ^ (-(1 / 2 : ℝ))

noncomputable def tauOf (K ν R : ℝ) : ℝ := min 1 (1 / (4 * K * cst ν * R) ^ 2)

lemma cst_pos (ν : ℝ) (hν : 0 < ν) : 0 < cst ν := by
  unfold cst; have := Real.rpow_pos_of_pos hν (-(1 / 2 : ℝ)); linarith

lemma tauOf_pos (K ν R : ℝ) (hK : 0 < K) (hν : 0 < ν) (hR : 0 < R) : 0 < tauOf K ν R := by
  have := cst_pos ν hν
  unfold tauOf
  exact lt_min one_pos (by positivity)

lemma tauOf_le_one (K ν R : ℝ) : tauOf K ν R ≤ 1 := min_le_left _ _

lemma tauOf_antitone (K ν : ℝ) (hK : 0 < K) (hν : 0 < ν) {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') :
    tauOf K ν R' ≤ tauOf K ν R := by
  have hc := cst_pos ν hν
  unfold tauOf
  refine min_le_min le_rfl ?_
  have hpos : 0 < 4 * K * cst ν * R := by positivity
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine pow_le_pow_left₀ hpos.le ?_ 2
  exact mul_le_mul_of_nonneg_left hRR' (by positivity)

/-- The explicit time satisfies the Picard smallness condition. -/
theorem tauOf_small (K ν R : ℝ) (hK : 0 < K) (hν : 0 < ν) (hR : 0 < R) :
    K * (tauOf K ν R + Real.sqrt (tauOf K ν R / ν)) * R ≤ 1 / 4 := by
  have hc := cst_pos ν hν
  have hT0 := tauOf_pos K ν R hK hν hR
  have hT1 := tauOf_le_one K ν R
  have hw : 0 < ν ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hν _
  have h2 : tauOf K ν R ≤ 1 / (4 * K * cst ν * R) ^ 2 := min_le_right _ _
  have hden : 0 < 4 * K * cst ν * R := by positivity
  have hsq : Real.sqrt (tauOf K ν R) ≤ 1 / (4 * K * cst ν * R) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [one_div_pow]; exact h2⟩
  have hs0 := Real.sqrt_nonneg (tauOf K ν R)
  have hs1 : Real.sqrt (tauOf K ν R) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hT1
  have hTs : tauOf K ν R ≤ Real.sqrt (tauOf K ν R) := by
    nlinarith [Real.sq_sqrt hT0.le]
  have hq : Real.sqrt (tauOf K ν R / ν) = Real.sqrt (tauOf K ν R) * ν ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hT0.le hν.le, div_eq_mul_inv, Real.rpow_neg hν.le]
  have h3 : tauOf K ν R + Real.sqrt (tauOf K ν R / ν) ≤ Real.sqrt (tauOf K ν R) * cst ν := by
    rw [hq]; unfold cst; nlinarith
  have h4 : K * (tauOf K ν R + Real.sqrt (tauOf K ν R / ν)) * R ≤ K * (Real.sqrt (tauOf K ν R) * cst ν) * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK.le) hR.le
  have h5 : K * (Real.sqrt (tauOf K ν R) * cst ν) * R = (K * cst ν * R) * Real.sqrt (tauOf K ν R) := by ring
  have h6 : (K * cst ν * R) * Real.sqrt (tauOf K ν R) ≤ (K * cst ν * R) * (1 / (4 * K * cst ν * R)) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h7 : (K * cst ν * R) * (1 / (4 * K * cst ν * R)) = 1 / 4 := by field_simp
  linarith

/-- UNIFORM local existence: one antitone positive time for all data of norm at most `r`. -/
theorem uniform_local_existence (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ τ : ℝ → ℝ, (∀ r, 0 < τ r) ∧ (∀ r r', 0 ≤ r → r ≤ r' → τ r' ≤ τ r) ∧
      ∀ u₀ : Field, InHs s u₀ → ∀ r : ℝ, hsNorm s u₀ ≤ r → ∃ u, MildSolution s ν (τ r) u₀ u := by
  obtain ⟨K, hK, hFP⟩ := Picard3.picard_fixed s ν hs hν
  refine ⟨fun r => tauOf K ν (2 * |r| + 1), fun r => tauOf_pos K ν _ hK hν (by positivity), ?_, ?_⟩
  · intro r r' hr hrr'
    refine tauOf_antitone K ν hK hν (by positivity) ?_
    rw [abs_of_nonneg hr, abs_of_nonneg (hr.trans hrr')]; linarith
  · intro u₀ h0 r hr
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
    have hT0 : 0 ≤ tauOf K ν (2 * |r| + 1) := (tauOf_pos K ν _ hK hν (by positivity)).le
    have hR0 : 0 ≤ 2 * |r| + 1 := by positivity
    have hQ : hsNormSq s u₀ ≤ r ^ 2 := by
      have hn := hsNormSq_nn s u₀
      have : Real.sqrt (hsNormSq s u₀) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
      rwa [Real.sq_sqrt hn] at this
    have hu0 : hsNormSq s u₀ ≤ (2 * |r| + 1) ^ 2 / 4 := by
      rw [abs_of_nonneg hr0]; nlinarith
    have hsm := tauOf_small K ν (2 * |r| + 1) hK hν (by positivity)
    obtain ⟨u, hBu, hfix⟩ := hFP _ (2 * |r| + 1) u₀ hT0 hR0 h0 hu0 hsm
    refine ⟨u, ?_, hBu.1.1, hBu.1.2, fun t ht k => ?_⟩
    · have h0t := hfix 0 ⟨le_rfl, hT0⟩
      have e1 : heat ν 0 u₀ = u₀ := by funext k a; simp [heat, heatMult]
      have e2 : OpenObligations.Torus.Uniq.duhamelOf ν 0 (OpenObligations.Torus.K5c.Gf u) = 0 := by
        funext k; simp [OpenObligations.Torus.Uniq.duhamelOf]
      rw [h0t]
      show heat ν 0 u₀ - OpenObligations.Torus.Uniq.duhamelOf ν 0 (OpenObligations.Torus.K5c.Gf u) = u₀
      rw [e1, e2, sub_zero]
    · exact congrFun (hfix t ht) k

#print axioms tauOf_small
#print axioms uniform_local_existence

end OpenObligations.Torus.Tau
