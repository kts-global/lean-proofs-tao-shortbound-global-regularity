import E37P29_Whole_v4
import E37P29_Boundary_v1
import E37P29_Floor_v2

set_option autoImplicit false

open MeasureTheory Set
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open scoped BigOperators Real

namespace Jacobs.Geometry.Continuation

open E37P22

def PeriodicGradientControl : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → u₀ 0 = 0 → IsRealField u₀ →
    ∀ T : ℝ, 0 ≤ T → ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ u : ℝ → Field, MildSolution 2 ν t u₀ u → gradSq (u t) ≤ K

lemma gradSq_bddAbove {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {a : Field} {u : ℝ → Field} (hs : ∀ r, InHs r a)
    (hu : MildSolution 2 ν T a u) : ∃ K : ℝ, ∀ s ∈ Icc 0 T, gradSq (u s) ≤ K := by
  have hD : ∀ n, E35P3R.DiffN T n u := fun n => E35P3S.diffN_u ν T hν hT a hs u hu n
  have hreg : E35P3R.Reg T u := E35P3R.DiffN.reg T 0 (hD 0)
  have hgc : ContinuousOn (fun s => gradSq (u s)) (Icc 0 T) := by
    obtain ⟨C1, C10, hb1⟩ := reg_bnd hreg 1
    have e : ∀ s, gradSq (u s) = ∑' k, waveSq k * modeE (u s) k := fun s => rfl
    simp_rw [e]
    refine continuousOn_tsum (u := fun k => C1 * C1 * w4 k) (fun k => ?_) (summable_w4.mul_left _)
      (fun k s hs' => ?_)
    · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((hreg.2 k i).norm.pow 2))
    · have hE0 : 0 ≤ modeE (u s) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (E37P22.waveSq_nn k) hE0)]
      have h1 : modeE (u s) k ≤ Af (u s) k ^ 2 := by
        unfold modeE Af
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 1)),
          mul_nonneg (norm_nonneg (u s k 1)) (norm_nonneg (u s k 2)),
          mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 2))]
      have h2 := hb1 s hs' k
      rw [pow_one] at h2
      have h3 := pow_le_pow_left₀ (mul_nonneg (kap_nn k) (Af_nn _ _)) h2 2
      have h4 : w4 k ^ 2 ≤ w4 k := by
        rw [pow_two]
        exact mul_le_of_le_one_right (w4_nn k) (w4_le_one k)
      calc waveSq k * modeE (u s) k ≤ waveSq k * Af (u s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (E37P22.waveSq_nn k)
        _ = (kap k * Af (u s) k) ^ 2 := by rw [mul_pow, kap_sq]
        _ ≤ (C1 * w4 k) ^ 2 := h3
        _ = C1 * C1 * w4 k ^ 2 := by ring
        _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hgc).bddAbove
  exact ⟨K, fun s hs' => hK (mem_image_of_mem _ hs')⟩

theorem periodicGradientControl_iff : PeriodicGradientControl ↔ GlobalRegularityTorus := by
  constructor
  · intro hC ν hν u₀ hs hd hz hr
    obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν u₀ (hs 2) hd
    by_cases htop : Tstar = ⊤
    · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
    exfalso
    obtain ⟨K, hK⟩ := hC ν hν u₀ hs hd hz hr Tstar.toReal ENNReal.toReal_nonneg
    exact grad_unbounded hν hs hd hr hmax htop K fun t h0 ht =>
      hK t ⟨h0, ht.le⟩ u (hmax.mild t h0 ((ENNReal.ofReal_lt_iff_lt_toReal h0 htop).2 ht))
  · intro hG ν hν u₀ hs hd hz hr T hT
    obtain ⟨v, hv⟩ := hG ν hν u₀ hs hd hz hr
    obtain ⟨K, hK⟩ := gradSq_bddAbove hν hT hs (hv T hT)
    refine ⟨K, fun t ht u hu => ?_⟩
    have e : u t = v t := OpenObligations.Torus.Restart.K5_uniqueness 2 ν t (by norm_num) hν u₀ u v hu
      (hv t ht.1) t ⟨ht.1, le_rfl⟩
    rw [e]
    exact hK t ht

theorem statementB_of_gradientControl (h : PeriodicGradientControl) : Clay.NavierStokes.StatementB :=
  E35P4H.bind_discharged (periodicGradientControl_iff.1 h)

end Jacobs.Geometry.Continuation

#print axioms Jacobs.Geometry.Continuation.gradSq_bddAbove
#print axioms Jacobs.Geometry.Continuation.periodicGradientControl_iff
#print axioms Jacobs.Geometry.Continuation.statementB_of_gradientControl
