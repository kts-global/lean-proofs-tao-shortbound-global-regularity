import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.E3.LerayCore

/-!
# K3 (Leray bounded on H^s), proved by REUSING the E3 pointwise Leray results (S448-R, prefix of R3 lines 1-93: `projC`, `projC_orth`, `projC_norm_le`).
The torus Leray symbol at an integer frequency `k` is `projC (k as a complex vector)`; the E3 facts are pointwise on complex 3-vectors, so the only bridge is `Fin 3 → ℂ ≃ EuclideanSpace ℂ (Fin 3)`.
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.Closed

def toE (v : Vec) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
def kC (k : Mode) : Vec := fun a => ((k a : ℤ) : ℂ)

lemma norm_sq_toE (x : Vec) : ‖toE x‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma norm_kC_sq (k : Mode) : ‖toE (kC k)‖ ^ 2 = modeSq k := by
  rw [norm_sq_toE]; simp [kC, modeSq]

lemma inner_kC (k : Mode) (w : Vec) : inner ℂ (toE (kC k)) (toE w) = ∑ i, ((k i : ℤ) : ℂ) * w i := by
  simp [toE, kC, PiLp.inner_apply, mul_comm]

lemma leray_toE (k : Mode) (hk : k ≠ 0) (w : Vec) :
    toE (leray k w) = S447NS.projC (toE (kC k)) (toE w) := by
  have hi := inner_kC k w
  have hn := norm_kC_sq k
  ext a
  unfold S447NS.projC
  rw [hi, hn]
  simp [leray, hk, toE, kC]

lemma leray_zero (w : Vec) : leray 0 w = 0 := by simp [leray]

lemma leray_norm_sq_le (k : Mode) (w : Vec) : ∑ a, ‖leray k w a‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk; rw [leray_zero]; simp; positivity
  · rw [← norm_sq_toE, ← norm_sq_toE, leray_toE k hk w]
    exact pow_le_pow_left₀ (norm_nonneg _) (S447NS.projC_norm_le _ _) 2

lemma leray_divfree (k : Mode) (w : Vec) : ∑ i, ((k i : ℤ) : ℂ) * leray k w i = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [leray_zero]
  · rw [← inner_kC, leray_toE k hk w]
    exact S447NS.projC_orth _ _

lemma coord_le (k : Mode) (w : Vec) (i : Fin 3) : ‖leray k w i‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 :=
  le_trans (Finset.single_le_sum (f := fun a => ‖leray k w a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ i))
    (leray_norm_sq_le k w)

theorem K3_leray_bounded_closed (s : ℝ) (u : Field) (hu : InHs s u) :
    InHs s (lerayField u) ∧ hsNormSq s (lerayField u) ≤ hsNormSq s u ∧ DivFree (lerayField u) := by
  have hsum : Summable fun k : Mode => ∑ a : Fin 3, weight s k ^ 2 * ‖u k a‖ ^ 2 :=
    summable_sum (fun a _ => hu a)
  have pt : ∀ (i : Fin 3) (k : Mode), weight s k ^ 2 * ‖lerayField u k i‖ ^ 2 ≤ ∑ a : Fin 3, weight s k ^ 2 * ‖u k a‖ ^ 2 := by
    intro i k
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (coord_le k (u k) i) (sq_nonneg _)
  have hs : ∀ i : Fin 3, InHsS s fun k => lerayField u k i := fun i =>
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => pt i k) hsum
  refine ⟨hs, ?_, fun k => leray_divfree k (u k)⟩
  unfold hsNormSq hsNormSqS
  have swap1 : ∑ i : Fin 3, ∑' k : Mode, weight s k ^ 2 * ‖lerayField u k i‖ ^ 2
      = ∑' k : Mode, ∑ i : Fin 3, weight s k ^ 2 * ‖lerayField u k i‖ ^ 2 := by
    exact (Summable.tsum_finsetSum (fun i _ => hs i)).symm
  have swap2 : ∑ i : Fin 3, ∑' k : Mode, weight s k ^ 2 * ‖u k i‖ ^ 2
      = ∑' k : Mode, ∑ i : Fin 3, weight s k ^ 2 * ‖u k i‖ ^ 2 := by
    exact (Summable.tsum_finsetSum (fun i _ => hu i)).symm
  rw [swap1, swap2]
  have hL : Summable fun k : Mode => ∑ i : Fin 3, weight s k ^ 2 * ‖lerayField u k i‖ ^ 2 :=
    summable_sum (fun i _ => hs i)
  have ptsum : ∀ k : Mode, ∑ i : Fin 3, weight s k ^ 2 * ‖lerayField u k i‖ ^ 2 ≤ ∑ i : Fin 3, weight s k ^ 2 * ‖u k i‖ ^ 2 := by
    intro k
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (leray_norm_sq_le k (u k)) (sq_nonneg _)
  exact Summable.tsum_le_tsum ptsum hL hsum


end OpenObligations.Torus.Closed
