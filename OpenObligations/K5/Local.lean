import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Uniq
import OpenObligations.K5.Restart
import OpenObligations.K5.Picard1
import OpenObligations.K5.Picard3

/-!
# Core's `K5_local_existence` (S498, Stream A).

The statement text is Core's (checked mechanically at deposit). `τ r` is the `δ` of `Restart.small_delta` for the constant `2K` and radius `R = 2|r| + 1`, so that `K (τ r + √(τ r/ν)) R ≤ 1/4`;
for `u₀ ∈ H^s` with `r = hsNorm s u₀` one has `hsNormSq s u₀ = r² ≤ R²/4`, and `Picard3.picard_fixed` gives a path in the ball with `u = Phi u`, which is exactly Core's `MildSolution`.
The divergence-free hypothesis is not used.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Picard (Phi Cont Ball)

namespace OpenObligations.Torus.Local

theorem K5_local_existence (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ τ : ℝ → ℝ, (∀ r, 0 < τ r) ∧ ∀ u₀ : Field, InHs s u₀ → DivFree u₀ →
      ∃ u, MildSolution s ν (τ (hsNorm s u₀)) u₀ u := by
  obtain ⟨K, hK, hFP⟩ := Picard3.picard_fixed s ν hs hν
  have hsd : ∀ r : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) δ, (2 * K) * (x + Real.sqrt (x / ν)) * (2 * |r| + 1) ≤ 1 / 2 :=
    fun r => Restart.small_delta (2 * K) (2 * |r| + 1) ν (by positivity) (by positivity) hν
  choose τ hτ0 hτ using hsd
  refine ⟨τ, hτ0, fun u₀ h0 _ => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = hsNorm s u₀ := ⟨_, rfl⟩
  rw [← hr]
  have hT0 : 0 ≤ τ r := (hτ0 r).le
  have hR0 : 0 ≤ 2 * |r| + 1 := by positivity
  have hQ : hsNormSq s u₀ = r ^ 2 := by
    rw [hr]; unfold hsNorm; rw [Real.sq_sqrt (hsNormSq_nn s u₀)]
  have hu0 : hsNormSq s u₀ ≤ (2 * |r| + 1) ^ 2 / 4 := by
    rw [hQ]
    have : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    nlinarith [abs_nonneg r]
  have hsm : K * (τ r + Real.sqrt (τ r / ν)) * (2 * |r| + 1) ≤ 1 / 4 := by
    have := hτ r (τ r) ⟨hT0, le_rfl⟩
    linarith
  obtain ⟨u, hBu, hfix⟩ := hFP (τ r) (2 * |r| + 1) u₀ hT0 hR0 h0 hu0 hsm
  refine ⟨u, ?_, hBu.1.1, hBu.1.2, fun t ht k => ?_⟩
  · have h0t := hfix 0 ⟨le_rfl, hT0⟩
    have e1 : heat ν 0 u₀ = u₀ := by
      funext k a; simp [heat, heatMult]
    have e2 : OpenObligations.Torus.Uniq.duhamelOf ν 0 (OpenObligations.Torus.K5c.Gf u) = 0 := by
      funext k; simp [OpenObligations.Torus.Uniq.duhamelOf]
    rw [h0t]
    show heat ν 0 u₀ - OpenObligations.Torus.Uniq.duhamelOf ν 0 (OpenObligations.Torus.K5c.Gf u) = u₀
    rw [e1, e2, sub_zero]
  · exact congrFun (hfix t ht) k

#print axioms K5_local_existence

end OpenObligations.Torus.Local
