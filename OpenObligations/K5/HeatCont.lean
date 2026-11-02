import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity

/-!
# Heat-semigroup continuity in `H^s` (S498, Stream A; part of K5c, the time-continuity leaf of local existence).

* `heat_contract`: `‖heat ν t f‖_{H^s} ≤ ‖f‖_{H^s}` for `t ≥ 0`.
* `heat_strong_cont`: `‖heat ν h f - f‖_{H^s} → 0` as `h → 0⁺` (dominated convergence on the mode sum).
* `heat_increment`: for `0 ≤ a ≤ b`, `‖heat ν b f - heat ν a f‖² ≤ ‖heat ν (b-a) f - f‖²`, uniformly in `a` (semigroup property and contraction).
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (modeSq_nn weight_nn)

namespace OpenObligations.Torus.HeatCont

lemma waveSq_nn (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq; have := modeSq_nn k; positivity

lemma hm_pos (ν t : ℝ) (k : Mode) : 0 < heatMult ν t k := Real.exp_pos _

lemma hm_le_one (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Mode) : heatMult ν t k ≤ 1 := by
  unfold heatMult
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg hν.le (waveSq_nn k)) ht))

lemma heatMult_add (ν a b : ℝ) (k : Mode) : heatMult ν a k * heatMult ν b k = heatMult ν (a + b) k := by
  unfold heatMult; rw [← Real.exp_add]; congr 1; ring

lemma norm_heat (ν t : ℝ) (f : Field) (k : Mode) (i : Fin 3) : ‖heat ν t f k i‖ = heatMult ν t k * ‖f k i‖ := by
  simp only [heat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_pos ν t k).le]

lemma heat_sub_apply (ν h : ℝ) (f : Field) (k : Mode) (i : Fin 3) :
    (heat ν h f - f) k i = (((heatMult ν h k - 1 : ℝ)) : ℂ) * f k i := by
  simp [heat, Pi.sub_apply, sub_mul]

lemma norm_heat_sub (ν h : ℝ) (f : Field) (k : Mode) (i : Fin 3) :
    ‖(heat ν h f - f) k i‖ = |heatMult ν h k - 1| * ‖f k i‖ := by
  rw [heat_sub_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem heat_contract (s ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (f : Field) (hf : InHs s f) :
    InHs s (heat ν t f) ∧ hsNormSq s (heat ν t f) ≤ hsNormSq s f := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have key : ∀ i k, weight s k ^ 2 * ‖heat ν t f k i‖ ^ 2 ≤ weight s k ^ 2 * ‖f k i‖ ^ 2 := by
    intro i k
    rw [norm_heat]
    have h0 := hm_pos ν t k
    have h1 := hm_le_one ν t hν ht k
    have hn := norm_nonneg (f k i)
    have : (heatMult ν t k * ‖f k i‖) ^ 2 ≤ ‖f k i‖ ^ 2 := by
      nlinarith [mul_nonneg h0.le hn, mul_le_mul_of_nonneg_right h1 hn]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have hs : ∀ i, Summable fun k => weight s k ^ 2 * ‖heat ν t f k i‖ ^ 2 := fun i =>
    Summable.of_nonneg_of_le (fun k => by positivity) (key i) (hf' i)
  refine ⟨hs, ?_⟩
  unfold hsNormSq hsNormSqS
  exact Finset.sum_le_sum fun i _ => (hs i).tsum_le_tsum (key i) (hf' i)

theorem heat_strong_cont (s ν : ℝ) (hν : 0 < ν) (f : Field) (hf : InHs s f) :
    Tendsto (fun h => hsNormSq s (heat ν h f - f)) (𝓝[>] 0) (𝓝 0) := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hcomp : ∀ i : Fin 3, Tendsto (fun h : ℝ => ∑' k, weight s k ^ 2 * ‖(heat ν h f - f) k i‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun (h : ℝ) (k : Mode) => weight s k ^ 2 * ‖(heat ν h f - f) k i‖ ^ 2) (g := fun _ => (0 : ℝ))
      (bound := fun k => weight s k ^ 2 * ‖f k i‖ ^ 2) (hf' i) ?_ ?_
    · simpa using hdom
    · intro k
      have hlim : Tendsto (fun h : ℝ => heatMult ν h k) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun h : ℝ => heatMult ν h k := by unfold heatMult; fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [heatMult] using this
      have hG : Continuous fun y : ℝ => weight s k ^ 2 * ‖((y : ℂ) - 1) * f k i‖ ^ 2 := by fun_prop
      have hT := (hG.tendsto 1).comp hlim
      have e : (fun h : ℝ => weight s k ^ 2 * ‖(heat ν h f - f) k i‖ ^ 2) =
          (fun y : ℝ => weight s k ^ 2 * ‖((y : ℂ) - 1) * f k i‖ ^ 2) ∘ (fun h : ℝ => heatMult ν h k) := by
        funext h
        simp only [Function.comp, heat, Pi.sub_apply, sub_mul, one_mul]
      rw [e]
      simpa using hT
    · filter_upwards [self_mem_nhdsWithin] with h hh k
      have hh' : 0 < h := hh
      rw [Real.norm_of_nonneg (by positivity), norm_heat_sub]
      have h0 := hm_pos ν h k
      have h1 := hm_le_one ν h hν hh'.le k
      have habs : |heatMult ν h k - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hn := norm_nonneg (f k i)
      have : (|heatMult ν h k - 1| * ‖f k i‖) ^ 2 ≤ ‖f k i‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right habs hn
        nlinarith [mul_nonneg (abs_nonneg (heatMult ν h k - 1)) hn]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have := tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun i _ => hcomp i)
  simpa [hsNormSq, hsNormSqS] using this

theorem heat_increment (s ν a b : ℝ) (hν : 0 < ν) (ha : 0 ≤ a) (hab : a ≤ b) (f : Field) (hf : InHs s f) :
    hsNormSq s (heat ν b f - heat ν a f) ≤ hsNormSq s (heat ν (b - a) f - f) := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hI : InHs s (heat ν (b - a) f - f) := inHs_sub (heat_contract s ν (b - a) hν (by linarith) f hf).1 hf
  have hD : InHs s (heat ν b f - heat ν a f) :=
    inHs_sub (heat_contract s ν b hν (by linarith) f hf).1 (heat_contract s ν a hν ha f hf).1
  have hI' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(heat ν (b - a) f - f) k i‖ ^ 2 := hI
  have hD' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(heat ν b f - heat ν a f) k i‖ ^ 2 := hD
  have key : ∀ i k, weight s k ^ 2 * ‖(heat ν b f - heat ν a f) k i‖ ^ 2 ≤ weight s k ^ 2 * ‖(heat ν (b - a) f - f) k i‖ ^ 2 := by
    intro i k
    have hadd := heatMult_add ν a (b - a) k
    rw [show a + (b - a) = b by ring] at hadd
    have e1 : (heat ν b f - heat ν a f) k i = (((heatMult ν a k * (heatMult ν (b - a) k - 1) : ℝ)) : ℂ) * f k i := by
      simp only [Pi.sub_apply, heat]
      rw [← hadd]; push_cast; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hm_pos ν a k), norm_heat_sub]
    have h1 := hm_le_one ν a hν ha k
    have hn := norm_nonneg (f k i)
    have hle : heatMult ν a k * |heatMult ν (b - a) k - 1| * ‖f k i‖ ≤ |heatMult ν (b - a) k - 1| * ‖f k i‖ := by
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg (heatMult ν (b - a) k - 1)) h1) hn
      linarith
    have h0 : 0 ≤ heatMult ν a k * |heatMult ν (b - a) k - 1| * ‖f k i‖ :=
      mul_nonneg (mul_nonneg (hm_pos ν a k).le (abs_nonneg _)) hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _)
  unfold hsNormSq hsNormSqS
  exact Finset.sum_le_sum fun i _ => (hD' i).tsum_le_tsum (key i) (hI' i)

#print axioms heat_contract
#print axioms heat_strong_cont
#print axioms heat_increment

end OpenObligations.Torus.HeatCont
