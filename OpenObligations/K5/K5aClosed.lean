import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2d
import OpenObligations.Closed.K3

/-!
# K5(a) CLOSED (S487): the bilinear estimate for the Duhamel nonlinearity on divergence-free fields.

Route: the divergence-free bridge turns Core's non-conservative `nonlin` into the conservative form
`nonlin u k a = 2πi Σ_i k_i · conv (u_·i) (u_·a) k` (K2's summability supplies the tsum swap); `|k_i| ≤ ⟨k⟩` and
`weight (s-1) k · ⟨k⟩ = weight s k` move one derivative; K2's algebra bound closes each of the nine component pairs;
`(x+y+z)² ≤ 3(x²+y²+z²)` and a finite sum over `Fin 3` finish. The statements are the ones in K5a.lean.
Nothing here is Mathlib-reals-free: this is a U3 result (S482 matrix), not a U2 result.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Real
open Set OpenObligations.Torus

namespace OpenObligations.Torus.K5.Closed

lemma nonlin_term' (u : Field) (hu : DivFree u) (k j : Mode) (a : Fin 3) :
    (∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * u (k - j) a = (∑ i, ((k i : ℤ) : ℂ) * u j i) * u (k - j) a := by
  congr 1
  have h := hu j
  have e : ∀ i, u j i * (((k - j) i : ℤ) : ℂ) = ((k i : ℤ) : ℂ) * u j i - ((j i : ℤ) : ℂ) * u j i := by
    intro i; simp [Pi.sub_apply]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, h, sub_zero]

lemma modeSq_nn (k : Mode) : 0 ≤ modeSq k := by
  unfold modeSq; exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma weight_nn (s : ℝ) (k : Mode) : 0 ≤ weight s k := by
  unfold weight; exact Real.rpow_nonneg (by linarith [modeSq_nn k]) _

lemma weight_succ (s : ℝ) (k : Mode) :
    weight (s - 1) k * (1 + modeSq k) ^ ((1 : ℝ) / 2) = weight s k := by
  have hpos : 0 < 1 + modeSq k := by linarith [modeSq_nn k]
  unfold weight
  rw [← Real.rpow_add hpos]
  congr 1; ring

lemma abs_comp_le (k : Mode) (i : Fin 3) : |((k i : ℤ) : ℝ)| ≤ (1 + modeSq k) ^ ((1 : ℝ) / 2) := by
  have h1 : ((k i : ℤ) : ℝ) ^ 2 ≤ 1 + modeSq k := by
    have : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k := by
      unfold modeSq
      exact Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  rw [← Real.sqrt_eq_rpow]
  exact Real.abs_le_sqrt h1

lemma sq3 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- The conservative-form identity: `nonlin u k a = 2πi Σ_i k_i · conv (u_·i) (u_·a) k` for `u ∈ H^s`, `s > 3/2`, divergence-free. -/
lemma nonlin_eq_conv (s : ℝ) (hs : 3 / 2 < s) (u : Field) (hu : InHs s u) (hd : DivFree u) (k : Mode) (a : Fin 3) :
    nonlin u k a = (2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * conv (fun j => u j i) (fun j => u j a) k := by
  obtain ⟨C, hC, hK⟩ := K2.K2_algebra_closed s hs
  unfold nonlin
  congr 1
  have h1 : ∀ j, (∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * u (k - j) a
      = ∑ i, ((k i : ℤ) : ℂ) * (u j i * u (k - j) a) := by
    intro j
    rw [nonlin_term' u hd k j a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold conv
    rw [tsum_mul_left]
  · intro i _
    exact ((hK (fun j => u j i) (fun j => u j a) (hu i) (hu a)).1 k).mul_left _

lemma sum_bound (k : Mode) (c : Fin 3 → ℂ) (w : ℝ) (hw0 : 0 ≤ w) :
    w ^ 2 * ‖(2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * c i‖ ^ 2 ≤
      12 * π ^ 2 * ∑ i, (w * (1 + modeSq k) ^ ((1 : ℝ) / 2)) ^ 2 * ‖c i‖ ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    have e : (2 * π * Complex.I : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hS0 : 0 ≤ (1 + modeSq k) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith [modeSq_nn k]) _
  set S := (1 + modeSq k) ^ ((1 : ℝ) / 2) with hS
  have hx : ∀ i, 0 ≤ w * S * ‖c i‖ := fun i => by positivity
  have hSumBd : ‖∑ i, ((k i : ℤ) : ℂ) * c i‖ ≤ ∑ i, S * ‖c i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (abs_comp_le k i) (norm_nonneg _)
  have h1 : w * ‖(2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * c i‖ ≤ 2 * π * ∑ i, w * S * ‖c i‖ := by
    rw [norm_mul, h2]
    have : ∑ i, w * S * ‖c i‖ = w * ∑ i, S * ‖c i‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    calc w * (2 * π * ‖∑ i, ((k i : ℤ) : ℂ) * c i‖) = 2 * π * (w * ‖∑ i, ((k i : ℤ) : ℂ) * c i‖) := by ring
      _ ≤ 2 * π * (w * ∑ i, S * ‖c i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSumBd hw0) (by positivity)
  have h3 : (∑ i, w * S * ‖c i‖) ^ 2 ≤ 3 * ∑ i, (w * S * ‖c i‖) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; exact sq3 _ _ _
  have hn0 : 0 ≤ w * ‖(2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * c i‖ := by positivity
  have hr0 : 0 ≤ 2 * π * ∑ i, w * S * ‖c i‖ := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hx i)
  calc w ^ 2 * ‖(2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * c i‖ ^ 2
      = (w * ‖(2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * c i‖) ^ 2 := by ring
    _ ≤ (2 * π * ∑ i, w * S * ‖c i‖) ^ 2 := sq_le_sq' (by linarith) h1
    _ = 4 * π ^ 2 * (∑ i, w * S * ‖c i‖) ^ 2 := by ring
    _ ≤ 4 * π ^ 2 * (3 * ∑ i, (w * S * ‖c i‖) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 12 * π ^ 2 * ∑ i, (w * S) ^ 2 * ‖c i‖ ^ 2 := by
        simp_rw [mul_pow]; ring

lemma pointwise (s : ℝ) (hs : 3 / 2 < s) (u : Field) (hu : InHs s u) (hd : DivFree u) (k : Mode) (a : Fin 3) :
    weight (s - 1) k ^ 2 * ‖nonlin u k a‖ ^ 2 ≤
      12 * π ^ 2 * ∑ i, weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 := by
  rw [nonlin_eq_conv s hs u hu hd k a]
  have := sum_bound k (fun i => conv (fun j => u j i) (fun j => u j a) k) (weight (s - 1) k) (weight_nn _ _)
  rw [weight_succ] at this
  exact this

/-- K5(a), CLOSED: the nonlinearity maps `H^s` to `H^(s-1)` quadratically on divergence-free fields, `s > 3/2`. -/
theorem K5a_nonlin_closed (s : ℝ) (hs : 3 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Field, InHs s u → DivFree u →
      InHs (s - 1) (nonlin u) ∧ hsNormSq (s - 1) (nonlin u) ≤ C * hsNormSq s u ^ 2 := by
  obtain ⟨C, hC, hK⟩ := K2.K2_algebra_closed s hs
  refine ⟨12 * π ^ 2 * C ^ 2, by positivity, fun u hu hd => ?_⟩
  have hP : ∀ a i, Summable fun k => weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 :=
    fun a i => (hK (fun j => u j i) (fun j => u j a) (hu i) (hu a)).2.1
  have hdom : ∀ a, Summable fun k => 12 * π ^ 2 * ∑ i, weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 :=
    fun a => (summable_sum fun i _ => hP a i).mul_left _
  have hsum : ∀ a, Summable fun k => weight (s - 1) k ^ 2 * ‖nonlin u k a‖ ^ 2 := fun a =>
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => pointwise s hs u hu hd k a) (hdom a)
  refine ⟨hsum, ?_⟩
  have h0 : ∀ f : Mode → ℂ, 0 ≤ hsNormSqS s f := fun f => tsum_nonneg fun k => by positivity
  have e : ∀ f : Mode → ℂ, hsNormSqS s f = hsNormS s f ^ 2 := fun f => by
    unfold hsNormS; rw [Real.sq_sqrt (h0 f)]
  have hpair : ∀ a i, hsNormSqS s (conv (fun j => u j i) (fun j => u j a)) ≤
      C ^ 2 * hsNormSqS s (fun k => u k i) * hsNormSqS s (fun k => u k a) := by
    intro a i
    obtain ⟨_, _, hn⟩ := hK (fun j => u j i) (fun j => u j a) (hu i) (hu a)
    rw [e, e (fun k => u k i), e (fun k => u k a)]
    calc hsNormS s (conv (fun j => u j i) (fun j => u j a)) ^ 2
        ≤ (C * hsNormS s (fun j => u j i) * hsNormS s (fun j => u j a)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
      _ = C ^ 2 * hsNormS s (fun k => u k i) ^ 2 * hsNormS s (fun k => u k a) ^ 2 := by ring
  have hbound : ∀ a, hsNormSqS (s - 1) (fun k => nonlin u k a) ≤
      12 * π ^ 2 * ∑ i, hsNormSqS s (conv (fun j => u j i) (fun j => u j a)) := by
    intro a
    unfold hsNormSqS
    calc ∑' k, weight (s - 1) k ^ 2 * ‖nonlin u k a‖ ^ 2
        ≤ ∑' k, 12 * π ^ 2 * ∑ i, weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 :=
          (hsum a).tsum_le_tsum (fun k => pointwise s hs u hu hd k a) (hsum a |> fun _ => hdom a) |> fun h => h
      _ = 12 * π ^ 2 * ∑' k, ∑ i, weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 := tsum_mul_left
      _ = 12 * π ^ 2 * ∑ i, ∑' k, weight s k ^ 2 * ‖conv (fun j => u j i) (fun j => u j a) k‖ ^ 2 := by
          rw [Summable.tsum_finsetSum (fun i _ => hP a i)]
  have hbound2 : ∀ a, hsNormSqS (s - 1) (fun k => nonlin u k a) ≤
      12 * π ^ 2 * (C ^ 2 * hsNormSqS s (fun k => u k a) * ∑ i, hsNormSqS s (fun k => u k i)) := by
    intro a
    refine (hbound a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ i, hsNormSqS s (conv (fun j => u j i) (fun j => u j a))
        ≤ ∑ i, C ^ 2 * hsNormSqS s (fun k => u k i) * hsNormSqS s (fun k => u k a) := Finset.sum_le_sum fun i _ => hpair a i
      _ = C ^ 2 * hsNormSqS s (fun k => u k a) * ∑ i, hsNormSqS s (fun k => u k i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold hsNormSq
  calc ∑ a, hsNormSqS (s - 1) (fun k => nonlin u k a)
      ≤ ∑ a, 12 * π ^ 2 * (C ^ 2 * hsNormSqS s (fun k => u k a) * ∑ i, hsNormSqS s (fun k => u k i)) :=
        Finset.sum_le_sum fun a _ => hbound2 a
    _ = 12 * π ^ 2 * C ^ 2 * (∑ i, hsNormSqS s fun k => u k i) ^ 2 := by
        simp only [Fin.sum_univ_three]; ring

#print axioms nonlin_eq_conv
#print axioms K5a_nonlin_closed

/-- K5(a) with the Leray projection of the Duhamel integrand: K3 (projection bound) composed with the estimate above. -/
theorem K5a_leray_nonlin_closed (s : ℝ) (hs : 3 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Field, InHs s u → DivFree u →
      InHs (s - 1) (lerayField (nonlin u)) ∧ hsNormSq (s - 1) (lerayField (nonlin u)) ≤ C * hsNormSq s u ^ 2 := by
  obtain ⟨C, hC, h⟩ := K5a_nonlin_closed s hs
  refine ⟨C, hC, fun u hu hd => ?_⟩
  obtain ⟨hI, hN⟩ := h u hu hd
  obtain ⟨hI2, hN2, _⟩ := Closed.K3_leray_bounded_closed (s - 1) (nonlin u) hI
  exact ⟨hI2, hN2.trans hN⟩

#print axioms K5a_leray_nonlin_closed

end OpenObligations.Torus.K5.Closed
