import Mathlib
import OpenObligations.Torus.Core

/-!
# K2, parts 1 and 3a (S479): the weight split and the summability of the inverse weights over ℤ³.
* `weight_split`        : for s ≥ 0, `weight s k ≤ 2^s (weight s (k-j) + weight s j)`.
* `summable_weight_inv` : for s > 3/2, `Summable fun k : Mode => (1 + modeSq k)^(-s)`  (the sum that makes H^s ⊂ ℓ¹ over ℤ³).
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.K2

lemma modeSq_nonneg' (k : Mode) : 0 ≤ modeSq k := by
  unfold modeSq; positivity

lemma modeSq_sub_le (k j : Mode) : modeSq k ≤ 2 * modeSq (k - j) + 2 * modeSq j := by
  unfold modeSq
  have h : ∀ i : Fin 3, (((k i : ℤ) : ℝ)) ^ 2 ≤ 2 * (((k - j) i : ℤ) : ℝ) ^ 2 + 2 * ((j i : ℤ) : ℝ) ^ 2 := by
    intro i
    have e : ((k i : ℤ) : ℝ) = (((k - j) i : ℤ) : ℝ) + ((j i : ℤ) : ℝ) := by simp
    rw [e]
    nlinarith [sq_nonneg ((((k - j) i : ℤ) : ℝ) - ((j i : ℤ) : ℝ))]
  calc ∑ i : Fin 3, (((k i : ℤ) : ℝ)) ^ 2
      ≤ ∑ i : Fin 3, (2 * (((k - j) i : ℤ) : ℝ) ^ 2 + 2 * ((j i : ℤ) : ℝ) ^ 2) := Finset.sum_le_sum (fun i _ => h i)
    _ = 2 * ∑ i : Fin 3, (((k - j) i : ℤ) : ℝ) ^ 2 + 2 * ∑ i : Fin 3, ((j i : ℤ) : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma two_rpow_half_mul_self (s : ℝ) : (2 : ℝ) ^ (s / 2) * 2 ^ (s / 2) = 2 ^ s := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

lemma add_rpow_le (U V q : ℝ) (hU : 0 < U) (hV : 0 < V) (hq : 0 ≤ q) :
    (U + V) ^ q ≤ 2 ^ q * (U ^ q + V ^ q) := by
  have hUq : 0 ≤ U ^ q := Real.rpow_nonneg hU.le q
  have hVq : 0 ≤ V ^ q := Real.rpow_nonneg hV.le q
  have h2q : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
  rcases le_total U V with h | h
  · calc (U + V) ^ q ≤ (2 * V) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * V ^ q := Real.mul_rpow (by norm_num) hV.le
      _ ≤ 2 ^ q * (U ^ q + V ^ q) := mul_le_mul_of_nonneg_left (by linarith) h2q
  · calc (U + V) ^ q ≤ (2 * U) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * U ^ q := Real.mul_rpow (by norm_num) hU.le
      _ ≤ 2 ^ q * (U ^ q + V ^ q) := mul_le_mul_of_nonneg_left (by linarith) h2q

/-- PART 1. The weight split. -/
theorem weight_split (s : ℝ) (hs : 0 ≤ s) (k j : Mode) :
    weight s k ≤ 2 ^ s * (weight s (k - j) + weight s j) := by
  unfold weight
  have hU : 0 < 1 + modeSq (k - j) := by have := modeSq_nonneg' (k - j); linarith
  have hV : 0 < 1 + modeSq j := by have := modeSq_nonneg' j; linarith
  have hX : 1 + modeSq k ≤ 2 * ((1 + modeSq (k - j)) + (1 + modeSq j)) := by
    have := modeSq_sub_le k j; linarith
  have hq : 0 ≤ s / 2 := by linarith
  calc (1 + modeSq k) ^ (s / 2)
      ≤ (2 * ((1 + modeSq (k - j)) + (1 + modeSq j))) ^ (s / 2) :=
        Real.rpow_le_rpow (by have := modeSq_nonneg' k; linarith) hX hq
    _ = 2 ^ (s / 2) * ((1 + modeSq (k - j)) + (1 + modeSq j)) ^ (s / 2) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (s / 2) * (2 ^ (s / 2) * ((1 + modeSq (k - j)) ^ (s / 2) + (1 + modeSq j) ^ (s / 2))) :=
        mul_le_mul_of_nonneg_left (add_rpow_le _ _ _ hU hV hq) (Real.rpow_nonneg (by norm_num) _)
    _ = 2 ^ s * ((1 + modeSq (k - j)) ^ (s / 2) + (1 + modeSq j) ^ (s / 2)) := by
        rw [← mul_assoc, two_rpow_half_mul_self]

/-- One-dimensional: `Σ_{n∈ℤ} (1+n²)^(-t)` converges for t > 1/2. -/
theorem summable_int_one_add_sq (t : ℝ) (ht : 1 / 2 < t) :
    Summable fun n : ℤ => (1 + ((n : ℝ)) ^ 2) ^ (-t) := by
  have h := Real.summable_abs_int_rpow (b := 2 * t) (by linarith)
  refine Summable.of_norm_bounded_eventually h ?_
  have hev : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := by
    have : ({0} : Set ℤ)ᶜ ∈ (Filter.cofinite : Filter ℤ) := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
    filter_upwards [this] with n hn using hn
  filter_upwards [hev] with n hn
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have e : |(n : ℝ)| ^ (-(2 * t)) = ((n : ℝ) ^ 2) ^ (-t) := by
    rw [← sq_abs (n : ℝ), ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    congr 1; push_cast; ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hsq (by linarith) (by linarith)

/-- The coordinate equivalence `Mode ≃ ℤ × ℤ × ℤ`. -/
def modeEquiv : Mode ≃ ℤ × ℤ × ℤ where
  toFun k := (k 0, k 1, k 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv k := by funext i; fin_cases i <;> simp
  right_inv p := by simp

lemma modeSq_eq (k : Mode) : modeSq k = ((k 0 : ℤ) : ℝ) ^ 2 + ((k 1 : ℤ) : ℝ) ^ 2 + ((k 2 : ℤ) : ℝ) ^ 2 := by
  unfold modeSq; rw [Fin.sum_univ_three]

/-- PART 3a. The inverse weights are summable over ℤ³ exactly when s > 3/2. -/
theorem summable_weight_inv (s : ℝ) (hs : 3 / 2 < s) :
    Summable fun k : Mode => (1 + modeSq k) ^ (-s) := by
  have h1 := summable_int_one_add_sq (s / 3) (by linarith)
  have hnn : ∀ n : ℤ, 0 ≤ (1 + ((n : ℝ)) ^ 2) ^ (-(s / 3)) := fun n => Real.rpow_nonneg (by positivity) _
  have h3 : Summable fun p : ℤ × ℤ × ℤ =>
      (1 + ((p.1 : ℝ)) ^ 2) ^ (-(s / 3)) * ((1 + ((p.2.1 : ℝ)) ^ 2) ^ (-(s / 3)) * (1 + ((p.2.2 : ℝ)) ^ 2) ^ (-(s / 3))) :=
    h1.mul_of_nonneg (h1.mul_of_nonneg h1 (fun n => hnn n) (fun n => hnn n)) (fun n => hnn n)
      (fun q => mul_nonneg (hnn _) (hnn _))
  have h3' := (modeEquiv.summable_iff (f := fun p : ℤ × ℤ × ℤ =>
      (1 + ((p.1 : ℝ)) ^ 2) ^ (-(s / 3)) * ((1 + ((p.2.1 : ℝ)) ^ 2) ^ (-(s / 3)) * (1 + ((p.2.2 : ℝ)) ^ 2) ^ (-(s / 3))))).2 h3
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (by have := modeSq_nonneg' k; linarith) _) (fun k => ?_) h3'
  have hX : 0 < 1 + modeSq k := by have := modeSq_nonneg' k; linarith
  have hs3 : -(s / 3) ≤ 0 := by linarith
  have c : ∀ i : Fin 3, (1 + modeSq k) ^ (-(s / 3)) ≤ (1 + (((k i : ℤ) : ℝ)) ^ 2) ^ (-(s / 3)) := by
    intro i
    have hi : 1 + (((k i : ℤ) : ℝ)) ^ 2 ≤ 1 + modeSq k := by
      unfold modeSq
      have := Finset.single_le_sum (f := fun j : Fin 3 => (((k j : ℤ) : ℝ)) ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hi hs3
  have e : (1 + modeSq k) ^ (-s) = (1 + modeSq k) ^ (-(s / 3)) * ((1 + modeSq k) ^ (-(s / 3)) * (1 + modeSq k) ^ (-(s / 3))) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]; congr 1; ring
  rw [e]
  show _ ≤ (1 + (((k 0 : ℤ) : ℝ)) ^ 2) ^ (-(s / 3)) * ((1 + (((k 1 : ℤ) : ℝ)) ^ 2) ^ (-(s / 3)) * (1 + (((k 2 : ℤ) : ℝ)) ^ 2) ^ (-(s / 3)))
  have p0 := Real.rpow_nonneg hX.le (-(s / 3))
  exact mul_le_mul (c 0) (mul_le_mul (c 1) (c 2) p0 (Real.rpow_nonneg (by positivity) _)) (by positivity) (Real.rpow_nonneg (by positivity) _)

end OpenObligations.Torus.K2
