import Mathlib
import OpenObligations.Torus.Core

/-!
# K2, part 2 (S479): the convolution bound `‖a ∗ b‖₂ ≤ ‖a‖₁ ‖b‖₂` on nonnegative sequences over ℤ³, proved directly (Cauchy–Schwarz per frequency, then summing with a product-summability swap). No Young's inequality.
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.K2

theorem conv_l1_l2 (a b : Mode → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (ha1 : Summable a) (hb2 : Summable fun k => b k ^ 2) :
    (∀ k, Summable fun j => a j * b (k - j)) ∧
    Summable (fun k => (∑' j, a j * b (k - j)) ^ 2) ∧
    ∑' k, (∑' j, a j * b (k - j)) ^ 2 ≤ (∑' j, a j) ^ 2 * ∑' k, b k ^ 2 := by
  set A := ∑' j, a j with hA
  set B := ∑' k, b k ^ 2 with hB
  have hA0 : 0 ≤ A := tsum_nonneg ha
  have hB0 : 0 ≤ B := tsum_nonneg (fun k => sq_nonneg _)
  have hbB : ∀ k, b k ^ 2 ≤ B := fun k => hb2.le_tsum k (fun j _ => sq_nonneg _)
  have hsum1 : ∀ k, Summable fun j => a j * b (k - j) := by
    intro k
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (hb _)) (fun j => ?_) (ha1.mul_right (1 + B))
    have h1 := hbB (k - j)
    have h0 := hb (k - j)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (ha j)
  have hsq : ∀ k, Summable fun j => a j * b (k - j) ^ 2 := by
    intro k
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (sq_nonneg _)) (fun j => ?_) (ha1.mul_right B)
    exact mul_le_mul_of_nonneg_left (hbB _) (ha j)
  -- Cauchy–Schwarz at each frequency
  have cs : ∀ k, (∑' j, a j * b (k - j)) ^ 2 ≤ A * ∑' j, a j * b (k - j) ^ 2 := by
    intro k
    have e0 : ∀ j, Real.sqrt (a j) * (Real.sqrt (a j) * b (k - j)) = a j * b (k - j) := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (ha j)]
    have e1 : ∀ j, Real.sqrt (a j) ^ (2 : ℝ) = a j := fun j => by rw [Real.rpow_two, Real.sq_sqrt (ha j)]
    have e2 : ∀ j, (Real.sqrt (a j) * b (k - j)) ^ (2 : ℝ) = a j * b (k - j) ^ 2 := fun j => by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (ha j)]
    have hfs : Summable fun j => Real.sqrt (a j) ^ (2 : ℝ) := ha1.congr (fun j => (e1 j).symm)
    have hgs : Summable fun j => (Real.sqrt (a j) * b (k - j)) ^ (2 : ℝ) := (hsq k).congr (fun j => (e2 j).symm)
    have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
      (f := fun j => Real.sqrt (a j)) (g := fun j => Real.sqrt (a j) * b (k - j))
      (fun j => Real.sqrt_nonneg _) (fun j => mul_nonneg (Real.sqrt_nonneg _) (hb _)) hfs hgs
    simp only [e0, e1, e2] at h
    have hc0 : 0 ≤ ∑' j, a j * b (k - j) := tsum_nonneg (fun j => mul_nonneg (ha j) (hb _))
    have hQ0 : 0 ≤ ∑' j, a j * b (k - j) ^ 2 := tsum_nonneg (fun j => mul_nonneg (ha j) (sq_nonneg _))
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    calc (∑' j, a j * b (k - j)) ^ 2 ≤ (Real.sqrt A * Real.sqrt (∑' j, a j * b (k - j) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hc0 h 2
      _ = A * ∑' j, a j * b (k - j) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hQ0]
  -- the product-summability swap
  have hF0 : ∀ p : Mode × Mode, 0 ≤ a p.1 * b (p.2 - p.1) ^ 2 := fun p => mul_nonneg (ha _) (sq_nonneg _)
  have hshift : ∀ j : Mode, Summable fun k => b (k - j) ^ 2 := fun j => (Equiv.subRight j).summable_iff.2 hb2
  have hshift_sum : ∀ j : Mode, ∑' k, b (k - j) ^ 2 = B := fun j => (Equiv.subRight j).tsum_eq (fun k => b k ^ 2)
  have hF : Summable fun p : Mode × Mode => a p.1 * b (p.2 - p.1) ^ 2 := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun j => (hshift j).mul_left (a j), ?_⟩
    have e : (fun j : Mode => ∑' k, a j * b (k - j) ^ 2) = fun j => a j * B := by
      funext j; rw [tsum_mul_left, hshift_sum]
    simp only [tsum_mul_left, hshift_sum]
    exact ha1.mul_right B
  have hFs : Summable fun q : Mode × Mode => (fun p : Mode × Mode => a p.1 * b (p.2 - p.1) ^ 2) q.swap := hF.prod_symm
  have hd : Summable fun k : Mode => ∑' j, a j * b (k - j) ^ 2 :=
    ((summable_prod_of_nonneg (fun q : Mode × Mode => hF0 q.swap)).1 hFs).2
  have hswap : ∑' k : Mode, ∑' j : Mode, a j * b (k - j) ^ 2 = ∑' j : Mode, ∑' k : Mode, a j * b (k - j) ^ 2 := by
    have s1 : ∑' p : Mode × Mode, a p.1 * b (p.2 - p.1) ^ 2 = ∑' j : Mode, ∑' k : Mode, a j * b (k - j) ^ 2 := hF.tsum_prod
    have s2 : ∑' q : Mode × Mode, (fun p : Mode × Mode => a p.1 * b (p.2 - p.1) ^ 2) q.swap
        = ∑' k : Mode, ∑' j : Mode, a j * b (k - j) ^ 2 := hFs.tsum_prod
    have s3 : ∑' q : Mode × Mode, (fun p : Mode × Mode => a p.1 * b (p.2 - p.1) ^ 2) q.swap
        = ∑' p : Mode × Mode, a p.1 * b (p.2 - p.1) ^ 2 :=
      (Equiv.prodComm Mode Mode).tsum_eq (fun p : Mode × Mode => a p.1 * b (p.2 - p.1) ^ 2)
    rw [← s2, s3, s1]
  have hsumd : ∑' k : Mode, ∑' j : Mode, a j * b (k - j) ^ 2 = A * B := by
    rw [hswap]
    calc ∑' j : Mode, ∑' k : Mode, a j * b (k - j) ^ 2 = ∑' j : Mode, a j * B :=
          tsum_congr (fun j => by rw [tsum_mul_left, hshift_sum])
      _ = A * B := by rw [tsum_mul_right]
  have hc2 : Summable fun k => (∑' j, a j * b (k - j)) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => cs k) (hd.mul_left A)
  refine ⟨hsum1, hc2, ?_⟩
  calc ∑' k, (∑' j, a j * b (k - j)) ^ 2 ≤ ∑' k, A * ∑' j, a j * b (k - j) ^ 2 :=
        Summable.tsum_le_tsum cs hc2 (hd.mul_left A)
    _ = A * (A * B) := by rw [tsum_mul_left, hsumd]
    _ = A ^ 2 * B := by ring

end OpenObligations.Torus.K2
