import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2a
import OpenObligations.K2.K2b
import OpenObligations.K2.K2c

/-!
# K2 (S479): the Sobolev algebra property on the torus, `‖f g‖_{H^s} ≤ C ‖f‖_{H^s} ‖g‖_{H^s}` for s > 3/2, closed.
Parts: weight split (K2a), ℤ³ inverse-weight summability (K2a), convolution bound (K2b), H^s ⊂ ℓ¹ and the weighted core (K2c), and the combine step below.
`K2_algebra_closed` has exactly the statement of `OpenObligations.Torus.K2_algebra` (checked by `example … := rfl`).
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.K2

theorem K2_algebra_closed (s : ℝ) (hs : 3 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Mode → ℂ, InHsS s f → InHsS s g →
      (∀ k, Summable fun j => f j * g (k - j)) ∧ InHsS s (conv f g) ∧
      hsNormS s (conv f g) ≤ C * hsNormS s f * hsNormS s g := by
  have hs0 : 0 ≤ s := by linarith
  set M : ℝ := Real.sqrt (∑' j : Mode, (1 + modeSq j) ^ (-s)) with hMdef
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hc0 : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨2 * 2 ^ s * (M + 1), by positivity, ?_⟩
  intro f g hf hg
  obtain ⟨hf1, hfM⟩ := l1_of_hs s hs f hf
  obtain ⟨hg1, hgM⟩ := l1_of_hs s hs g hg
  have hA : Summable fun k => (weight s k * ‖f k‖) ^ 2 := hf.congr (fun k => (mul_pow _ _ _).symm)
  have hB : Summable fun k => (weight s k * ‖g k‖) ^ 2 := hg.congr (fun k => (mul_pow _ _ _).symm)
  have hSf_eq : ∑' k, (weight s k * ‖f k‖) ^ 2 = hsNormSqS s f := tsum_congr (fun k => mul_pow _ _ _)
  have hSg_eq : ∑' k, (weight s k * ‖g k‖) ^ 2 = hsNormSqS s g := tsum_congr (fun k => mul_pow _ _ _)
  have hFM : ∑' k, ‖f k‖ ≤ M * Real.sqrt (∑' k, (weight s k * ‖f k‖) ^ 2) := by rw [hSf_eq]; exact hfM
  have hGM : ∑' k, ‖g k‖ ≤ M * Real.sqrt (∑' k, (weight s k * ‖g k‖) ^ 2) := by rw [hSg_eq]; exact hgM
  obtain ⟨r1, r2, r3⟩ := weighted_conv_bound s hs0 M (fun k => ‖f k‖) (fun k => ‖g k‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hf1 hg1 hA hB hFM hGM
  have hsum : ∀ k, Summable fun j => f j * g (k - j) := fun k =>
    Summable.of_norm_bounded (r1 k) (fun j => (norm_mul _ _).le)
  have hnorm : ∀ k, ‖conv f g k‖ ≤ ∑' j, ‖f j‖ * ‖g (k - j)‖ := by
    intro k
    have h1 : Summable fun j => ‖f j * g (k - j)‖ := (r1 k).congr (fun j => (norm_mul _ _).symm)
    calc ‖conv f g k‖ ≤ ∑' j, ‖f j * g (k - j)‖ := norm_tsum_le_tsum_norm h1
      _ = ∑' j, ‖f j‖ * ‖g (k - j)‖ := tsum_congr (fun j => norm_mul _ _)
  have hpt : ∀ k, weight s k ^ 2 * ‖conv f g k‖ ^ 2 ≤ (weight s k * ∑' j, ‖f j‖ * ‖g (k - j)‖) ^ 2 := by
    intro k
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (weight_pos' s k).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hnorm k) (weight_pos' s k).le) 2
  have hconv : InHsS s (conv f g) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpt r2
  refine ⟨hsum, hconv, ?_⟩
  have hSf0 : 0 ≤ hsNormSqS s f := tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSg0 : 0 ≤ hsNormSqS s g := tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hNf : hsNormS s f ^ 2 = hsNormSqS s f := Real.sq_sqrt hSf0
  have hNg : hsNormS s g ^ 2 = hsNormSqS s g := Real.sq_sqrt hSg0
  have hbig : hsNormSqS s (conv f g) ≤ (2 * 2 ^ s * (M + 1) * hsNormS s f * hsNormS s g) ^ 2 := by
    have h1 : hsNormSqS s (conv f g) ≤ ∑' k, (weight s k * ∑' j, ‖f j‖ * ‖g (k - j)‖) ^ 2 :=
      Summable.tsum_le_tsum hpt hconv r2
    have h2 : (2 * 2 ^ s * M) ^ 2 ≤ (2 * 2 ^ s * (M + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h3 : (2 * 2 ^ s * (M + 1) * hsNormS s f * hsNormS s g) ^ 2 =
        (2 * 2 ^ s * (M + 1)) ^ 2 * hsNormSqS s f * hsNormSqS s g := by
      rw [mul_pow, mul_pow, hNf, hNg]
    rw [h3]
    rw [hSf_eq, hSg_eq] at r3
    calc hsNormSqS s (conv f g) ≤ _ := h1
      _ ≤ (2 * 2 ^ s * M) ^ 2 * hsNormSqS s f * hsNormSqS s g := r3
      _ ≤ (2 * 2 ^ s * (M + 1)) ^ 2 * hsNormSqS s f * hsNormSqS s g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hSf0) hSg0
  unfold hsNormS
  exact Real.sqrt_le_iff.2 ⟨by positivity, hbig⟩


end OpenObligations.Torus.K2
