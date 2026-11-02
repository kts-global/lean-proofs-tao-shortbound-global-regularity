import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2a
import OpenObligations.K2.K2b

/-!
# K2, parts 3b and 4 (S479): H^s ⊂ ℓ¹ by Cauchy–Schwarz, the real weighted convolution bound, and the combine step for complex coefficients.
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open OpenObligations.Torus

namespace OpenObligations.Torus.K2

lemma weight_pos' (s : ℝ) (k : Mode) : 0 < weight s k := by
  unfold weight
  apply Real.rpow_pos_of_pos
  have := modeSq_nonneg' k; linarith

lemma one_le_weight (s : ℝ) (hs : 0 ≤ s) (k : Mode) : 1 ≤ weight s k := by
  unfold weight
  exact Real.one_le_rpow (by have := modeSq_nonneg' k; linarith) (by linarith)

/-- PART 3b. `H^s ⊂ ℓ¹` for s > 3/2, with the constant `sqrt (Σ (1+|k|²)^(-s))`. -/
theorem l1_of_hs (s : ℝ) (hs : 3 / 2 < s) (f : Mode → ℂ) (hf : InHsS s f) :
    Summable (fun j => ‖f j‖) ∧
    ∑' j, ‖f j‖ ≤ Real.sqrt (∑' j : Mode, (1 + modeSq j) ^ (-s)) * hsNormS s f := by
  have hpos : ∀ j : Mode, 0 < 1 + modeSq j := fun j => by have := modeSq_nonneg' j; linarith
  have e0 : ∀ j : Mode, (1 + modeSq j) ^ (-(s / 2)) * (weight s j * ‖f j‖) = ‖f j‖ := by
    intro j
    unfold weight
    rw [← mul_assoc, ← Real.rpow_add (hpos j)]
    simp
  have e1 : ∀ j : Mode, ((1 + modeSq j) ^ (-(s / 2))) ^ (2 : ℝ) = (1 + modeSq j) ^ (-s) := by
    intro j
    rw [← Real.rpow_mul (hpos j).le]
    congr 1; ring
  have e2 : ∀ j : Mode, (weight s j * ‖f j‖) ^ (2 : ℝ) = weight s j ^ 2 * ‖f j‖ ^ 2 := by
    intro j; rw [Real.rpow_two, mul_pow]
  have hfs : Summable fun j : Mode => ((1 + modeSq j) ^ (-(s / 2))) ^ (2 : ℝ) :=
    (summable_weight_inv s hs).congr (fun j => (e1 j).symm)
  have hgs : Summable fun j : Mode => (weight s j * ‖f j‖) ^ (2 : ℝ) := hf.congr (fun j => (e2 j).symm)
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun j => (1 + modeSq j) ^ (-(s / 2))) (g := fun j => weight s j * ‖f j‖)
    (fun j => Real.rpow_nonneg (hpos j).le _) (fun j => mul_nonneg (weight_pos' s j).le (norm_nonneg _)) hfs hgs
  simp only [e0, e1, e2] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h2
  exact h2

lemma reflect_tsum (k : Mode) (u v : Mode → ℝ) : ∑' j, u j * v (k - j) = ∑' i, v i * u (k - i) := by
  have h := (Equiv.subLeft k).tsum_eq (fun j => u j * v (k - j))
  rw [← h]
  exact tsum_congr (fun i => by simp [sub_sub_cancel, mul_comm])

lemma reflect_summable (k : Mode) (u v : Mode → ℝ) (h : Summable fun j => u j * v (k - j)) :
    Summable fun i => v i * u (k - i) := by
  have h' := (Equiv.subLeft k).summable_iff.2 h
  exact h'.congr (fun i => by simp [sub_sub_cancel, mul_comm])

/-- The real weighted convolution bound (the combine step's core, on nonnegative sequences). -/
theorem weighted_conv_bound (s : ℝ) (hs : 0 ≤ s) (M : ℝ) (F G : Mode → ℝ)
    (hF : ∀ k, 0 ≤ F k) (hG : ∀ k, 0 ≤ G k) (hF1 : Summable F) (hG1 : Summable G)
    (hA : Summable fun k => (weight s k * F k) ^ 2) (hB : Summable fun k => (weight s k * G k) ^ 2)
    (hFM : ∑' k, F k ≤ M * Real.sqrt (∑' k, (weight s k * F k) ^ 2))
    (hGM : ∑' k, G k ≤ M * Real.sqrt (∑' k, (weight s k * G k) ^ 2)) :
    (∀ k, Summable fun j => F j * G (k - j)) ∧
    Summable (fun k => (weight s k * ∑' j, F j * G (k - j)) ^ 2) ∧
    ∑' k, (weight s k * ∑' j, F j * G (k - j)) ^ 2 ≤
      (2 * 2 ^ s * M) ^ 2 * (∑' k, (weight s k * F k) ^ 2) * ∑' k, (weight s k * G k) ^ 2 := by
  set a : Mode → ℝ := fun k => weight s k * F k with ha_def
  set b : Mode → ℝ := fun k => weight s k * G k with hb_def
  have ha : ∀ k, 0 ≤ a k := fun k => mul_nonneg (weight_pos' s k).le (hF k)
  have hb : ∀ k, 0 ≤ b k := fun k => mul_nonneg (weight_pos' s k).le (hG k)
  have hA' : Summable fun k => a k ^ 2 := hA
  have hB' : Summable fun k => b k ^ 2 := hB
  have hGb : ∀ k, G k ≤ b k := fun k => by
    have := one_le_weight s hs k
    have := hG k
    show G k ≤ weight s k * G k
    nlinarith
  obtain ⟨c1, c2, c3⟩ := conv_l1_l2 F b hF hb hF1 hB'
  obtain ⟨d1, d2, d3⟩ := conv_l1_l2 G a hG ha hG1 hA'
  have hsumFG : ∀ k, Summable fun j => F j * G (k - j) := fun k =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hF j) (hG _)) (fun j => mul_le_mul_of_nonneg_left (hGb _) (hF j)) (c1 k)
  refine ⟨hsumFG, ?_⟩
  have hc0 : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
  -- the pointwise bound  w_k * T_k ≤ 2^s (E1_k + E2_k)
  have pt : ∀ k, weight s k * ∑' j, F j * G (k - j) ≤
      2 ^ s * ((∑' j, F j * b (k - j)) + ∑' i, G i * a (k - i)) := by
    intro k
    have hA2 : Summable fun j => a j * G (k - j) := reflect_summable k G a (d1 k)
    have hterm : ∀ j, weight s k * (F j * G (k - j)) ≤ 2 ^ s * (F j * b (k - j) + a j * G (k - j)) := by
      intro j
      have hsp := weight_split s hs k j
      have hFj := hF j
      have hGj := hG (k - j)
      have : weight s k * (F j * G (k - j)) ≤ 2 ^ s * (weight s (k - j) + weight s j) * (F j * G (k - j)) :=
        mul_le_mul_of_nonneg_right hsp (mul_nonneg hFj hGj)
      calc weight s k * (F j * G (k - j)) ≤ 2 ^ s * (weight s (k - j) + weight s j) * (F j * G (k - j)) := this
        _ = 2 ^ s * (F j * b (k - j) + a j * G (k - j)) := by simp only [ha_def, hb_def]; ring
    calc weight s k * ∑' j, F j * G (k - j) = ∑' j, weight s k * (F j * G (k - j)) := (tsum_mul_left).symm
      _ ≤ ∑' j, 2 ^ s * (F j * b (k - j) + a j * G (k - j)) :=
          Summable.tsum_le_tsum hterm ((hsumFG k).mul_left _) (((c1 k).add hA2).mul_left _)
      _ = 2 ^ s * ((∑' j, F j * b (k - j)) + ∑' i, G i * a (k - i)) := by
          rw [tsum_mul_left, Summable.tsum_add (c1 k) hA2, reflect_tsum k a G]
  -- squares
  have hTnn : ∀ k, 0 ≤ ∑' j, F j * G (k - j) := fun k => tsum_nonneg (fun j => mul_nonneg (hF j) (hG _))
  have sqb : ∀ k, (weight s k * ∑' j, F j * G (k - j)) ^ 2 ≤
      2 * (2 ^ s) ^ 2 * ((∑' j, F j * b (k - j)) ^ 2 + (∑' i, G i * a (k - i)) ^ 2) := by
    intro k
    have h0 : 0 ≤ weight s k * ∑' j, F j * G (k - j) := mul_nonneg (weight_pos' s k).le (hTnn k)
    have h1 := pow_le_pow_left₀ h0 (pt k) 2
    have e1n : 0 ≤ ∑' j, F j * b (k - j) := tsum_nonneg (fun j => mul_nonneg (hF j) (hb _))
    have e2n : 0 ≤ ∑' i, G i * a (k - i) := tsum_nonneg (fun i => mul_nonneg (hG i) (ha _))
    calc (weight s k * ∑' j, F j * G (k - j)) ^ 2 ≤ (2 ^ s * ((∑' j, F j * b (k - j)) + ∑' i, G i * a (k - i))) ^ 2 := h1
      _ = (2 ^ s) ^ 2 * ((∑' j, F j * b (k - j)) + ∑' i, G i * a (k - i)) ^ 2 := by rw [mul_pow]
      _ ≤ (2 ^ s) ^ 2 * (2 * ((∑' j, F j * b (k - j)) ^ 2 + (∑' i, G i * a (k - i)) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg ((∑' j, F j * b (k - j)) - ∑' i, G i * a (k - i))]
      _ = 2 * (2 ^ s) ^ 2 * ((∑' j, F j * b (k - j)) ^ 2 + (∑' i, G i * a (k - i)) ^ 2) := by ring
  have hsumR : Summable fun k => 2 * (2 ^ s) ^ 2 * ((∑' j, F j * b (k - j)) ^ 2 + (∑' i, G i * a (k - i)) ^ 2) :=
    (c2.add d2).mul_left _
  have hS : Summable fun k => (weight s k * ∑' j, F j * G (k - j)) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) sqb hsumR
  refine ⟨hS, ?_⟩
  set Sf := ∑' k, (weight s k * F k) ^ 2 with hSf
  set Sg := ∑' k, (weight s k * G k) ^ 2 with hSg
  have hSf0 : 0 ≤ Sf := tsum_nonneg (fun k => sq_nonneg _)
  have hSg0 : 0 ≤ Sg := tsum_nonneg (fun k => sq_nonneg _)
  have hF0 : 0 ≤ ∑' k, F k := tsum_nonneg hF
  have hG0 : 0 ≤ ∑' k, G k := tsum_nonneg hG
  have hFsq : (∑' k, F k) ^ 2 ≤ M ^ 2 * Sf := by
    calc (∑' k, F k) ^ 2 ≤ (M * Real.sqrt Sf) ^ 2 := pow_le_pow_left₀ hF0 hFM 2
      _ = M ^ 2 * Sf := by rw [mul_pow, Real.sq_sqrt hSf0]
  have hGsq : (∑' k, G k) ^ 2 ≤ M ^ 2 * Sg := by
    calc (∑' k, G k) ^ 2 ≤ (M * Real.sqrt Sg) ^ 2 := pow_le_pow_left₀ hG0 hGM 2
      _ = M ^ 2 * Sg := by rw [mul_pow, Real.sq_sqrt hSg0]
  have c3' : ∑' k, (∑' j, F j * b (k - j)) ^ 2 ≤ M ^ 2 * Sf * Sg := by
    calc _ ≤ (∑' j, F j) ^ 2 * ∑' k, b k ^ 2 := c3
      _ ≤ (M ^ 2 * Sf) * Sg := mul_le_mul hFsq le_rfl (tsum_nonneg (fun k => sq_nonneg _)) (by positivity)
  have d3' : ∑' k, (∑' i, G i * a (k - i)) ^ 2 ≤ M ^ 2 * Sg * Sf := by
    calc _ ≤ (∑' j, G j) ^ 2 * ∑' k, a k ^ 2 := d3
      _ ≤ (M ^ 2 * Sg) * Sf := mul_le_mul hGsq le_rfl (tsum_nonneg (fun k => sq_nonneg _)) (by positivity)
  calc ∑' k, (weight s k * ∑' j, F j * G (k - j)) ^ 2
      ≤ ∑' k, 2 * (2 ^ s) ^ 2 * ((∑' j, F j * b (k - j)) ^ 2 + (∑' i, G i * a (k - i)) ^ 2) :=
        Summable.tsum_le_tsum sqb hS hsumR
    _ = 2 * (2 ^ s) ^ 2 * ((∑' k, (∑' j, F j * b (k - j)) ^ 2) + ∑' k, (∑' i, G i * a (k - i)) ^ 2) := by
        rw [tsum_mul_left, Summable.tsum_add c2 d2]
    _ ≤ 2 * (2 ^ s) ^ 2 * (M ^ 2 * Sf * Sg + M ^ 2 * Sg * Sf) := by
        apply mul_le_mul_of_nonneg_left (add_le_add c3' d3') (by positivity)
    _ = (2 * 2 ^ s * M) ^ 2 * Sf * Sg := by ring

end OpenObligations.Torus.K2
