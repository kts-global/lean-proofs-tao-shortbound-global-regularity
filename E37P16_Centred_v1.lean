import Mathlib

namespace E37P16

theorem centred_sq_identity (H A r : ℝ) :
    (H - (1 + r) / 2 * A) ^ 2 - (1 - r ^ 2) * H * (H - A) = (r * H - (1 + r) / 2 * A) ^ 2 := by
  ring

theorem centred_stretch_le {S H A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hAH : A ≤ H)
    (hS : S ^ 2 ≤ (1 - r ^ 2) * H * (H - A)) : S ≤ H - (1 + r) / 2 * A := by
  have hP : 0 ≤ H - (1 + r) / 2 * A := by nlinarith
  rcases le_or_gt S (H - (1 + r) / 2 * A) with h | h
  · exact h
  · exfalso
    have h1 : (H - (1 + r) / 2 * A) ^ 2 < S ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.2 h), mul_nonneg hP (sub_pos.2 h).le]
    have h2 := centred_sq_identity H A r
    nlinarith [sq_nonneg (r * H - (1 + r) / 2 * A)]

theorem centred_stationary {S H A : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) (hS : S ^ 2 ≤ H * (H - A)) :
    S ≤ H - A / 2 := by
  have h := centred_stretch_le (S := S) (H := H) (A := A) (r := 0) le_rfl zero_le_one hA hAH
    (by simpa using hS)
  linarith

theorem centred_sharp {A H r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 < A)
    (hH : H = (1 + r) * A / (2 * r)) :
    (H - (1 + r) / 2 * A) ^ 2 = (1 - r ^ 2) * H * (H - A) ∧ 0 ≤ H - (1 + r) / 2 * A ∧ A ≤ H := by
  have h0 : r * H - (1 + r) / 2 * A = 0 := by
    rw [hH]; field_simp; ring
  have hid := centred_sq_identity H A r
  rw [h0] at hid
  have hAH : A ≤ H := by
    rw [hH, le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨by nlinarith, ?_, hAH⟩
  have : H - (1 + r) / 2 * A = (1 + r) * A * (1 - r) / (2 * r) := by
    rw [hH]; field_simp
  rw [this]
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hA.le) (by linarith)) (by positivity)

theorem A_ge_of_gap {e G c : ℝ} (hc : 0 < c) (he : 0 < e) (hG : 0 ≤ G) (hge : c * e ≤ G) :
    c * G ≤ G ^ 2 / e := by
  rw [le_div_iff₀ he]
  nlinarith [mul_nonneg hG (sub_nonneg.2 hge)]

theorem dissipation_rate {S H A G c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hAH : A ≤ H)
    (hS : S ^ 2 ≤ (1 - r ^ 2) * H * (H - A)) (hcG : c * G ≤ A) (hc : 0 ≤ c) :
    S - H ≤ -((1 + r) / 2 * (c * G)) := by
  have h := centred_stretch_le hr0 hr1 hA hAH hS
  have h2 : (1 + r) / 2 * (c * G) ≤ (1 + r) / 2 * A :=
    mul_le_mul_of_nonneg_left hcG (by linarith)
  linarith

theorem one_sub_sqrt_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 - Real.sqrt (1 - x) ≤ x := by
  have h0 : 0 ≤ 1 - x := by linarith
  have h1 : 1 - x ≤ Real.sqrt (1 - x) := by
    calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem rate_from_centred {c G G' r x x0 q : ℝ} (hc : 0 ≤ c) (hG : 0 ≤ G)
    (hrate : G' ≤ -(c * (1 + r)) * G) (hrx : 1 - r ≤ x) (hxq : x ≤ x0 * q) :
    G' ≤ -(c * (2 - x0 * q)) * G := by
  have h1 : 2 - x0 * q ≤ 1 + r := by linarith
  have h2 : c * G * (2 - x0 * q) ≤ c * G * (1 + r) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hG)
  nlinarith

end E37P16

#print axioms E37P16.centred_sq_identity
#print axioms E37P16.centred_stretch_le
#print axioms E37P16.centred_stationary
#print axioms E37P16.centred_sharp
#print axioms E37P16.A_ge_of_gap
#print axioms E37P16.dissipation_rate
#print axioms E37P16.one_sub_sqrt_le
#print axioms E37P16.rate_from_centred
