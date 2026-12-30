import Mathlib

open Real Set

namespace E37P19

theorem pow4_lt' {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a ^ 4 < b ^ 4 := by
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  nlinarith [sq_nonneg a, sq_nonneg b]

theorem quartic_cert (v : ℝ) : v ^ 4 - 4 * v + 3 = (v - 1) ^ 2 * (v ^ 2 + 2 * v + 3) := by ring

theorem four_mul_sub_one_le {v : ℝ} (_hv : 0 ≤ v) : 4 * (v - 1) ≤ v ^ 4 - 1 := by
  have h3 : 0 ≤ v ^ 2 + 2 * v + 3 := by nlinarith [sq_nonneg (v + 1)]
  have h := mul_nonneg (sq_nonneg (v - 1)) h3
  have hc := quartic_cert v
  linarith

theorem barrier_production {e S Q P M : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hfield : (e * S) ^ 4 ≤ (P / M) * Q ^ 4) :
    e * S - Q ≤ Q * (P - M) / (4 * M) := by
  have hPM : 0 ≤ P / M := div_nonneg hP hM.le
  set v : ℝ := Real.sqrt (Real.sqrt (P / M)) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv4 : v ^ 4 = P / M := by
    have h1 : v ^ 2 = Real.sqrt (P / M) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (P / M) ^ 2 = P / M := Real.sq_sqrt hPM
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = P / M := by rw [h1, h2]
  have hvQ : 0 ≤ v * Q := mul_nonneg hv0 hQ
  have hle : e * S ≤ v * Q := by
    by_contra hlt
    push Not at hlt
    have := pow4_lt' hvQ hlt
    have h4 : (v * Q) ^ 4 = (P / M) * Q ^ 4 := by rw [mul_pow, hv4]
    linarith
  have h4v := four_mul_sub_one_le hv0
  rw [hv4] at h4v
  have hPM1 : P / M - 1 = (P - M) / M := by field_simp
  rw [hPM1] at h4v
  have step : Q * (v - 1) ≤ Q * ((P - M) / M / 4) := by
    apply mul_le_mul_of_nonneg_left _ hQ
    linarith
  have e1 : Q * ((P - M) / M / 4) = Q * (P - M) / (4 * M) := by
    field_simp
  calc e * S - Q ≤ v * Q - Q := by linarith
    _ = Q * (v - 1) := by ring
    _ ≤ Q * ((P - M) / M / 4) := step
    _ = Q * (P - M) / (4 * M) := e1

theorem barrier_Pderiv {e S Q P M : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hfield : (e * S) ^ 4 ≤ (P / M) * Q ^ 4) :
    2 * (e * S - Q) ≤ Q * (P - M) / (2 * M) := by
  have h := barrier_production hM hP hQ hfield
  have e1 : Q * (P - M) / (2 * M) = 2 * (Q * (P - M) / (4 * M)) := by
    field_simp
    ring
  rw [e1]
  linarith

theorem barrier_boundary {e S Q P M : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hfield : (e * S) ^ 4 ≤ (P / M) * Q ^ 4) (hPM : P = M) :
    e * S - Q ≤ 0 := by
  have h := barrier_production hM hP hQ hfield
  rw [hPM] at h
  simpa using h

#print axioms quartic_cert
#print axioms four_mul_sub_one_le
#print axioms barrier_production
#print axioms barrier_Pderiv
#print axioms barrier_boundary

end E37P19
