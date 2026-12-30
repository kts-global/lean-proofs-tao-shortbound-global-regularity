import Mathlib

open Set
open scoped Real

namespace E37P13

theorem env_small {R2 z C : ℝ} (hR : 0 ≤ R2) (hC : 0 ≤ C) (hz0 : 0 ≤ z) (hCR : C * R2 ≤ 1) :
    (R2 - z) * Real.exp (C * z) ≤ R2 := by
  have h1 : 1 - C * z ≤ Real.exp (-(C * z)) := by
    have := Real.add_one_le_exp (-(C * z))
    linarith
  have h2 : R2 - z ≤ R2 * Real.exp (-(C * z)) := by
    have h3 : R2 * (1 - C * z) ≤ R2 * Real.exp (-(C * z)) := mul_le_mul_of_nonneg_left h1 hR
    have h4 : C * R2 * z ≤ 1 * z := mul_le_mul_of_nonneg_right hCR hz0
    nlinarith
  have h5 : Real.exp (-(C * z)) * Real.exp (C * z) = 1 := by
    rw [← Real.exp_add]; simp
  calc (R2 - z) * Real.exp (C * z) ≤ (R2 * Real.exp (-(C * z))) * Real.exp (C * z) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = R2 := by rw [mul_assoc, h5, mul_one]

theorem env_general {R2 z C : ℝ} (hC : 0 < C) :
    (R2 - z) * Real.exp (C * z) ≤ Real.exp (C * R2 - 1) / C := by
  rw [le_div_iff₀ hC]
  have h1 : C * (R2 - z) ≤ Real.exp (C * (R2 - z) - 1) := by
    have := Real.add_one_le_exp (C * (R2 - z) - 1)
    linarith
  have h2 : C * R2 - 1 = (C * (R2 - z) - 1) + C * z := by ring
  have h3 : (R2 - z) * Real.exp (C * z) * C = (C * (R2 - z)) * Real.exp (C * z) := by ring
  rw [h3, h2, Real.exp_add]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem env_low_half {m z C : ℝ} (hm : 0 ≤ m) (hz0 : 0 ≤ z) (hzm : z ≤ m) (hC : 0 ≤ C) (hCm : 1 ≤ C * m) :
    (2 * m - z) * Real.exp (C * z) ≤ m * Real.exp (C * m) := by
  have hd0 : 0 ≤ m - z := by linarith
  have h1 : m + (m - z) ≤ m * Real.exp (C * (m - z)) := by
    have h2 := Real.add_one_le_exp (C * (m - z))
    have h3 : m * (C * (m - z) + 1) ≤ m * Real.exp (C * (m - z)) := mul_le_mul_of_nonneg_left h2 hm
    have h4 : 1 * (m - z) ≤ C * m * (m - z) := mul_le_mul_of_nonneg_right hCm hd0
    nlinarith
  have e1 : Real.exp (C * z) * Real.exp (C * (m - z)) = Real.exp (C * m) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 * m - z) * Real.exp (C * z) = (m + (m - z)) * Real.exp (C * z) := by ring
    _ ≤ (m * Real.exp (C * (m - z))) * Real.exp (C * z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = m * (Real.exp (C * z) * Real.exp (C * (m - z))) := by ring
    _ = m * Real.exp (C * m) := by rw [e1]

theorem env_low {R2 z C : ℝ} (hR : 0 ≤ R2) (hz0 : 0 ≤ z) (hz : z ≤ R2 / 2) (hC : 0 ≤ C) (hCR : 2 ≤ C * R2) :
    (R2 - z) * Real.exp (C * z) ≤ R2 / 2 * Real.exp (C * R2 / 2) := by
  have h := env_low_half (m := R2 / 2) (z := z) (C := C) (by linarith) hz0 hz hC (by linarith)
  have e1 : 2 * (R2 / 2) = R2 := by ring
  have e2 : C * (R2 / 2) = C * R2 / 2 := by ring
  rw [e1, e2] at h
  exact h

def envSet (C R2 : ℝ) : Set ℝ := {y | ∃ z ∈ Icc (0 : ℝ) (R2 / 2), y = (R2 - z) * Real.exp (C * z)}

noncomputable def env (C R2 : ℝ) : ℝ := sSup (envSet C R2)

theorem envSet_nonempty {C R2 : ℝ} (hR : 0 ≤ R2) : (envSet C R2).Nonempty :=
  ⟨(R2 - 0) * Real.exp (C * 0), 0, ⟨le_rfl, by linarith⟩, rfl⟩

theorem envSet_bdd {C R2 : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) : BddAbove (envSet C R2) := by
  refine ⟨R2 * Real.exp (C * (R2 / 2)), ?_⟩
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz1 hC)) (Real.exp_pos _).le hR

theorem le_env {C R2 z : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) (hz : z ∈ Icc (0 : ℝ) (R2 / 2)) :
    (R2 - z) * Real.exp (C * z) ≤ env C R2 :=
  le_csSup (envSet_bdd hC hR) ⟨z, hz, rfl⟩

theorem env_nonneg {C R2 : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) : 0 ≤ env C R2 := by
  have h := le_env (C := C) (R2 := R2) (z := 0) hC hR ⟨le_rfl, by linarith⟩
  simp at h
  linarith

theorem env_mono {C C' R2 R2' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') (hR : 0 ≤ R2) (hRR : R2 ≤ R2') :
    env C R2 ≤ env C' R2' := by
  apply csSup_le (envSet_nonempty hR)
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  have hz1' : z ≤ R2' / 2 := by linarith
  refine le_trans ?_ (le_env (le_trans hC hCC) (le_trans hR hRR) ⟨hz0, hz1'⟩)
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC hz0)) (Real.exp_pos _).le (by linarith)

theorem env_le_small {C R2 : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) (h : C * R2 ≤ 1) : env C R2 ≤ R2 := by
  apply csSup_le (envSet_nonempty hR)
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  exact env_small hR hC hz0 h

theorem env_le_exp {C R2 : ℝ} (hC : 0 < C) (hR : 0 ≤ R2) : env C R2 ≤ Real.exp (C * R2 - 1) / C := by
  apply csSup_le (envSet_nonempty hR)
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  exact env_general hC

theorem env_le_large {C R2 : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) (h : 2 ≤ C * R2) :
    env C R2 ≤ R2 / 2 * Real.exp (C * R2 / 2) := by
  apply csSup_le (envSet_nonempty hR)
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  exact env_low hR hz0 hz1 hC h

end E37P13

#print axioms E37P13.env_small
#print axioms E37P13.env_general
#print axioms E37P13.env_low_half
#print axioms E37P13.env_low
#print axioms E37P13.env_nonneg
#print axioms E37P13.env_mono
#print axioms E37P13.env_le_small
#print axioms E37P13.env_le_exp
#print axioms E37P13.env_le_large
