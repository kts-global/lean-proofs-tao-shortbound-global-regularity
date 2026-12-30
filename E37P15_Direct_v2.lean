import E37_WhatSurvives
import E37P15_Young_v2

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def Zlat : ℝ := ∑' k : Mode, if k = 0 then (0 : ℝ) else ((modeSq k)⁻¹) ^ 2
def cDir : ℝ := Zlat / (16 * π ^ 4)
def aEu (f : Field) (j : Mode) : ℝ := Real.sqrt (modeE f j)
def bC (f : Field) (a : Fin 3) (m : Mode) : ℝ := 2 * π * Real.sqrt (modeSq m) * ‖f m a‖
def uInv (j : Mode) : ℝ := if j = 0 then 0 else (modeSq j)⁻¹
def vW (f : Field) (j : Mode) : ℝ := modeSq j * aEu f j

lemma modeSq_nonneg' (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma one_le_modeSq' {k : Mode} (hk : k ≠ 0) : (1 : ℝ) ≤ modeSq k := by
  have hex : ∃ i, k i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by
    have h := Int.one_le_abs hi
    have h' : (1 : ℝ) ≤ |((k i : ℤ) : ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs ((k i : ℤ) : ℝ)]
  calc (1 : ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := h1
    _ ≤ modeSq k := by
      unfold modeSq
      exact Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)

lemma waveSq_eq' (k : Mode) : waveSq k = 4 * π ^ 2 * modeSq k := by
  first | rfl | (unfold waveSq; ring)

lemma Zterm_le (k : Mode) :
    (if k = 0 then (0 : ℝ) else ((modeSq k)⁻¹) ^ 2) ≤ 4 * (1 + modeSq k) ^ (-(2 : ℝ)) := by
  have hm0 := modeSq_nonneg' k
  by_cases hk : k = 0
  · rw [if_pos hk]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  · rw [if_neg hk]
    have h1 := one_le_modeSq' hk
    have hm : 0 < modeSq k := by linarith
    have e : (1 + modeSq k) ^ (-(2 : ℝ)) = ((1 + modeSq k) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
    rw [e, inv_pow, ← one_div, ← one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma Zlat_summable : Summable (fun k : Mode => if k = 0 then (0 : ℝ) else ((modeSq k)⁻¹) ^ 2) := by
  have h := (OpenObligations.Torus.K2.summable_weight_inv 2 (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun k => ?_) Zterm_le h
  by_cases hk : k = 0
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact sq_nonneg _

lemma uInv_sq_eq : (fun j => uInv j ^ 2) = fun j : Mode => if j = 0 then (0 : ℝ) else ((modeSq j)⁻¹) ^ 2 := by
  funext j
  unfold uInv
  split_ifs <;> simp

lemma dot_le (f : Field) (j m : Mode) :
    ‖∑ i, f j i * (((m i : ℤ)) : ℂ)‖ ≤ aEu f j * Real.sqrt (modeSq m) := by
  have h1 : ‖∑ i, f j i * (((m i : ℤ)) : ℂ)‖ ≤ ∑ i, ‖f j i‖ * |((m i : ℤ) : ℝ)| := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul]
    congr 1
    first | simp | exact Complex.norm_intCast _ | exact Complex.abs_intCast _
  have h2 : (∑ i, ‖f j i‖ * |((m i : ℤ) : ℝ)|) ^ 2 ≤ modeE f j * modeSq m := by
    calc (∑ i, ‖f j i‖ * |((m i : ℤ) : ℝ)|) ^ 2
        ≤ (∑ i, ‖f j i‖ ^ 2) * ∑ i, |((m i : ℤ) : ℝ)| ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = modeE f j * modeSq m := by
          unfold modeE modeSq
          simp only [sq_abs]
  have h3 : (∑ i, ‖f j i‖ * |((m i : ℤ) : ℝ)|) ≤ Real.sqrt (modeE f j * modeSq m) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have h4 : Real.sqrt (modeE f j * modeSq m) = aEu f j * Real.sqrt (modeSq m) := by
    unfold aEu
    exact Real.sqrt_mul (modeE_nn f j) _
  linarith

lemma nonlin_eq (f : Field) (k : Mode) (a : Fin 3) :
    nonlin f k a = (2 * π * Complex.I) *
      ∑' j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a := by
  first
    | rfl
    | (simp only [nonlin, tsum_mul_left])
    | (unfold nonlin; simp only [tsum_mul_left])
    | (unfold nonlin; simp only [tsum_mul_left]; ring_nf)

lemma norm_two_pi_I : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
  first
    | (simp [Real.pi_pos.le])
    | (rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num)

lemma nonlin_norm_le (f : Field) (k : Mode) (a : Fin 3)
    (hs : Summable (fun j => aEu f j * bC f a (k - j))) :
    ‖nonlin f k a‖ ≤ ∑' j, aEu f j * bC f a (k - j) := by
  set T : Mode → ℂ := fun j => (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a with hT
  have hterm : ∀ j, 2 * π * ‖T j‖ ≤ aEu f j * bC f a (k - j) := by
    intro j
    have h1 := dot_le f j (k - j)
    have h2 : ‖T j‖ ≤ (aEu f j * Real.sqrt (modeSq (k - j))) * ‖f (k - j) a‖ := by
      show ‖(∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : aEu f j * bC f a (k - j) = 2 * π * ((aEu f j * Real.sqrt (modeSq (k - j))) * ‖f (k - j) a‖) := by
      unfold bC; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hS2 : Summable (fun j => 2 * π * ‖T j‖) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm hs
  have hS : Summable (fun j => ‖T j‖) :=
    (summable_mul_left_iff (by positivity : (2 * π) ≠ 0)).1 hS2
  rw [nonlin_eq, norm_mul, norm_two_pi_I]
  calc 2 * π * ‖∑' j, T j‖ ≤ 2 * π * ∑' j, ‖T j‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hS) (by positivity)
    _ = ∑' j, 2 * π * ‖T j‖ := (tsum_mul_left).symm
    _ ≤ ∑' j, aEu f j * bC f a (k - j) := hS2.tsum_le_tsum hterm hs

lemma aEu_l1 {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) :
    Summable (aEu f) ∧ (∑' j, aEu f j) ^ 2 ≤ Zlat * (lapSq f / (16 * π ^ 4)) := by
  have hne : (16 * π ^ 4 : ℝ) ≠ 0 := by positivity
  have hu0 : ∀ j, 0 ≤ uInv j := by
    intro j; unfold uInv; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (modeSq_nonneg' j)
  have hv0 : ∀ j, 0 ≤ vW f j := fun j => mul_nonneg (modeSq_nonneg' j) (Real.sqrt_nonneg _)
  have hu2 : Summable (fun j => uInv j ^ 2) := by rw [uInv_sq_eq]; exact Zlat_summable
  have hvsq' : ∀ j, 16 * π ^ 4 * vW f j ^ 2 = waveSq j ^ 2 * modeE f j := by
    intro j
    unfold vW aEu
    rw [mul_pow, Real.sq_sqrt (modeE_nn f j), waveSq_eq']
    ring
  have hvsq : ∀ j, vW f j ^ 2 = (16 * π ^ 4)⁻¹ * (waveSq j ^ 2 * modeE f j) := by
    intro j
    calc vW f j ^ 2 = (16 * π ^ 4)⁻¹ * (16 * π ^ 4 * vW f j ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (16 * π ^ 4)⁻¹ * (waveSq j ^ 2 * modeE f j) := by rw [hvsq' j]
  have hv2 : Summable (fun j => vW f j ^ 2) :=
    ((lap_split hf2).summable.mul_left (16 * π ^ 4)⁻¹).congr fun j => (hvsq j).symm
  have huv : ∀ j, uInv j * vW f j = aEu f j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp [uInv, aEu, modeE, h0]
    · have hm : modeSq j ≠ 0 := by
        have := one_le_modeSq' hj
        linarith
      unfold uInv vW
      rw [if_neg hj]
      exact inv_mul_cancel_left₀ hm _
  obtain ⟨hs, hle⟩ := E37P15.cs_tsum_sq hu0 hv0 hu2 hv2
  have e : (fun j => uInv j * vW f j) = aEu f := funext huv
  rw [e] at hs hle
  refine ⟨hs, ?_⟩
  have hZ : ∑' j, uInv j ^ 2 = Zlat := by
    unfold Zlat
    exact tsum_congr fun j => by unfold uInv; split_ifs <;> simp
  have hV : ∑' j, vW f j ^ 2 = lapSq f / (16 * π ^ 4) := by
    rw [tsum_congr hvsq, tsum_mul_left]
    unfold lapSq
    ring
  rw [hZ, hV] at hle
  exact hle

lemma gradSum_summable {f : Field} (hf2 : InHs 2 f) :
    Summable (fun m => waveSq m * modeE f m) := by
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have h := (lap_split hf2).summable.mul_left (4 * π ^ 2)⁻¹
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (waveSq_nn m) (modeE_nn f m)) (fun m => ?_) h
  by_cases hm : m = 0
  · subst hm
    have h00 : waveSq (0 : Mode) = 0 := by
      rw [waveSq_eq']
      simp [modeSq]
    rw [h00]
    simp
  · have hw : 4 * π ^ 2 ≤ waveSq m := by
      rw [waveSq_eq']
      nlinarith [one_le_modeSq' hm]
    have hE := modeE_nn f m
    have hw0 := waveSq_nn m
    have hk : 4 * π ^ 2 * (waveSq m * modeE f m) ≤ waveSq m ^ 2 * modeE f m := by
      nlinarith [mul_nonneg (mul_nonneg hw0 hE) (sub_nonneg.2 hw)]
    have := mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hp.le)
    rw [inv_mul_cancel_left₀ hp.ne'] at this
    exact this

lemma bC_sq (f : Field) (a : Fin 3) (m : Mode) : bC f a m ^ 2 = waveSq m * ‖f m a‖ ^ 2 := by
  unfold bC
  rw [waveSq_eq']
  have h := Real.sq_sqrt (modeSq_nonneg' m)
  calc (2 * π * Real.sqrt (modeSq m) * ‖f m a‖) ^ 2
      = (2 * π) ^ 2 * (Real.sqrt (modeSq m)) ^ 2 * ‖f m a‖ ^ 2 := by ring
    _ = 4 * π ^ 2 * modeSq m * ‖f m a‖ ^ 2 := by rw [h]; ring

lemma bC_sq_summable {f : Field} (hf2 : InHs 2 f) (a : Fin 3) : Summable (fun m => bC f a m ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_) (gradSum_summable hf2)
  rw [bC_sq]
  have : ‖f m a‖ ^ 2 ≤ modeE f m := by
    unfold modeE
    exact Finset.single_le_sum (f := fun a => ‖f m a‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  exact mul_le_mul_of_nonneg_left this (waveSq_nn m)

lemma sum_bC_sq (f : Field) (m : Mode) : ∑ a, bC f a m ^ 2 = waveSq m * modeE f m := by
  simp only [bC_sq]
  unfold modeE
  rw [Finset.mul_sum]

theorem nonlin_sq_le_direct {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ cDir * lapSq f * gradSq f := by
  obtain ⟨hAs, hAl⟩ := aEu_l1 hf2 h0
  have hA0 : ∀ j, 0 ≤ aEu f j := fun j => Real.sqrt_nonneg _
  have hcomp : ∀ a : Fin 3, Summable (fun k => ‖nonlin f k a‖ ^ 2) ∧
      ∑' k, ‖nonlin f k a‖ ^ 2 ≤ (∑' j, aEu f j) ^ 2 * ∑' m, bC f a m ^ 2 := by
    intro a
    have hB0 : ∀ m, 0 ≤ bC f a m := fun m => by unfold bC; positivity
    obtain ⟨hP, hS2, hY⟩ := E37P15.young_l1_l2 hA0 hB0 hAs (bC_sq_summable hf2 a)
    have hpt : ∀ k, ‖nonlin f k a‖ ^ 2 ≤ (∑' j, aEu f j * bC f a (k - j)) ^ 2 := fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (nonlin_norm_le f k a (hP k)) 2
    have hsm : Summable (fun k => ‖nonlin f k a‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => sq_nonneg _) hpt hS2
    exact ⟨hsm, (hsm.tsum_le_tsum hpt hS2).trans hY⟩
  have e1 : ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 = ∑ a, ∑' k, ‖nonlin f k a‖ ^ 2 :=
    Summable.tsum_finsetSum fun a _ => (hcomp a).1
  have e2 : ∑ a, ∑' m, bC f a m ^ 2 = gradSq f := by
    have := (Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
      (f := fun a m => bC f a m ^ 2) fun a _ => bC_sq_summable hf2 a)
    rw [← this]
    unfold gradSq
    exact tsum_congr fun m => sum_bC_sq f m
  calc ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 = ∑ a, ∑' k, ‖nonlin f k a‖ ^ 2 := e1
    _ ≤ ∑ a, (∑' j, aEu f j) ^ 2 * ∑' m, bC f a m ^ 2 := Finset.sum_le_sum fun a _ => (hcomp a).2
    _ = (∑' j, aEu f j) ^ 2 * gradSq f := by rw [← Finset.mul_sum, e2]
    _ ≤ (Zlat * (lapSq f / (16 * π ^ 4))) * gradSq f := mul_le_mul_of_nonneg_right hAl (gradSq_nn f)
    _ = cDir * lapSq f * gradSq f := by unfold cDir; ring

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.Zlat_summable
#print axioms OpenObligations.Torus.Energy.nonlin_norm_le
#print axioms OpenObligations.Torus.Energy.aEu_l1
#print axioms OpenObligations.Torus.Energy.nonlin_sq_le_direct
