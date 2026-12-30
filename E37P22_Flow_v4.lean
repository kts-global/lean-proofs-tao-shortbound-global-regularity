import E37P30_Wiener_v1
import E37P21_Gradient_v2
import E37P21_Physical_v3

set_option autoImplicit false

open MeasureTheory Set
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open OpenObligations.Torus.Scaling
open scoped BigOperators Real

namespace E37P22

structure Fam (ν : ℝ) (a : Field) (Kw : ℝ) (w : ℝ → Field) : Prop where
  mild : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a w
  grad : ∀ t : ℝ, 0 ≤ t → gradSq (w t) ≤ Kw
  eng : ∀ t : ℝ, 0 ≤ t → E37P20.eng (w t) ≤ E37P20.eng a
  intG : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, gradSq (w s) ≤ E37P20.eng a / (2 * ν)
  intH : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, lapSq (w s)
    ≤ gradSq a / ν + 3 * Kw ^ 2 * E37P20.eng a / (32 * π ^ 2 * ν ^ 5)

theorem family {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (a : Field) (hs : ∀ r, InHs r a)
    (hd : DivFree a) (hr : IsRealField a)
    (hsmall : E37P20.eng a * gradSq a ≤ θ ^ 4 * (144 * π ^ 2) * ν ^ 4) :
    ∃ w : ℝ → Field, Fam ν a (gradSq a *
      Real.exp (3 * (E37P20.eng a * gradSq a) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))) w := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  set b₀ : Field := fscale ν⁻¹ a with hb0
  have hbs : ∀ r, InHs r b₀ := fun r => inHs_fscale r ν⁻¹ a (hs r)
  have hbd : DivFree b₀ := fun k => by
    have : (∑ i, (k i : ℂ) * (b₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * a k i := by
      simp only [hb0, fscale]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hd k, mul_zero]
  have hbr : IsRealField b₀ := fun k i => by
    show ((ν⁻¹ : ℝ) : ℂ) * a (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * a k i)
    rw [hr k i, star_mul']
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
  have eE : E37P20.eng b₀ = (ν⁻¹) ^ 2 * E37P20.eng a := E37P20.eng_fscale _ _
  have eG : gradSq b₀ = (ν⁻¹) ^ 2 * gradSq a := E37P20.gradSq_fscale _ _
  have hprod : E37P20.eng b₀ * gradSq b₀ ≤ θ ^ 4 * (144 * π ^ 2) := by
    rw [eE, eG]
    have h := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ (ν⁻¹) ^ 4 by positivity)
    refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq ?_))
    have hne := hν.ne'
    field_simp
  have hθ4 : θ ^ 4 < 1 := pow_lt_one₀ hθ hθ1 (by norm_num)
  have hlt : E37P20.eng b₀ * gradSq b₀ < 144 * π ^ 2 := by
    refine lt_of_le_of_lt hprod ?_
    have : (0:ℝ) < 144 * π ^ 2 := by positivity
    calc θ ^ 4 * (144 * π ^ 2) < 1 * (144 * π ^ 2) := mul_lt_mul_of_pos_right hθ4 this
      _ = 144 * π ^ 2 := one_mul _
  obtain ⟨b, hb⟩ := E37P20.global_of_region hbs hbd hbr hlt
  set w : ℝ → Field := fun t => fscale ν (b (ν * t)) with hw
  have ha : fscale ν b₀ = a := by
    funext k i
    simp only [hb0, fscale]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hν.ne', Complex.ofReal_one, one_mul]
  have hmild : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a w := by
    intro T hT
    have h := mild_scale_up 2 ν T hν hT b₀ b (hb (ν * T) (mul_nonneg hν.le hT))
    rwa [ha] at h
  set Kw : ℝ := gradSq a * Real.exp (3 * (E37P20.eng a * gradSq a) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) with hKw
  have eexp : 3 * (E37P20.eng b₀ * gradSq b₀) / (512 * π ^ 2 * (1 - θ))
      = 3 * (E37P20.eng a * gradSq a) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)) := by
    rw [eE, eG]
    have hne := hν.ne'
    have h1θ : 1 - θ ≠ 0 := by linarith
    field_simp
  have hgrad : ∀ t : ℝ, 0 ≤ t → gradSq (w t) ≤ Kw := by
    intro t ht
    have hT : 0 ≤ ν * t := mul_nonneg hν.le ht
    have h := E37P20.gradSq_bound_strict hbs (hb _ hT) hbd hbr hT hθ hθ1 hprod (ν * t) ⟨hT, le_rfl⟩
    rw [eexp, eG] at h
    have e : gradSq (w t) = ν ^ 2 * gradSq (b (ν * t)) := E37P20.gradSq_fscale _ _
    rw [e]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg ν)).trans (le_of_eq ?_)
    rw [hKw]
    have hne := hν.ne'
    field_simp
  have heng : ∀ t : ℝ, 0 ≤ t → E37P20.eng (w t) ≤ E37P20.eng a := by
    intro t ht
    have hT : 0 ≤ ν * t := mul_nonneg hν.le ht
    have h := (eng_mild_one (hb _ hT) hbd hbr hT).1
    have e : E37P20.eng (w t) = ν ^ 2 * E37P20.eng (b (ν * t)) := E37P20.eng_fscale _ _
    rw [e]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg ν)).trans (le_of_eq ?_)
    rw [eE]
    have hne := hν.ne'
    field_simp
  have hintG : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, gradSq (w s) ≤ E37P20.eng a / (2 * ν) := by
    intro T hT
    have hT' : 0 ≤ ν * T := mul_nonneg hν.le hT
    have h := (eng_mild_one (hb _ hT') hbd hbr hT').2
    have e : ∀ s, gradSq (w s) = ν ^ 2 * (fun r => gradSq (b r)) (ν * s) := fun s => E37P20.gradSq_fscale _ _
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun r => gradSq (b r)) hν.ne',
      mul_zero, smul_eq_mul, ← mul_assoc]
    have e2 : ν ^ 2 * ν⁻¹ = ν := by
      have hne := hν.ne'
      field_simp
    rw [e2]
    refine (mul_le_mul_of_nonneg_left h hν.le).trans (le_of_eq ?_)
    rw [eE]
    have hne := hν.ne'
    field_simp
  refine ⟨w, hmild, hgrad, heng, hintG, fun T hT => ?_⟩
  obtain ⟨iH, iS, hbal⟩ := gradient_balance hT hν (hmild T hT) hd hr
  have hmono : ∫ s in (0:ℝ)..T, stretching (w s) ≤ ∫ s in (0:ℝ)..T,
      (ν / 2 * lapSq (w s) + (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3)) * gradSq (w s)) := by
    have hsm := (hmild T hT)
    have hD : ∀ n, E35P3R.DiffN T n w := fun n => E35P3S.diffN_u ν T hν hT a hs w hsm n
    have hreg : E35P3R.Reg T w := E35P3R.DiffN.reg T 0 (hD 0)
    have hgc : ContinuousOn (fun s => gradSq (w s)) (Icc 0 T) := by
      obtain ⟨C, _, hbnd⟩ := reg_bnd hreg 0
      have e : ∀ s, gradSq (w s) = ∑' k, waveSq k * modeE (w s) k := fun s => rfl
      simp_rw [e]
      obtain ⟨C1, C10, hb1⟩ := reg_bnd hreg 1
      refine continuousOn_tsum (u := fun k => C1 * C1 * w4 k) (fun k => ?_) (summable_w4.mul_left _)
        (fun k s hs' => ?_)
      · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((hreg.2 k i).norm.pow 2))
      · have hE0 : 0 ≤ modeE (w s) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (waveSq_nn k) hE0)]
        have h1 : modeE (w s) k ≤ Af (w s) k ^ 2 := by
          unfold modeE Af
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          nlinarith [norm_nonneg (w s k 0), norm_nonneg (w s k 1), norm_nonneg (w s k 2),
            mul_nonneg (norm_nonneg (w s k 0)) (norm_nonneg (w s k 1)),
            mul_nonneg (norm_nonneg (w s k 1)) (norm_nonneg (w s k 2)),
            mul_nonneg (norm_nonneg (w s k 0)) (norm_nonneg (w s k 2))]
        have h2 := hb1 s hs' k
        rw [pow_one] at h2
        have h3 := pow_le_pow_left₀ (mul_nonneg (kap_nn k) (Af_nn _ _)) h2 2
        have h4 : w4 k ^ 2 ≤ w4 k := by
          rw [pow_two]
          exact mul_le_of_le_one_right (w4_nn k) (w4_le_one k)
        calc waveSq k * modeE (w s) k ≤ waveSq k * Af (w s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (waveSq_nn k)
          _ = (kap k * Af (w s) k) ^ 2 := by rw [mul_pow, kap_sq]
          _ ≤ (C1 * w4 k) ^ 2 := h3
          _ = C1 * C1 * w4 k ^ 2 := by ring
          _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
    have i1 : IntervalIntegrable (fun s => ν / 2 * lapSq (w s)) volume 0 T := iH.const_mul _
    have i2 : IntervalIntegrable (fun s => (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3)) * gradSq (w s)) volume 0 T :=
      (continuousOn_const.mul hgc).intervalIntegrable_of_Icc hT
    refine intervalIntegral.integral_mono_on hT iS (i1.add i2) (fun s hs' => ?_)
    have hs1 : ν * s ∈ Icc 0 (ν * T) :=
      ⟨mul_nonneg hν.le hs'.1, mul_le_mul_of_nonneg_left hs'.2 hν.le⟩
    obtain ⟨g1, g2, g3⟩ := E37P20.field_facts hbs (hb (ν * T) (mul_nonneg hν.le hT)) hbd hbr hs1
    have f1 : InHs 3 (w s) := inHs_fscale 3 ν _ g1
    have f2 : DivFree (w s) := fscale_divFree ν g2
    have f3 : IsRealField (w s) := fscale_real ν g3
    refine (young_S f1 f2 f3 hν).trans ?_
    have hG0 : 0 ≤ gradSq (w s) := tsum_nonneg fun k =>
      mul_nonneg (waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hGK := hgrad s hs'.1
    have h3 : gradSq (w s) ^ 3 ≤ Kw ^ 2 * gradSq (w s) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG0 hGK 2) hG0
    have h4 : 3 * gradSq (w s) ^ 3 / (32 * π ^ 2 * ν ^ 3)
        ≤ 3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3) * gradSq (w s) := by
      have e4 : 3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3) * gradSq (w s) = 3 * (Kw ^ 2 * gradSq (w s)) / (32 * π ^ 2 * ν ^ 3) := by ring
      rw [e4]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
    have e : ν * lapSq (w s) / 2 = ν / 2 * lapSq (w s) := by ring
    linarith
  have i1 : IntervalIntegrable (fun s => ν / 2 * lapSq (w s)) volume 0 T := iH.const_mul _
  have hIH : 0 ≤ ∫ s in (0:ℝ)..T, lapSq (w s) := intervalIntegral.integral_nonneg hT fun s _ =>
    tsum_nonneg fun k => mul_nonneg (pow_nonneg (waveSq_nn k) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have i2 : IntervalIntegrable (fun s => (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3)) * gradSq (w s)) volume 0 T := by
    have hD : ∀ n, E35P3R.DiffN T n w := fun n => E35P3S.diffN_u ν T hν hT a hs w (hmild T hT) n
    have hreg : E35P3R.Reg T w := E35P3R.DiffN.reg T 0 (hD 0)
    obtain ⟨C1, C10, hb1⟩ := reg_bnd hreg 1
    refine (continuousOn_const.mul ?_).intervalIntegrable_of_Icc hT
    have e : ∀ s, gradSq (w s) = ∑' k, waveSq k * modeE (w s) k := fun s => rfl
    simp_rw [e]
    refine continuousOn_tsum (u := fun k => C1 * C1 * w4 k) (fun k => ?_) (summable_w4.mul_left _)
      (fun k s hs' => ?_)
    · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((hreg.2 k i).norm.pow 2))
    · have hE0 : 0 ≤ modeE (w s) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (waveSq_nn k) hE0)]
      have h1 : modeE (w s) k ≤ Af (w s) k ^ 2 := by
        unfold modeE Af
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (w s k 0), norm_nonneg (w s k 1), norm_nonneg (w s k 2),
          mul_nonneg (norm_nonneg (w s k 0)) (norm_nonneg (w s k 1)),
          mul_nonneg (norm_nonneg (w s k 1)) (norm_nonneg (w s k 2)),
          mul_nonneg (norm_nonneg (w s k 0)) (norm_nonneg (w s k 2))]
      have h2 := hb1 s hs' k
      rw [pow_one] at h2
      have h3 := pow_le_pow_left₀ (mul_nonneg (kap_nn k) (Af_nn _ _)) h2 2
      have h4 : w4 k ^ 2 ≤ w4 k := by
        rw [pow_two]
        exact mul_le_of_le_one_right (w4_nn k) (w4_le_one k)
      calc waveSq k * modeE (w s) k ≤ waveSq k * Af (w s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (waveSq_nn k)
        _ = (kap k * Af (w s) k) ^ 2 := by rw [mul_pow, kap_sq]
        _ ≤ (C1 * w4 k) ^ 2 := h3
        _ = C1 * C1 * w4 k ^ 2 := by ring
        _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hGa : 0 ≤ gradSq (w T) := tsum_nonneg fun k =>
    mul_nonneg (waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hKc : 0 ≤ 3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3) := by positivity
  have h5 := mul_le_mul_of_nonneg_left (hintG T hT) hKc
  have h6 : ν * (∫ s in (0:ℝ)..T, lapSq (w s))
      ≤ gradSq a + 2 * (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3) * (E37P20.eng a / (2 * ν))) := by
    linarith
  have h7 : (∫ s in (0:ℝ)..T, lapSq (w s))
      ≤ (gradSq a + 2 * (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3) * (E37P20.eng a / (2 * ν)))) / ν := by
    rw [le_div_iff₀ hν, mul_comm]
    exact h6
  refine h7.trans (le_of_eq ?_)
  have hne := hν.ne'
  have hp := Real.pi_pos.ne'
  field_simp

end E37P22

#print axioms E37P22.family
