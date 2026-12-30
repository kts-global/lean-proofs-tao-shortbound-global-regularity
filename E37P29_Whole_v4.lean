import E37P29_Torus_v1
import E37P22_Decay_v2
import E37P29_Preserve_v2

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open OpenObligations.Torus.Scaling
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce Decay)
open E34P6K10 (Diter Dj)
open scoped BigOperators Real Topology

namespace Jacobs.Geometry.Whole

open E37P22 Jacobs.Geometry.Centred Jacobs.Geometry.Dissipation Jacobs.Geometry.Transfer

lemma eng_galF (b : Fin 3 → ℝ) (t : ℝ) (f : Field) : E37P20.eng (E37P8.galF b t f) = E37P20.eng f := by
  unfold E37P20.eng
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp [modeE, noMean]
  · unfold modeE noMean
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [if_neg hk]
    rw [E37P8.norm_galF_ne b t f hk a]

lemma intH_of_bound {ν Kw : ℝ} (hν : 0 < ν) (a : Field) (hs : ∀ r, InHs r a) (hd : DivFree a)
    (hr : IsRealField a) (w : ℝ → Field) (hmild : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a w)
    (hgrad : ∀ t : ℝ, 0 ≤ t → gradSq (w t) ≤ Kw)
    (hintG : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, gradSq (w s) ≤ E37P20.eng a / (2 * ν)) :
    ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, lapSq (w s)
      ≤ gradSq a / ν + 3 * Kw ^ 2 * E37P20.eng a / (32 * π ^ 2 * ν ^ 5) := fun T hT => by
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
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (E37P22.waveSq_nn k) hE0)]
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
        calc waveSq k * modeE (w s) k ≤ waveSq k * Af (w s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (E37P22.waveSq_nn k)
          _ = (kap k * Af (w s) k) ^ 2 := by rw [mul_pow, kap_sq]
          _ ≤ (C1 * w4 k) ^ 2 := h3
          _ = C1 * C1 * w4 k ^ 2 := by ring
          _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
    have i1 : IntervalIntegrable (fun s => ν / 2 * lapSq (w s)) volume 0 T := iH.const_mul _
    have i2 : IntervalIntegrable (fun s => (3 * Kw ^ 2 / (32 * π ^ 2 * ν ^ 3)) * gradSq (w s)) volume 0 T :=
      (continuousOn_const.mul hgc).intervalIntegrable_of_Icc hT
    refine intervalIntegral.integral_mono_on hT iS (i1.add i2) (fun s hs' => ?_)
    have f1 : InHs 3 (w s) := by
      rcases eq_or_lt_of_le hs'.1 with h | h
      · rw [← h, (hmild T hT).initial]
        exact hs 3
      · exact OpenObligations.Torus.Smooth.K6_smoothing 2 ν T (by norm_num) hν a w (hmild T hT) 3 s ⟨h, hs'.2⟩
    have f2 : DivFree (w s) := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T a w (hmild T hT) hd s hs'
    have f3 : IsRealField (w s) :=
      Jacobs.Geometry.Preserve.real_preserved 2 ν T a w (by norm_num) hν (hmild T hT) hr s hs'
    refine (young_S f1 f2 f3 hν).trans ?_
    have hG0 : 0 ≤ gradSq (w s) := tsum_nonneg fun k =>
      mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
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
    tsum_nonneg fun k => mul_nonneg (pow_nonneg (E37P22.waveSq_nn k) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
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
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (E37P22.waveSq_nn k) hE0)]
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
      calc waveSq k * modeE (w s) k ≤ waveSq k * Af (w s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (E37P22.waveSq_nn k)
        _ = (kap k * Af (w s) k) ^ 2 := by rw [mul_pow, kap_sq]
        _ ≤ (C1 * w4 k) ^ 2 := h3
        _ = C1 * C1 * w4 k ^ 2 := by ring
        _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hGa : 0 ≤ gradSq (w T) := tsum_nonneg fun k =>
    mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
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

theorem family' {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (a : Field) (hs : ∀ r, InHs r a)
    (hd : DivFree a) (hr : IsRealField a)
    (hsmall : E37P20.eng a * gradSq a ≤ θ ^ 4 * P1 ν) :
    ∃ w : ℝ → Field, Fam ν a (gradSq a * Gb θ) w := by
  have gb0 : 0 ≤ Gb θ := le_trans zero_le_one (one_le_Gb θ)
  have G0 := gradSq_nn a
  have E0 : 0 ≤ E37P20.eng a := E37P20.eng_nonneg a
  by_cases hz : E37P20.eng a * gradSq a = 0
  · obtain ⟨w, F⟩ := E37P22.family (ν := ν) (θ := 0) hν le_rfl zero_lt_one a hs hd hr
      (by rw [hz]; positivity)
    have e : gradSq a * Real.exp (3 * (E37P20.eng a * gradSq a) / (512 * π ^ 2 * ν ^ 4 * (1 - 0)))
        = gradSq a := by
      rw [hz]; simp
    rw [e] at F
    have le1 : gradSq a ≤ gradSq a * Gb θ := le_mul_of_one_le_right G0 (one_le_Gb θ)
    refine ⟨w, F.mild, fun t ht => (F.grad t ht).trans le1, F.eng, F.intG, fun T hT => ?_⟩
    refine (F.intH T hT).trans (add_le_add le_rfl ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G0 le1 2) (by norm_num)) E0
  have pos : 0 < E37P20.eng a * gradSq a := lt_of_le_of_ne (mul_nonneg E0 G0) (Ne.symm hz)
  have θ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθ with h | h
    · rw [← h] at hsmall
      simp at hsmall
      linarith
    · exact h
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, b = E37P8.meanB a := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0 : Field, v0 = E37P8.galF b 0 a := ⟨_, rfl⟩
  have vm : v0 0 = 0 := by
    funext i
    rw [hv0, hb]
    exact E37P8.galF_meanB_zero hr 0 i
  have vd : DivFree v0 := by rw [hv0]; exact E37P8.divFree_galF hd b 0
  have hD : Data v0 := by
    refine ⟨fun r => ?_, vd, ?_, vm⟩
    · rw [hv0]; exact E37P8.inHs_galF (hs r) b 0
    · rw [hv0]; exact E37P8.real_galF hr b 0
  have eE : total v0 = E37P20.eng a := by
    rw [← Jacobs.Geometry.Agmon.eng_total vm, hv0, eng_galF]
  have eG : gradSq v0 = gradSq a := by rw [hv0]; exact E37P8.gradSq_galF b 0 a
  have h0 : 0 < total v0 := by
    rw [eE]
    exact lt_of_le_of_ne E0 (fun h => hz (by rw [← h, zero_mul]))
  have θ4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ hθ1.le
  have inside : E37P20.eng v0 * gradSq v0 ≤ P1 ν := by
    rw [Jacobs.Geometry.Agmon.eng_total vm, eE, eG]
    exact hsmall.trans (mul_le_of_le_one_left (P1_pos hν).le θ4)
  obtain ⟨v, hv⟩ := global_sharp hν hD.smooth hD.div hD.real inside
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Field, w = fun t => E37P8.galF (fun i => -(b i)) t (v t) := ⟨_, rfl⟩
  have back : E37P8.galF (fun i => -(b i)) 0 v0 = a := by
    funext k i
    rw [hv0, E37P8.galF_time_zero, E37P8.galF_time_zero]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
      push_cast
      ring
    · simp [hk]
  have hmild : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a w := by
    intro T hT
    have g := E37P8.galilean_mild_of_continuous hT (hv T hT) hD.div (fun i => -(b i))
      (E37P8.hs_cont_galF (hv T hT) (fun i => -(b i)))
    rw [back] at g
    rw [hw]; exact g
  have gE : ∀ t : ℝ, gradSq (w t) = gradSq (v t) := fun t => by
    rw [hw]; exact E37P8.gradSq_galF _ t (v t)
  have hgrad : ∀ t : ℝ, 0 ≤ t → gradSq (w t) ≤ gradSq a * Gb θ := by
    intro t ht
    have zI : (0:ℝ) ∈ Icc (0:ℝ) t := left_mem_Icc.2 ht
    have start : total (v 0) * gradSq (v 0) ≤ θ ^ 4 * P1 ν := by
      rw [(hv t ht).initial, eE, eG]; exact hsmall
    have g := grad_bound hν (hv t ht) hD h0 ht zI θ0 hθ1 start t (right_mem_Icc.2 ht)
    rw [(hv t ht).initial, eG] at g
    rw [gE]; exact g
  have heng : ∀ t : ℝ, 0 ≤ t → E37P20.eng (w t) ≤ E37P20.eng a := by
    intro t ht
    have tI : t ∈ Icc (0:ℝ) t := right_mem_Icc.2 ht
    have c := cls_along hν (hv t ht) hD tI
    have e : E37P20.eng (w t) = total (v t) := by
      rw [hw]
      show E37P20.eng (E37P8.galF (fun i => -(b i)) t (v t)) = total (v t)
      rw [eng_galF, Jacobs.Geometry.Agmon.eng_total c.mean]
    rw [e, ← eE]
    exact total_le hν (hv t ht) hD tI
  have hintG : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, gradSq (w s) ≤ E37P20.eng a / (2 * ν) := by
    intro T hT
    have e := energy_along hν (hv T hT) hD (right_mem_Icc.2 hT)
    have nn := total_nn (v T)
    have f : (fun s => gradSq (w s)) = fun s => gradSq (v s) := funext gE
    rw [f, le_div_iff₀ (by positivity), ← eE]
    linarith
  exact ⟨w, hmild, hgrad, heng, hintG, intH_of_bound hν a hs hd hr w hmild hgrad hintG⟩

structure Approx (ν θ : ℝ) (c0 : E → E) where
  L : ℕ → ℝ
  c : ℕ → E → E
  one_le : ∀ n, 1 ≤ L n
  tends : Tendsto L atTop atTop
  sdf : ∀ n, SmoothDivFree (c n)
  per : ∀ n, E37P21.PerL (L n) (c n)
  E1 : ℝ
  G1 : ℝ
  I1 : ℝ
  Q : Fin 3 → ℕ → ℝ
  energy : ∀ n, ∫ x in E37P21.cubeL (L n), ‖c n x‖^2 ≤ E1
  gradb : ∀ n, E37P21.physGL (L n) (c n) ≤ G1
  l1 : ∀ n, ∫ x in E37P21.cubeL (L n), ‖c n x‖ ≤ I1
  high : ∀ n j m, ∫ x in E37P21.cubeL (L n), ‖Diter j m (c n) x‖^2 ≤ Q j m
  small : E1 * G1 ≤ θ^4 * (512 / 3 * π^2) * ν^4
  lim : ∀ x, Tendsto (fun n => c n (x + E37P21.centre (L n))) atTop (𝓝 (c0 x))

namespace Approx

variable {ν θ : ℝ} {c0 : E → E} (A : Approx ν θ c0)

lemma Lpos (n : ℕ) : 0 < A.L n := lt_of_lt_of_le one_pos (A.one_le n)
lemma E1_nn : 0 ≤ A.E1 := le_trans (integral_nonneg fun _ => sq_nonneg _) (A.energy 0)
lemma G1_nn : 0 ≤ A.G1 :=
  le_trans (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (A.gradb 0)
lemma I1_nn : 0 ≤ A.I1 := le_trans (integral_nonneg fun _ => norm_nonneg _) (A.l1 0)
lemma Q_nn (j : Fin 3) (m : ℕ) : 0 ≤ A.Q j m := le_trans (integral_nonneg fun _ => sq_nonneg _) (A.high 0 j m)

noncomputable def c1 (n : ℕ) : E → E := fun x => A.L n • A.c n (A.L n • x)
noncomputable def a (n : ℕ) : Field := coeff (A.c1 n)

lemma datum (n : ℕ) : (∀ r, InHs r (A.a n)) ∧ DivFree (A.a n) ∧ IsRealField (A.a n) ∧ synth (A.a n) = A.c1 n ∧
    E37P20.eng (A.a n) ≤ (A.L n)⁻¹ * A.E1 ∧ gradSq (A.a n) ≤ A.L n * A.G1 ∧ Af (A.a n) 0 ≤ 3 * A.I1 ∧
    SmoothDivFree (A.c1 n) ∧ Clay.NavierStokes.PeriodicDatum (A.c1 n) := by
  have hL := A.Lpos n
  obtain ⟨u1, u2, uE, uG⟩ := E37P21.unit_quantities hL (A.c n) (A.sdf n) (A.per n)
  change SmoothDivFree (A.c1 n) at u1
  change Clay.NavierStokes.PeriodicDatum (A.c1 n) at u2
  change E37P21.physE (A.c1 n) = (A.L n)⁻¹ * E37P21.physEL (A.L n) (A.c n) at uE
  change E37P21.physG (A.c1 n) = (A.L n) * E37P21.physGL (A.L n) (A.c n) at uG
  obtain ⟨s1, s2, s3, s4⟩ := E34P6.k10_clay E34P6.K10_proved (A.c1 n) u1 u2
  have hnm : noMean (A.a n) = noMean (coeff (E34P4.shiftMean (A.c1 n))) := by
    funext k i
    unfold noMean a
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]
      rw [E34P4.coeff_shiftMean_ne (A.c1 n) k hk i]
  have hE : E37P20.eng (A.a n) = E37P21.physE (A.c1 n) := by
    rw [← E37P21.eng_coeff u1 u2]
    unfold E37P20.eng
    rw [hnm]
  have hG : gradSq (A.a n) = E37P21.physG (A.c1 n) := by
    rw [← E37P21.gradSq_coeff u1 u2, ← gradSq_noMean (A.a n), hnm, gradSq_noMean]
  have hEle : E37P21.physEL (A.L n) (A.c n) ≤ A.E1 :=
    le_trans (E37P21.var_le hL (A.c n) (A.sdf n).1.continuous) (A.energy n)
  refine ⟨s1, s2, s3, s4, ?_, ?_, ?_, u1, u2⟩
  · rw [hE, uE]
    exact mul_le_mul_of_nonneg_left hEle (inv_nonneg.2 hL.le)
  · rw [hG, uG]
    exact mul_le_mul_of_nonneg_left (A.gradb n) hL.le
  · have h : ∀ i : Fin 3, ‖A.a n 0 i‖ ≤ A.I1 := by
      intro i
      have e1 : A.a n 0 i = ((∫ x in E34P4.cube, (A.c1 n x) i : ℝ) : ℂ) := by
        unfold a coeff
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp
      have e2 : ∫ x in E34P4.cube, ‖A.c1 n x‖ = (A.L n)⁻¹ ^ 2 * ∫ x in E37P21.cubeL (A.L n), ‖A.c n x‖ := by
        have e : ∀ x, ‖A.c1 n x‖ = A.L n * (fun y => ‖A.c n y‖) (A.L n • x) := fun x => by
          show ‖A.L n • A.c n (A.L n • x)‖ = A.L n * ‖A.c n (A.L n • x)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
        simp_rw [e]
        rw [integral_const_mul, E37P21.cube_scale_integral hL (fun y => ‖A.c n y‖), smul_eq_mul]
        have hne := hL.ne'
        field_simp
      have hc1 : Continuous (A.c1 n) := u1.1.continuous
      have h3 : ‖∫ x in E34P4.cube, (A.c1 n x) i‖ ≤ ∫ x in E34P4.cube, ‖A.c1 n x‖ := by
        refine norm_integral_le_of_norm_le (E37P21.cube_integrable _ hc1.norm) (Filter.Eventually.of_forall fun x => ?_)
        exact PiLp.norm_apply_le _ i
      rw [e1, Complex.norm_real]
      refine h3.trans (e2.le.trans ?_)
      have h4 : (A.L n)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hL.le) (inv_le_one_of_one_le₀ (A.one_le n))
      exact le_trans (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) h4) (A.l1 n)
    unfold Af
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    simp

noncomputable def Qs (M : ℕ) : ℝ := 3^M * ∑ j, A.Q j M
noncomputable def W (m : ℕ) : ℝ := 3 * (2*π)^(2*m) * (1+π)^3 * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * A.Qs (m+r)

lemma Qs_nn (M : ℕ) : 0 ≤ A.Qs M := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => A.Q_nn j M)

lemma moment (n M : ℕ) (F : Finset Mode) :
    ∑ k ∈ F, modeSq k ^ M * modeE (A.a n) k ≤ A.Qs M * ((A.L n)^(2*M+2) * ((A.L n)^3)⁻¹) := by
  have hL := A.Lpos n
  obtain ⟨_, _, _, _, _, _, _, u1, u2⟩ := A.datum n
  have hSm : E34P6K10.SmP (A.c1 n) := ⟨u1.1, fun x i => u2 i x⟩
  set X : ℝ := (A.L n)^(2*M+2) * ((A.L n)^3)⁻¹ with hX
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg hL.le _) (inv_nonneg.2 (pow_nonneg hL.le _))
  have hj : ∀ j : Fin 3, ∑ k ∈ F, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k ≤ X * A.Q j M := by
    intro j
    have hS := E34P6K10.SmP_Diter j (A.c1 n) hSm M
    have hp : ∀ i : Fin 3, HasSum (fun k : Mode => (2*π)^(2*M) * (((k j : ℤ) : ℝ))^(2*M) * ‖A.a n k i‖^2)
        (∫ x in E34P4.cube, (Diter j M (A.c1 n) x) i ^ 2) := by
      intro i
      have h := E37P21.parseval_comp (Diter j M (A.c1 n)) hS i
      refine h.congr_fun fun k => ?_
      rw [E34P6K10.coeff_Diter j (A.c1 n) hSm k i M, norm_mul, norm_pow, mul_pow, norm_mul, E37P22.norm_two_pi_I,
        Complex.norm_intCast]
      unfold a
      have e3 : |((k j : ℤ) : ℝ)| ^ (M*2) = (((k j : ℤ) : ℝ)) ^ (2*M) := by
        rw [mul_comm M 2, pow_mul, pow_mul, sq_abs]
      rw [mul_pow ((2 * π * |((k j : ℤ) : ℝ)|) ^ M), ← pow_mul, mul_pow, mul_pow, e3]
      ring
    have hs := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hp i)
    have hcont : Continuous (Diter j M (A.c1 n)) := hS.1.continuous
    have hint : ∑ i : Fin 3, ∫ x in E34P4.cube, (Diter j M (A.c1 n) x) i ^ 2
        = ∫ x in E34P4.cube, ‖Diter j M (A.c1 n) x‖^2 := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [EuclideanSpace.norm_eq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      · intro i _
        exact E37P21.cube_integrable _ (((PiLp.continuous_apply 2 _ i).comp hcont).pow 2)
    have hsc : ∫ x in E34P4.cube, ‖Diter j M (A.c1 n) x‖^2 ≤ X * A.Q j M := by
      have e : ∀ x, ‖Diter j M (A.c1 n) x‖^2
          = (A.L n)^(2*M+2) * (fun y => ‖Diter j M (A.c n) y‖^2) (A.L n • x) := by
        intro x
        have h1 := congrFun (Diter_scale j (A.c n) (A.sdf n).1 (A.L n) M) x
        show ‖Diter j M (fun x => A.L n • A.c n (A.L n • x)) x‖^2 = _
        rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul,
          show (M+1)*2 = 2*M+2 by ring]
      simp_rw [e]
      rw [integral_const_mul, E37P21.cube_scale_integral hL (fun y => ‖Diter j M (A.c n) y‖^2), smul_eq_mul,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.high n j M) hX0
    have h2 := sum_le_hasSum F (fun k _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (by rw [pow_mul]; positivity)) (sq_nonneg _)) hs
    rw [hint] at h2
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h2.trans hsc)
    unfold modeE
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : (1:ℝ) ≤ (2*π)^(2*M) := one_le_pow₀ (by have := Real.pi_gt_three; linarith)
    have h4 : (0:ℝ) ≤ (((k j : ℤ) : ℝ))^(2*M) := by rw [pow_mul]; positivity
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h4 h3) (sq_nonneg _)
  have hpow : ∀ k : Mode, modeSq k ^ M ≤ 3^M * ∑ j : Fin 3, (((k j : ℤ) : ℝ))^(2*M) := by
    intro k
    have h0 : ∀ j : Fin 3, (0:ℝ) ≤ (((k j : ℤ) : ℝ))^2 := fun j => sq_nonneg _
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => (((k j : ℤ) : ℝ))^2)
      Finset.univ_nonempty
    have h1 : modeSq k ≤ 3 * (((k j : ℤ) : ℝ))^2 := by
      unfold modeSq
      refine (Finset.sum_le_sum fun i _ => hj i (Finset.mem_univ i)).trans (le_of_eq ?_)
      simp
    refine (pow_le_pow_left₀ (modeSq_nn k) h1 M).trans ?_
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (f := fun j : Fin 3 => (((k j : ℤ) : ℝ))^(2*M))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ j)
  have hE : ∀ k : Mode, 0 ≤ modeE (A.a n) k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k ∈ F, modeSq k ^ M * modeE (A.a n) k
      ≤ ∑ k ∈ F, 3^M * ∑ j : Fin 3, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_right (hpow k) (hE k)).trans (le_of_eq ?_)
        rw [mul_assoc, Finset.sum_mul]
    _ = 3^M * ∑ j : Fin 3, ∑ k ∈ F, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3^M * ∑ j : Fin 3, X * A.Q j M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by positivity)
    _ = A.Qs M * X := by
        unfold Qs
        rw [← Finset.mul_sum]
        ring

lemma wiener (n m : ℕ) : nrm m (A.a n) ≤ Real.sqrt (A.W m) * (A.L n)^(m+1) := by
  have hL := A.Lpos n
  set L := A.L n with hLdef
  have hW : 0 ≤ A.W m := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (A.Qs_nn _))
  have key : ∀ F : Finset Mode, (∑ k ∈ F, kap k ^ m * Af (A.a n) k)^2 ≤ A.W m * (L^(m+1))^2 := by
    intro F
    set v : Mode → ℝ := fun k => ∏ j, (1 + (((k j:ℤ):ℝ)/L)^2)⁻¹ with hv
    have vpos : ∀ k, 0 < v k := fun k => Finset.prod_pos fun j _ => by positivity
    set y : Mode → ℝ := fun k => modeSq k / L^2 with hy
    have y0 : ∀ k, 0 ≤ y k := fun k => div_nonneg (modeSq_nn k) (sq_nonneg _)
    have h1 : (∑ k ∈ F, kap k ^ m * Af (A.a n) k)^2
        ≤ (∑ k ∈ F, v k) * ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹ := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun k _ => (vpos k).le)
        (fun k _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (vpos k).le)) (fun k _ => le_of_eq ?_)
      rw [mul_comm ((_ : ℝ)^2), ← mul_assoc, mul_inv_cancel₀ (vpos k).ne', one_mul]
    have h2 : ∑ k ∈ F, v k ≤ ((1+π)*L)^3 := lat3 (A.one_le n) F
    have h3 : ∀ k, (v k)⁻¹ ≤ (1 + y k)^3 := by
      intro k
      have e : (v k)⁻¹ = ∏ j : Fin 3, (1 + (((k j:ℤ):ℝ)/L)^2) := by
        simp only [hv]
        rw [← Finset.prod_inv_distrib]
        simp only [inv_inv]
      rw [e]
      have hb : ∀ j : Fin 3, 1 + (((k j:ℤ):ℝ)/L)^2 ≤ 1 + y k := by
        intro j
        rw [hy, div_pow]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        exact Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      refine (Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hb j)).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 : ∀ k, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹
        ≤ 3 * (2*π)^(2*m) * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (L^(2*r))⁻¹ * (modeSq k^(m+r) * modeE (A.a n) k) := by
      intro k
      have hAf : Af (A.a n) k ^ 2 ≤ 3 * modeE (A.a n) k := by
        unfold Af modeE
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖A.a n k 0‖ - ‖A.a n k 1‖), sq_nonneg (‖A.a n k 1‖ - ‖A.a n k 2‖),
          sq_nonneg (‖A.a n k 0‖ - ‖A.a n k 2‖)]
      have hk2 : (kap k ^ m)^2 = (2*π)^(2*m) * modeSq k ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, kap_sq]
        unfold waveSq
        rw [mul_pow, pow_mul]
        congr 1
        rw [show (4:ℝ) * π^2 = (2*π)^2 by ring]
      have hE : 0 ≤ modeE (A.a n) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h5 : (kap k ^ m * Af (A.a n) k)^2 ≤ (2*π)^(2*m) * modeSq k ^ m * (3 * modeE (A.a n) k) := by
        rw [mul_pow, hk2]
        exact mul_le_mul_of_nonneg_left hAf (mul_nonneg (by positivity) (pow_nonneg (modeSq_nn k) _))
      refine (mul_le_mul h5 (h3 k) (inv_nonneg.2 (vpos k).le)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (modeSq_nn k) _)) (mul_nonneg (by norm_num) hE))).trans
        (le_of_eq ?_)
      have e : (1 + y k)^3 = ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (L^(2*r))⁻¹ * modeSq k ^ r := by
        have c0 : Nat.choose 3 0 = 1 := rfl
        have c1' : Nat.choose 3 1 = 3 := rfl
        have c2 : Nat.choose 3 2 = 3 := rfl
        have c3 : Nat.choose 3 3 = 1 := rfl
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1', c2, c3, hy]
        have hne := hL.ne'
        push_cast
        field_simp
        ring
      rw [e, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]
      ring
    have h6 : ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹
        ≤ 3 * (2*π)^(2*m) * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (A.Qs (m+r) * (L^(2*m+2) * (L^3)⁻¹)) := by
      refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h7 := A.moment n (m+r) F
      rw [← hLdef] at h7
      refine (mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (pow_nonneg hL.le _))).trans (le_of_eq ?_)
      have hne := hL.ne'
      rw [show 2*(m+r)+2 = (2*m+2) + 2*r by ring, pow_add]
      field_simp
    have h8 : 0 ≤ ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (vpos k).le)
    refine h1.trans ((mul_le_mul h2 h6 h8 (pow_nonneg (mul_nonneg (by positivity) hL.le) _)).trans (le_of_eq ?_))
    unfold W
    have hne := hL.ne'
    have e : ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (A.Qs (m+r) * (L^(2*m+2) * (L^3)⁻¹))
        = (∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * A.Qs (m+r)) * (L^(2*m+2) * (L^3)⁻¹) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, show (L^(m+1))^2 = L^(2*m+2) by rw [← pow_mul]; congr 1; ring]
    field_simp
    try ring
  unfold nrm
  refine Real.tsum_le_of_sum_le (fun k => mul_nonneg (pow_nonneg (kap_nn k) _) (Af_nn _ _)) (fun F => ?_)
  have h := Real.le_sqrt_of_sq_le (key F)
  rwa [Real.sqrt_mul hW, Real.sqrt_sq (pow_nonneg hL.le _)] at h

variable (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
include hν hθ hθ1

lemma fam (n : ℕ) : ∃ w : ℝ → Field, Fam ν (A.a n) (gradSq (A.a n) *
    Gb θ) w := by
  obtain ⟨s1, s2, s3, _, hE, hG, _⟩ := A.datum n
  have hL := A.Lpos n
  refine family' hν hθ hθ1 (A.a n) s1 s2 s3 (le_trans ?_ (A.small.trans (le_of_eq (by unfold P1; ring))))
  have h := mul_le_mul hE hG (tsum_nonneg fun k => mul_nonneg (E37P22.waveSq_nn k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (inv_nonneg.2 hL.le) A.E1_nn)
  refine h.trans (le_of_eq ?_)
  have hne := hL.ne'
  field_simp

noncomputable def w (n : ℕ) : ℝ → Field := Classical.choose (A.fam hν hθ hθ1 n)

lemma wF (n : ℕ) : Fam ν (A.a n) (gradSq (A.a n) *
    Gb θ) (A.w hν hθ hθ1 n) :=
  Classical.choose_spec (A.fam hν hθ hθ1 n)

omit hν hθ hθ1 in
noncomputable def K : ℝ := A.G1 * Gb θ

omit hν hθ hθ1 in
noncomputable def M (T : ℝ) : ℝ := 18 * A.I1^2 * T
  + 3/(2*π) * ((A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) + A.E1/(2*ν))

omit hν hθ in
lemma K_nn : 0 ≤ A.K := mul_nonneg A.G1_nn (le_trans zero_le_one (one_le_Gb _))

lemma Kw_le (n : ℕ) : gradSq (A.a n) *
    Gb θ ≤ A.L n * A.K := by
  obtain ⟨_, _, _, _, hE, hG, _⟩ := A.datum n
  have hL := A.Lpos n
  have h1θ : 0 < 1 - θ := by linarith
  have hP : E37P20.eng (A.a n) * gradSq (A.a n) ≤ A.E1 * A.G1 := by
    have h := mul_le_mul hE hG (tsum_nonneg fun k => mul_nonneg (E37P22.waveSq_nn k)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (inv_nonneg.2 hL.le) A.E1_nn)
    refine h.trans (le_of_eq ?_)
    have hne := hL.ne'
    field_simp
  unfold K
  rw [← mul_assoc (A.L n)]
  exact mul_le_mul_of_nonneg_right hG (le_trans zero_le_one (one_le_Gb _))

lemma intN (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0:ℝ)..((A.L n)⁻¹^2 * T), nrm 0 (A.w hν hθ hθ1 n s)^2 ≤ A.M T := by
  have hL := A.Lpos n
  obtain ⟨s1, s2, s3, _, hE, hG, hA0, _⟩ := A.datum n
  set L := A.L n with hLdef
  set S := L⁻¹^2 * T with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) hT
  have F := A.wF hν hθ hθ1 n
  have h := nrm0_int hν hS0 s1 s2 s3 (F.mild S hS0) (lam := L) hL
  have hH := F.intH S hS0
  have hGi := F.intG S hS0
  have hKw := A.Kw_le hν hθ hθ1 n
  rw [← hLdef] at hKw
  have hKw0 : 0 ≤ gradSq (A.a n) *
      Gb θ :=
    mul_nonneg (tsum_nonneg fun k => mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (le_trans zero_le_one (one_le_Gb _))
  have heng0 : 0 ≤ E37P20.eng (A.a n) := tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE1 := A.E1_nn
  have hK := A.K_nn hθ1
  have hH' : ∫ s in (0:ℝ)..S, lapSq (A.w hν hθ hθ1 n s)
      ≤ L * (A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) := by
    refine hH.trans ?_
    have h1 : gradSq (A.a n) / ν ≤ L * A.G1 / ν := div_le_div_of_nonneg_right hG hν.le
    have h2 := pow_le_pow_left₀ hKw0 hKw 2
    have h3 : 3 * (gradSq (A.a n) * Gb θ) ^ 2 * E37P20.eng (A.a n)
        ≤ 3 * (L * A.K)^2 * (L⁻¹ * A.E1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hE heng0 (by positivity)
    have h4 := div_le_div_of_nonneg_right h3 (show (0:ℝ) ≤ 32 * π^2 * ν^5 by positivity)
    refine (add_le_add h1 h4).trans (le_of_eq ?_)
    have hne := hL.ne'
    field_simp
  have hG' : ∫ s in (0:ℝ)..S, gradSq (A.w hν hθ hθ1 n s) ≤ L⁻¹ * A.E1 / (2*ν) :=
    hGi.trans (div_le_div_of_nonneg_right hE (by positivity))
  have hA : Af (A.a n) 0 ^2 ≤ (3 * A.I1)^2 := pow_le_pow_left₀ (Af_nn _ _) hA0 2
  have hST : S ≤ T := mul_le_of_le_one_left hT (pow_le_one₀ (inv_nonneg.2 hL.le) (inv_le_one_of_one_le₀ (A.one_le n)))
  have h5 : 2 * Af (A.a n) 0 ^2 * S ≤ 18 * A.I1^2 * T := by
    have h6 := mul_le_mul (mul_le_mul_of_nonneg_left hA (show (0:ℝ) ≤ 2 by norm_num)) hST hS0
      (by positivity)
    refine h6.trans (le_of_eq (by ring))
  have h7 : 3 / (2 * π * L) * ((∫ s in (0:ℝ)..S, lapSq (A.w hν hθ hθ1 n s))
        + L ^ 2 * ∫ s in (0:ℝ)..S, gradSq (A.w hν hθ hθ1 n s))
      ≤ 3/(2*π) * ((A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) + A.E1/(2*ν)) := by
    have h8 := add_le_add hH' (mul_le_mul_of_nonneg_left hG' (sq_nonneg L))
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
    have hne := hL.ne'
    have hp := Real.pi_pos.ne'
    field_simp
  unfold M
  linarith

omit hν hθ hθ1 in
noncomputable def Bw (T : ℝ) (m : ℕ) : ℝ := Real.sqrt (A.W m) * Real.exp (4^(m+2)/ν * A.M T)

lemma base (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Base ν ((A.L n)⁻¹^2 * T) (A.L n) (A.Bw T) (A.w hν hθ hθ1 n) := by
  have hL := A.Lpos n
  obtain ⟨s1, _, _, _, _, _, _⟩ := A.datum n
  set S := (A.L n)⁻¹^2 * T with hS
  have hS0 : 0 < S := mul_pos (pow_pos (inv_pos.2 hL) 2) hT
  have F := A.wF hν hθ hθ1 n
  have hmild := F.mild S hS0.le
  have hD : ∀ m, E35P3R.DiffN S m (A.w hν hθ hθ1 n) := fun m =>
    E35P3S.diffN_u ν S hν hS0.le (A.a n) s1 _ hmild m
  refine ⟨hS0, hL, hD, fun m s hs => ?_⟩
  have hreg : E35P3R.Reg S (A.w hν hθ hθ1 n) := E35P3R.DiffN.reg S 0 (hD 0)
  have h1 := nrm_growth hν hS0.le s1 hmild m s hs
  have h2 : ∫ r in (0:ℝ)..s, nrm 0 (A.w hν hθ hθ1 n r)^2 ≤ A.M T := by
    refine le_trans ?_ (A.intN hν hθ hθ1 n hT.le)
    rw [← hS]
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((cont_nrm hreg 0).pow 2).intervalIntegrable_of_Icc hS0.le)
  have h3 : Real.exp (4^(m+2)/ν * ∫ r in (0:ℝ)..s, nrm 0 (A.w hν hθ hθ1 n r)^2)
      ≤ Real.exp (4^(m+2)/ν * A.M T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (div_nonneg (by positivity) hν.le))
  refine h1.trans ((mul_le_mul (A.wiener n m) h3 (Real.exp_pos _).le
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL.le _))).trans (le_of_eq ?_))
  unfold Bw
  ring

lemma real_w (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : IsRealField (A.w hν hθ hθ1 n s) := by
  obtain ⟨_, _, s3, _⟩ := A.datum n
  exact Jacobs.Geometry.Preserve.real_preserved 2 ν s _ _ (by norm_num) hν
    ((A.wF hν hθ hθ1 n).mild s hs) s3 s ⟨hs, le_rfl⟩

lemma div_w (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : DivFree (A.w hν hθ hθ1 n s) := by
  obtain ⟨_, s2, _⟩ := A.datum n
  exact mild_divFree hν.le hs ((A.wF hν hθ hθ1 n).mild s hs) s2 s ⟨hs, le_rfl⟩

lemma diff_w (n : ℕ) {S : ℝ} (hS : 0 ≤ S) (m : ℕ) : E35P3R.DiffN S m (A.w hν hθ hθ1 n) := by
  obtain ⟨s1, _⟩ := A.datum n
  exact E35P3S.diffN_u ν S hν hS (A.a n) s1 _ ((A.wF hν hθ hθ1 n).mild S hS) m

lemma rdf_src (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (b : Idx) : E35P4D.RDF (src ν (A.w hν hθ hθ1 n) b s) := by
  have hS : 0 ≤ s + 1 := by linarith
  exact E35P4F.rdf_of_reg (E35P3R.DiffN.reg (s+1) 0 (diffN_src hS (A.diff_w hν hθ hθ1 n hS) b 0))
    ⟨hs, by linarith⟩

noncomputable def F (n : ℕ) (b : Idx) (z : ℝ × E) : E :=
  ((A.L n)⁻¹)^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b ((A.L n)⁻¹^2 * z.1))
    ((A.L n)⁻¹ • (z.2 + E37P21.centre (A.L n)))

lemma jetsF (n : ℕ) : Jets Idx tdI sdI (A.F hν hθ hθ1 n) := by
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  refine ⟨fun b t ht x => ?_, fun b t ht x => ?_⟩
  · set s0 := c^2 * t with hs0
    have s00 : 0 ≤ s0 := mul_nonneg (sq_nonneg _) ht
    set S := s0 + 1 with hS
    have hS0 : 0 < S := by linarith
    have hD := A.diff_w hν hθ hθ1 n hS0.le
    have h1 : E35P3R.DerivOK S (A.w hν hθ hθ1 n) (D ν (A.w hν hθ hθ1 n) 1) :=
      derivOK_one hS0.le ((A.wF hν hθ hθ1 n).mild S hS0.le)
    set y := c • (x + E37P21.centre (A.L n)) with hy
    have h := hasDeriv_synth hS0.le (E35P3R.DiffN.reg S 0 (diffN_src (ν := ν) hS0.le hD b 0))
      (E35P3R.DiffN.reg S 0 (diffN_src (ν := ν) hS0.le hD (tdI b) 0)) (derivOK_src hS0 hD h1 b) y
      (t := s0) ⟨s00, by linarith⟩
    have h' := h.mono_of_mem_nhdsWithin (s := Ici 0)
      (mem_nhdsWithin.2 ⟨Iio S, isOpen_Iio, show s0 < S by linarith, fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩)
    have hm : HasDerivWithinAt (fun s : ℝ => c^2 * s) (c^2) (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici (0:ℝ))).const_mul (c^2)
    have hmaps : MapsTo (fun s : ℝ => c^2 * s) (Ici 0) (Ici 0) := fun s hs => mem_Ici.2 (mul_nonneg (sq_nonneg c) (mem_Ici.1 hs))
    have h2 := (h'.scomp t hm hmaps).const_smul (c^(ex b))
    refine h2.congr_deriv ?_
    show c^(ex b) • (c^2 • synth (src ν (A.w hν hθ hθ1 n) (tdI b) s0) y)
      = c^(ex (tdI b)) • synth (src ν (A.w hν hθ hθ1 n) (tdI b) s0) y
    rw [ex_td, pow_add, mul_smul]
  · have s00 : 0 ≤ c^2 * t := mul_nonneg (sq_nonneg _) ht
    have h := hasFDerivAt_synthF (A.rdf_src hν hθ hθ1 n s00 b) (c^(ex b)) c (E37P21.centre (A.L n)) x
    refine h.congr_fderiv ?_
    congr 1
    funext i
    show (c^(ex b) * c) • synth (dspF i (src ν (A.w hν hθ hθ1 n) b (c^2 * t))) (c • (x + E37P21.centre (A.L n)))
      = c^(ex (sdI i b)) • synth (src ν (A.w hν hθ hθ1 n) (sdI i b) (c^2 * t)) (c • (x + E37P21.centre (A.L n)))
    rw [src_sd, ex_sd, pow_succ c (ex b)]

lemma Fbound (b : Idx) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ∀ x, ‖A.F hν hθ hθ1 n b (t,x)‖ ≤ C := by
  have hT1 : 0 < T + 1 := by linarith
  have hB : ∀ m, 0 ≤ A.Bw (T+1) m := fun m => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  set N := b.2.2 0 + b.2.2 1 + b.2.2 2 with hN
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ s ∈ Icc 0 ((A.L n)⁻¹^2 * (T+1)),
      nrm N (if b.1 then Dp ν (A.w hν hθ hθ1 n) b.2.1 s else D ν (A.w hν hθ hθ1 n) b.2.1 s)
        ≤ C * (A.L n)^(ex b) := by
    cases hb : b.1
    · obtain ⟨C, hC, h⟩ := tower_bound ν (A.Bw (T+1)) hB b.2.1 N
      refine ⟨C, hC, fun n s hs => ?_⟩
      have h1 := h _ _ _ (A.base hν hθ hθ1 n hT1) s hs
      have e : ex b = N + 2 * b.2.1 + 1 := by
        unfold ex; rw [hb, hN]; simp; omega
      rw [e]
      simpa using h1
    · obtain ⟨C, hC, h⟩ := pressure_bound ν (A.Bw (T+1)) hB b.2.1 N
      refine ⟨C, hC, fun n s hs => ?_⟩
      have h1 := h _ _ _ (A.base hν hθ hθ1 n hT1) (fun r hr => A.div_w hν hθ hθ1 n hr.1) s hs
      have e : ex b = N + 2 * b.2.1 + 2 := by
        unfold ex; rw [hb, hN]; simp; omega
      rw [e]
      simpa using h1
  obtain ⟨C, hC, h⟩ := key
  refine ⟨C, fun n t ht x => ?_⟩
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  have s00 : 0 ≤ c^2 * t := mul_nonneg (sq_nonneg _) ht.1
  have hs : c^2 * t ∈ Icc 0 (c^2 * (T+1)) :=
    ⟨s00, mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sq_nonneg _)⟩
  have h1 := h n _ hs
  have hr1 := A.rdf_src hν hθ hθ1 n s00 b
  have hr2 : E35P4D.RDF (if b.1 then Dp ν (A.w hν hθ hθ1 n) b.2.1 (c^2*t)
      else D ν (A.w hν hθ hθ1 n) b.2.1 (c^2*t)) := by
    have h := A.rdf_src hν hθ hθ1 n s00 (b.1, b.2.1, 0)
    unfold src at h
    rwa [Dsp_zero] at h
  show ‖c^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b (c^2*t)) (c • (x + E37P21.centre (A.L n)))‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hL.le) _)]
  have h2 := (norm_synth_le hr1 (c • (x + E37P21.centre (A.L n)))).trans ((nrm_Dsp b.2.2 hr2 hr1).trans h1)
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 hL.le) _)).trans (le_of_eq ?_)
  rw [inv_pow]
  field_simp

noncomputable def Bnd (b : Idx) (T : ℝ) : ℝ :=
  if h : 0 ≤ T then Classical.choose (A.Fbound hν hθ hθ1 b T h) else 0

lemma hBnd (n : ℕ) (b : Idx) (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖A.F hν hθ hθ1 n b (t,x)‖ ≤ A.Bnd hν hθ hθ1 b T := by
  unfold Bnd
  rw [dif_pos hT]
  exact Classical.choose_spec (A.Fbound hν hθ hθ1 b T hT) n

lemma smoothF (n : ℕ) (b : Idx) : ContDiffOn ℝ (⊤ : ℕ∞) (A.F hν hθ hθ1 n b) hsp := by
  obtain ⟨φ, G, _, hlim, hsm, _⟩ := compactness (td := tdI) (sd := sdI) (fun _ => A.F hν hθ hθ1 n)
    (fun _ => A.jetsF hν hθ hθ1 n) (A.Bnd hν hθ hθ1) (fun _ b T hT => A.hBnd hν hθ hθ1 n b T hT)
  refine (hsm b).congr fun z hz => ?_
  exact tendsto_nhds_unique tendsto_const_nhds (hlim b z hz)

lemma F_eq (n : ℕ) (b : Idx) (t : ℝ) (x : E) : A.F hν hθ hθ1 n b (t,x)
    = ((A.L n)⁻¹)^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b ((A.L n)⁻¹^2 * t))
      ((A.L n)⁻¹ • (x + E37P21.centre (A.L n))) := rfl

lemma njF (n : ℕ) : NSJets ν (A.F hν hθ hθ1 n) := by
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  refine ⟨A.jetsF hν hθ hθ1 n, fun t x ht => ?_, fun t x ht => ?_⟩
  all_goals
    set s := c^2 * t with hs
    have s00 : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
    set y := c • (x + E37P21.centre (A.L n)) with hy
    set g := A.w hν hθ hθ1 n s with hg
    have e0 : src ν (A.w hν hθ hθ1 n) b0 s = g := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    have e2 : ∀ j, src ν (A.w hν hθ hθ1 n) (sdI j b0) s = dspF j g := fun j => by rw [src_sd, e0]
    have r0 : E35P4D.RDF g := e0 ▸ A.rdf_src hν hθ hθ1 n s00 b0
    have r2 : ∀ j, E35P4D.RDF (dspF j g) := fun j => e2 j ▸ A.rdf_src hν hθ hθ1 n s00 (sdI j b0)
    have F2 : ∀ j, A.F hν hθ hθ1 n (sdI j b0) (t,x) = c^2 • synth (dspF j g) y := fun j => by
      rw [F_eq, ← hc, ← hs, ← hy, e2, ex_sd]
      rfl
  · have e1 : src ν (A.w hν hθ hθ1 n) (tdI b0) s = D ν (A.w hν hθ hθ1 n) 1 s := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 1 s) = _
      rw [Dsp_zero]
    have e3 : ∀ j, src ν (A.w hν hθ hθ1 n) (sdI j (sdI j b0)) s = dspF j (dspF j g) := fun j => by
      rw [src_sd, e2]
    have ep : src ν (A.w hν hθ hθ1 n) pb s = Dp ν (A.w hν hθ hθ1 n) 0 s := by
      show Dsp 0 (Dp ν (A.w hν hθ hθ1 n) 0 s) = _
      rw [Dsp_zero]
    have e4 : ∀ i, src ν (A.w hν hθ hθ1 n) (sdI i pb) s = dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s) := fun i => by
      rw [src_sd, ep]
    have F0 : A.F hν hθ hθ1 n b0 (t,x) = c • synth g y := by
      rw [F_eq, ← hc, ← hs, ← hy, e0, show ex b0 = 1 from rfl, pow_one]
    have F1 : A.F hν hθ hθ1 n (tdI b0) (t,x) = c^3 • synth (D ν (A.w hν hθ hθ1 n) 1 s) y := by
      rw [F_eq, ← hc, ← hs, ← hy, e1, ex_td]
      rfl
    have F3 : ∀ j, A.F hν hθ hθ1 n (sdI j (sdI j b0)) (t,x) = c^3 • synth (dspF j (dspF j g)) y := fun j => by
      rw [F_eq, ← hc, ← hs, ← hy, e3, ex_sd, ex_sd]
      rfl
    have F4 : ∀ i, A.F hν hθ hθ1 n (sdI i pb) (t,x)
        = c^3 • synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y := fun i => by
      rw [F_eq, ← hc, ← hs, ← hy, e4, ex_sd]
      rfl
    have eP : Dp ν (A.w hν hθ hθ1 n) 0 s = presF (nonlin g) := by
      unfold Dp
      congr 1
      rw [hg, ← nonlin2_self]
      funext k i
      unfold NL
      simp [D_zero]
    have core := core_pde (ν := ν) (d1 := D ν (A.w hν hθ hθ1 n) 1 s) (P := Dp ν (A.w hν hθ hθ1 n) 0 s)
      r0 (A.real_w hν hθ hθ1 n s00) (A.div_w hν hθ hθ1 n s00) r2
      (fun j => e3 j ▸ A.rdf_src hν hθ hθ1 n s00 (sdI j (sdI j b0)))
      (e1 ▸ A.rdf_src hν hθ hθ1 n s00 (tdI b0))
      (fun i => e4 i ▸ A.rdf_src hν hθ hθ1 n s00 (sdI i pb))
      (D_one ν (A.w hν hθ hθ1 n) s) eP y
    have h1 : ∀ j : Fin 3, (c • synth g y) j • (c^2 • synth (dspF j g) y)
        = c^3 • ((synth g y) j • synth (dspF j g) y) := fun j => by
      rw [PiLp.smul_apply, smul_eq_mul, smul_smul, smul_smul]
      congr 1
      ring
    have h2 : ∀ i : Fin 3, (c^3 • synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y) 0 • Clay.NavierStokes.e i
        = c^3 • ((synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y) 0 • Clay.NavierStokes.e i) := fun i => by
      rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
    rw [F0, F1]
    simp only [F2, F3, F4, h1, h2, ← Finset.smul_sum]
    rw [← smul_add, core, smul_sub, smul_comm]
  · have h := core_div r0 (A.div_w hν hθ hθ1 n s00) r2 y
    have e : ∀ j : Fin 3, (A.F hν hθ hθ1 n (sdI j b0) (t,x)) j = c^2 * (synth (dspF j g) y) j := fun j => by
      rw [F2, PiLp.smul_apply, smul_eq_mul]
    simp only [e, ← Finset.mul_sum, h, mul_zero]

lemma U_eq (n : ℕ) (t : ℝ) (x : E) : A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))
    = (A.L n)⁻¹ • synth (A.w hν hθ hθ1 n ((A.L n)⁻¹^2 * t)) ((A.L n)⁻¹ • x) := by
  rw [F_eq, neg_add_cancel_right, show ex b0 = 1 from rfl, pow_one]
  congr 2
  show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 _) = _
  rw [Dsp_zero, D_zero]

lemma U_zero (n : ℕ) (x : E) : A.F hν hθ hθ1 n b0 (0, x + -E37P21.centre (A.L n)) = A.c n x := by
  have hL := A.Lpos n
  obtain ⟨_, _, _, s4, _⟩ := A.datum n
  rw [U_eq, mul_zero, ((A.wF hν hθ hθ1 n).mild 0 le_rfl).initial, s4]
  show (A.L n)⁻¹ • (A.L n • A.c n (A.L n • ((A.L n)⁻¹ • x))) = A.c n x
  rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

lemma energy_n (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in E37P21.cubeL (A.L n), ‖A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))‖^2 ≤ A.E1 := by
  have hL := A.Lpos n
  have sol := sol_of_jets (A.njF hν hθ hθ1 n) (-E37P21.centre (A.L n))
  have per : ∀ t : ℝ, ∀ (j : Fin 3) (x : E),
      A.F hν hθ hθ1 n b0 (t, x + A.L n • Clay.NavierStokes.e j + -E37P21.centre (A.L n))
        = A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n)) := by
    intro t j x
    rw [U_eq, U_eq]
    congr 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    exact E35P4F.synth_period _ _ j
  have perP : ∀ t : ℝ, ∀ (j : Fin 3) (x : E),
      A.F hν hθ hθ1 n pb (t, x + A.L n • Clay.NavierStokes.e j + -E37P21.centre (A.L n))
        = A.F hν hθ hθ1 n pb (t, x + -E37P21.centre (A.L n)) := by
    intro t j x
    rw [F_eq, F_eq, neg_add_cancel_right, neg_add_cancel_right]
    congr 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    exact E35P4F.synth_period _ _ j
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E => (z.1, z.2 + -E37P21.centre (A.L n))) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have smU : SmoothHalf (fun t x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))) :=
    (A.smoothF hν hθ hθ1 n b0).comp hmap.contDiffOn (fun z hz => hz)
  have smP : SmoothHalf (fun t x => A.F hν hθ hθ1 n pb (t, x + -E37P21.centre (A.L n)) 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((A.smoothF hν hθ hθ1 n pb).comp hmap.contDiffOn (fun z hz => hz))
  have h := E37P21.energy_equality hL _ _ sol.1 sol.2 (fun t _ j x => per t j x)
    (fun t _ j x => congrArg (fun v : E => v 0) (perP t j x)) smU smP ht
  unfold E37P21.eL at h
  have h0 : (fun x => ‖A.F hν hθ hθ1 n b0 (0, x + -E37P21.centre (A.L n))‖^2) = fun x => ‖A.c n x‖^2 := by
    funext x; rw [U_zero]
  rw [h0] at h
  have hd : 0 ≤ ∫ s in (0:ℝ)..t, E37P21.dL (A.L n) (fun x => A.F hν hθ hθ1 n b0 (s, x + -E37P21.centre (A.L n))) :=
    intervalIntegral.integral_nonneg ht fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have := A.energy n
  have : 0 ≤ 2 * ν * ∫ s in (0:ℝ)..t, E37P21.dL (A.L n)
      (fun x => A.F hν hθ hθ1 n b0 (s, x + -E37P21.centre (A.L n))) := mul_nonneg (by positivity) hd
  linarith

lemma grad_n (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E37P21.dL (A.L n) (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))) ≤ A.K := by
  have hL := A.Lpos n
  set L := A.L n with hLdef
  set s := L⁻¹^2 * t with hs
  have s00 : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
  set g := A.w hν hθ hθ1 n s with hg
  have r0 : E35P4D.RDF g := by
    have h := A.rdf_src hν hθ hθ1 n s00 b0
    have e : src ν (A.w hν hθ hθ1 n) b0 s = g := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    rwa [e] at h
  have r2 : ∀ j, E35P4D.RDF (dspF j g) := fun j => by
    have h := A.rdf_src hν hθ hθ1 n s00 (sdI j b0)
    have e : src ν (A.w hν hθ hθ1 n) (sdI j b0) s = dspF j g := by
      rw [src_sd]
      congr 1
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    rwa [e] at h
  set Wv : E → E := synth g with hWv
  have hWs : ContDiff ℝ (⊤ : ℕ∞) Wv := smooth_synth r0
  have hsdf : SmoothDivFree Wv := by
    refine ⟨hWs, fun x => ?_⟩
    unfold Clay.NavierStokes.div
    rw [← core_div r0 (A.div_w hν hθ hθ1 n s00) r2 x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_eq]
    unfold Clay.NavierStokes.dx
    rw [show Clay.NavierStokes.e j = E35P4C.ev j from rfl, hWv, fderiv_synth_ev r0]
  have hper : Clay.NavierStokes.PeriodicDatum Wv := fun j x => E35P4F.synth_period _ _ j
  have hgw : gradSq g = E37P21.physG Wv := by
    rw [← E37P21.gradSq_coeff hsdf hper]
    have hnm : noMean (coeff (E34P4.shiftMean Wv)) = noMean g := by
      funext k i
      unfold noMean
      by_cases hk : k = 0
      · simp [hk]
      · simp only [if_neg hk]
        rw [E34P4.coeff_shiftMean_ne Wv k hk i]
        have hsum : ∀ a, Summable (fun k : Mode => ‖g k a‖) := fun a =>
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_Af g k a) (summable_A r0)
        have h := E37P21.coeff_synth_shift (A.real_w hν hθ hθ1 n s00) hsum 0 0 k hk i
        simp only [sub_zero, add_zero] at h
        rw [hWv, h]
        have : E34P4.ch k (0 : E) = 1 := by
          unfold E34P4.ch
          simp
        rw [this, one_mul]
    rw [← gradSq_noMean g, ← hnm, gradSq_noMean]
  have hd : E37P21.dL L (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre L)) = L⁻¹ * E37P21.physG Wv := by
    have eU : (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre L)) = fun x => L⁻¹ • Wv (L⁻¹ • x) := by
      funext x
      rw [hLdef, U_eq]
    rw [eU]
    unfold E37P21.dL E37P21.physG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ x, ‖dx (fun y => L⁻¹ • Wv (L⁻¹ • y)) j x‖ ^ 2
        = (L⁻¹) ^ 4 * (fun y => ‖dx Wv j (L⁻¹ • y)‖ ^ 2) x := by
      intro x
      rw [E37P21.dx_scale Wv (E37P21.smooth_diff hWs), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      show (L⁻¹ * L⁻¹) ^ 2 * ‖dx Wv j (L⁻¹ • x)‖ ^ 2 = (L⁻¹) ^ 4 * ‖dx Wv j (L⁻¹ • x)‖ ^ 2
      ring
    simp_rw [e]
    have hcs := E37P21.cube_scale_integral hL (fun y => ‖dx Wv j (L⁻¹ • y)‖ ^ 2)
    simp only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul, smul_eq_mul] at hcs
    have hback : ∫ y in E37P21.cubeL L, ‖dx Wv j (L⁻¹ • y)‖ ^ 2 = L ^ 3 * ∫ x in E34P4.cube, ‖dx Wv j x‖ ^ 2 := by
      rw [hcs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]
    rw [integral_const_mul, hback]
    have hne := hL.ne'
    field_simp
  have hb := (A.wF hν hθ hθ1 n).grad s s00
  have hKw := A.Kw_le hν hθ hθ1 n
  rw [← hLdef] at hKw
  rw [hd, ← hgw]
  refine (mul_le_mul_of_nonneg_left (hb.trans hKw) (inv_nonneg.2 hL.le)).trans (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

omit hν hθ hθ1 in
lemma ball_le (n : ℕ) (f : E → ℝ) (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, f (x + E37P21.centre (A.L n)) ≤ ∫ y in E37P21.cubeL (A.L n), f y := by
  set ce := E37P21.centre (A.L n) with hce
  have e1 : (fun x : E => x + ce) ⁻¹' closedBall ce r = closedBall 0 r := by
    ext x
    simp [dist_eq_norm]
  have h1 := (measurePreserving_add_right (volume : Measure E) ce).setIntegral_preimage_emb
    (MeasurableEquiv.addRight ce).measurableEmbedding f (closedBall ce r)
  rw [e1] at h1
  rw [h1]
  refine setIntegral_mono_set (E37P21.cubeL_integrable f hf) (Filter.Eventually.of_forall f0)
    (Filter.Eventually.of_forall fun x hx => ?_)
  intro i
  have h2 : |x i - A.L n / 2| ≤ r := by
    have h3 := E37P21.coord_le (x - ce) i
    have e : (x - ce) i = x i - A.L n / 2 := by
      rw [PiLp.sub_apply, hce, E37P21.centre_apply]
    rw [e] at h3
    exact h3.trans (by simpa [dist_eq_norm] using mem_closedBall.1 hx)
  obtain ⟨a, b⟩ := abs_le.1 h2
  exact ⟨by linarith, by linarith⟩

lemma ball_energy (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, ‖A.F hν hθ hθ1 n b0 (t,x)‖^2 ≤ A.E1 := by
  have hc : Continuous (fun x => ‖A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))‖^2) :=
    (((cont_slice (A.jetsF hν hθ hθ1 n) b0 ht).comp (continuous_id.add continuous_const)).norm).pow 2
  have h := A.ball_le n _ hc (fun _ => sq_nonneg _) hr
  simp only [add_neg_cancel_right] at h
  exact h.trans (A.energy_n hν hθ hθ1 n ht)

lemma ball_grad (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, ∑ j, ‖A.F hν hθ hθ1 n (sdI j b0) (t,x)‖^2 ≤ A.K := by
  have hc : ∀ j, Continuous (fun x => ‖A.F hν hθ hθ1 n (sdI j b0) (t, x)‖^2) := fun j =>
    ((cont_slice (A.jetsF hν hθ hθ1 n) _ ht).norm).pow 2
  rw [integral_finsetSum]
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (A.grad_n hν hθ hθ1 n ht)
    have hc' : Continuous (fun x => ‖A.F hν hθ hθ1 n (sdI j b0) (t, x + -E37P21.centre (A.L n))‖^2) :=
      (hc j).comp (continuous_id.add continuous_const)
    have h := A.ball_le n _ hc' (fun _ => sq_nonneg _) hr
    simp only [add_neg_cancel_right] at h
    refine h.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    simp only
    rw [dx_jet (A.jetsF hν hθ hθ1 n) b0 ht]
  · intro j _
    exact (hc j).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

omit hν hθ hθ1 in
lemma whole_of_balls (f : E → ℝ) (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x) (C : ℝ)
    (h : ∀ m : ℕ, ∫ x in closedBall (0:E) (m:ℝ), f x ≤ C) : Integrable f ∧ ∫ x, f x ≤ C := by
  have hcov : AECover (volume : Measure E) atTop (fun m : ℕ => closedBall (0:E) (m:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hi : Integrable f := by
    refine hcov.integrable_of_integral_norm_bounded C
      (fun m => hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall fun m => ?_)
    have e : (fun x => ‖f x‖) = f := funext fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (f0 x)]
    rw [e]
    exact h m
  exact ⟨hi, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hi) h⟩

theorem solution : ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
    NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u c0 ∧ SmoothHalf u ∧ SmoothHalf p ∧
      Clay.NavierStokes.FiniteEnergy u ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖u t x‖^2) ∧ ∫ x, ‖u t x‖^2 ≤ A.E1) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖dx (u t) j x‖^2) ∧ ∫ x, ∑ j, ‖dx (u t) j x‖^2 ≤ A.K) := by
  obtain ⟨φ, G, hφ, hlim, hsm, hG⟩ := compactness (td := tdI) (sd := sdI) (A.F hν hθ hθ1)
    (A.jetsF hν hθ hθ1) (A.Bnd hν hθ hθ1) (fun n b T hT => A.hBnd hν hθ hθ1 n b T hT)
  have NS : NSJets ν G := by
    refine ⟨hG, fun t x ht => ?_, fun t x ht => ?_⟩
    · have h1 : Tendsto (fun n => A.F hν hθ hθ1 (φ n) (tdI b0) (t,x)
            + ∑ j, (A.F hν hθ hθ1 (φ n) b0 (t,x)) j • A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)) atTop
          (𝓝 (G (tdI b0) (t,x) + ∑ j, (G b0 (t,x)) j • G (sdI j b0) (t,x))) :=
        (hlim _ (t,x) ht).add (tendsto_finsetSum _ fun j _ =>
          (((PiLp.continuous_apply 2 _ j).tendsto _).comp (hlim b0 (t,x) ht)).smul (hlim _ (t,x) ht))
      have h2 : Tendsto (fun n => ν • ∑ j, A.F hν hθ hθ1 (φ n) (sdI j (sdI j b0)) (t,x)
            - ∑ i, (A.F hν hθ hθ1 (φ n) (sdI i pb) (t,x)) 0 • Clay.NavierStokes.e i) atTop
          (𝓝 (ν • ∑ j, G (sdI j (sdI j b0)) (t,x) - ∑ i, (G (sdI i pb) (t,x)) 0 • Clay.NavierStokes.e i)) :=
        ((tendsto_finsetSum _ fun j _ => hlim _ (t,x) ht).const_smul ν).sub
          (tendsto_finsetSum _ fun i _ =>
            (((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hlim (sdI i pb) (t,x) ht)).smul_const _)
      exact tendsto_nhds_unique h1 (h2.congr fun n => ((A.njF hν hθ hθ1 (φ n)).pde t x ht).symm)
    · have h1 : Tendsto (fun n => ∑ j, (A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)) j) atTop
          (𝓝 (∑ j, (G (sdI j b0) (t,x)) j)) :=
        tendsto_finsetSum _ fun j _ => ((PiLp.continuous_apply 2 _ j).tendsto _).comp (hlim _ (t,x) ht)
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ((A.njF hν hθ hθ1 (φ n)).dvg t x ht).symm)
  have sol := sol_of_jets NS 0
  simp only [add_zero] at sol
  have hsmU : SmoothHalf (fun t x => G b0 (t,x)) := hsm b0
  have hsmP : SmoothHalf (fun t x => G pb (t,x) 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).contDiff.comp_contDiffOn (hsm pb)
  have hLt : Tendsto (fun n => A.L (φ n)) atTop atTop := A.tends.comp hφ.tendsto_atTop
  have hfar : ∀ r : ℝ, ∀ᶠ n in atTop, r < A.L (φ n) / 2 := fun r => by
    filter_upwards [hLt.eventually_gt_atTop (2*r)] with n hn
    linarith
  have hE : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖G b0 (t,x)‖^2) ∧ ∫ x, ‖G b0 (t,x)‖^2 ≤ A.E1 := by
    intro t ht
    refine whole_of_balls _ (((cont_slice hG b0 ht).norm).pow 2) (fun _ => sq_nonneg _) _ fun m => ?_
    have : IsFiniteMeasure (volume.restrict (closedBall (0:E) (m:ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hconv : Tendsto (fun n => ∫ x in closedBall (0:E) (m:ℝ), ‖A.F hν hθ hθ1 (φ n) b0 (t,x)‖^2) atTop
        (𝓝 (∫ x in closedBall (0:E) (m:ℝ), ‖G b0 (t,x)‖^2)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (A.Bnd hν hθ hθ1 b0 t)^2)
        (fun n => ((((cont_slice (A.jetsF hν hθ hθ1 (φ n)) b0 ht).norm).pow 2).aestronglyMeasurable))
        (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ((hlim b0 (t,x) ht).norm).pow 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.hBnd hν hθ hθ1 (φ n) b0 t ht t ⟨ht, le_rfl⟩ x) 2
    refine le_of_tendsto hconv ?_
    filter_upwards [hfar m] with n hn using A.ball_energy hν hθ hθ1 (φ n) ht hn
  have hGr : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖G (sdI j b0) (t,x)‖^2) ∧
      ∫ x, ∑ j, ‖G (sdI j b0) (t,x)‖^2 ≤ A.K := by
    intro t ht
    refine whole_of_balls _ (continuous_finsetSum _ fun j _ => ((cont_slice hG _ ht).norm).pow 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _ fun m => ?_
    have : IsFiniteMeasure (volume.restrict (closedBall (0:E) (m:ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hconv : Tendsto (fun n => ∫ x in closedBall (0:E) (m:ℝ), ∑ j, ‖A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)‖^2)
        atTop (𝓝 (∫ x in closedBall (0:E) (m:ℝ), ∑ j, ‖G (sdI j b0) (t,x)‖^2)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ∑ j, (A.Bnd hν hθ hθ1 (sdI j b0) t)^2)
        (fun n => (continuous_finsetSum _ fun j _ =>
          ((cont_slice (A.jetsF hν hθ hθ1 (φ n)) _ ht).norm).pow 2).aestronglyMeasurable)
        (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => tendsto_finsetSum _ fun j _ => ((hlim _ (t,x) ht).norm).pow 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (A.hBnd hν hθ hθ1 (φ n) (sdI j b0) t ht t ⟨ht, le_rfl⟩ x) 2
    refine le_of_tendsto hconv ?_
    filter_upwards [hfar m] with n hn using A.ball_grad hν hθ hθ1 (φ n) ht hn
  refine ⟨fun t x => G b0 (t,x), fun t x => G pb (t,x) 0, sol.1, sol.2, fun x => ?_, hsmU, hsmP,
    ⟨A.E1 + 1, fun t ht => ⟨(hE t ht).1, lt_of_le_of_lt (hE t ht).2 (lt_add_one _)⟩⟩, hE, fun t ht => ?_⟩
  · have h1 := hlim b0 (0,x) (show (0:ℝ) ≤ 0 from le_rfl)
    have h2 : Tendsto (fun n => A.F hν hθ hθ1 (φ n) b0 (0,x)) atTop (𝓝 (c0 x)) := by
      refine ((A.lim x).comp hφ.tendsto_atTop).congr fun n => ?_
      show A.c (φ n) (x + E37P21.centre (A.L (φ n))) = _
      rw [← A.U_zero hν hθ hθ1, add_neg_cancel_right]
    exact tendsto_nhds_unique h1 h2
  · have e : (fun x => ∑ j, ‖dx (fun y => G b0 (t,y)) j x‖^2) = fun x => ∑ j, ‖G (sdI j b0) (t,x)‖^2 := by
      funext x
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := dx_jet hG b0 ht 0 x j
      simp only [add_zero] at h
      rw [h]
    rw [e]
    exact hGr t ht

end Approx

noncomputable def approxCompact {ν θ R : ℝ} {c0 : E → E} (hR : 0 ≤ R) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (512 / 3 * π^2) * ν^4) : Approx ν θ c0 where
  L := Ln R
  c := fun n => E37P21.periodise (Ln R n) (fun z => c0 (z - E37P21.centre (Ln R n)))
  one_le := Ln_one hR
  tends := Ln_tendsto R
  sdf := fun n => (E37P21.centred_facts (Ln_gt n) hR hsupp h).1
  per := fun n => (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.1
  E1 := E37P21.energyR3 c0
  G1 := E37P21.gradR3 c0
  I1 := ∫ x, ‖c0 x‖
  Q := fun j m => ∫ x, ‖Diter j m c0 x‖^2
  energy := fun n => le_of_eq (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.2.1
  gradb := fun n => le_of_eq (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.2.2
  l1 := fun n => by
    set ce := E37P21.centre (Ln R n) with hce
    have e : ∫ x in E37P21.cubeL (Ln R n), ‖E37P21.periodise (Ln R n) (fun z => c0 (z - ce)) x‖
        = ∫ x in E37P21.cubeL (Ln R n), ‖c0 (x - ce)‖ := by
      refine setIntegral_congr_fun (E37P21.cubeL_measurable _) fun x hx => ?_
      have := (E37P21.periodise_eq_near (Ln_gt n) hR hsupp hx).self_of_nhds
      show ‖_‖ = ‖_‖
      rw [hce, this]
    rw [e]
    have hi : Integrable (fun x => ‖c0 x‖) :=
      (h.1.continuous.norm).integrable_of_hasCompactSupport (compact_of hsupp).norm
    refine (setIntegral_le_integral (hi.comp_sub_right ce)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans (le_of_eq ?_)
    exact integral_sub_right_eq_self (fun x => ‖c0 x‖) ce
  high := fun n j m => by
    set ce := E37P21.centre (Ln R n) with hce
    have e : ∫ x in E37P21.cubeL (Ln R n), ‖Diter j m (E37P21.periodise (Ln R n) (fun z => c0 (z - ce))) x‖^2
        = ∫ x in E37P21.cubeL (Ln R n), ‖Diter j m c0 (x - ce)‖^2 := by
      refine setIntegral_congr_fun (E37P21.cubeL_measurable _) fun x hx => ?_
      have hev : E37P21.periodise (Ln R n) (fun z => c0 (z - ce)) =ᶠ[𝓝 x] fun y => c0 (y - ce) := by
        rw [hce]
        exact E37P21.periodise_eq_near (Ln_gt n) hR hsupp hx
      have h1 := (Diter_congr j hev m).self_of_nhds
      rw [Diter_shift] at h1
      show ‖_‖^2 = ‖_‖^2
      rw [h1]
    rw [e]
    have hi := int_Diter h hsupp j m
    refine (setIntegral_le_integral (hi.comp_sub_right ce)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans (le_of_eq ?_)
    exact integral_sub_right_eq_self (fun x => ‖Diter j m c0 x‖^2) ce
  small := hsmall
  lim := fun x => by
    refine (tendsto_const_nhds (x := c0 x)).congr' ?_
    filter_upwards [(Ln_tendsto R).eventually_gt_atTop (2 * ‖x‖)] with n hn
    have hmem : x + E37P21.centre (Ln R n) ∈ E37P21.cubeL (Ln R n) := by
      intro i
      have h1 := abs_le.1 (E37P21.coord_le x i)
      simp only [PiLp.add_apply, E37P21.centre_apply, Set.mem_Ico]
      constructor <;> linarith [h1.1, h1.2]
    have := (E37P21.periodise_eq_near (Ln_gt n) hR hsupp hmem).self_of_nhds
    rw [this, add_sub_cancel_right]

theorem solution_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (512 / 3 * π^2) * ν^4) :
    ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
      NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u c0 ∧ SmoothHalf u ∧ SmoothHalf p ∧
      Clay.NavierStokes.FiniteEnergy u ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖u t x‖^2) ∧ ∫ x, ‖u t x‖^2 ≤ E37P21.energyR3 c0) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖dx (u t) j x‖^2) ∧
        ∫ x, ∑ j, ‖dx (u t) j x‖^2
          ≤ E37P21.gradR3 c0 * Gb θ) :=
  (approxCompact hR h hsupp hsmall).solution hν hθ hθ1

theorem solR3_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (512 / 3 * π^2) * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  obtain ⟨u, p, h1, h2, h3, h4, h5, h6, _⟩ := solution_compact hν hθ hθ1 hR c0 h hsupp hsmall
  exact ⟨u, p, h1, h2, h3, h4, h5, h6⟩

lemma margin_sharp {P ν : ℝ} (hν : 0 < ν) (hP : 0 ≤ P) (h : P < 512 / 3 * π ^ 2 * ν ^ 4) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ P ≤ θ ^ 4 * (512 / 3 * π ^ 2) * ν ^ 4 := by
  have hB : 0 < 512 / 3 * π ^ 2 * ν ^ 4 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = P / (512 / 3 * π ^ 2 * ν ^ 4) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg hP hB.le
  have r1 : r < 1 := by rw [hr, div_lt_one hB]; exact h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt r) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; exact Real.sqrt_nonneg _
  have θ4 : θ ^ 4 = r := by
    have a : θ ^ 2 = Real.sqrt r := by rw [hθ, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, a, Real.sq_sqrt r0]
  have θ1 : θ < 1 := by
    by_contra hc
    have : (1:ℝ) ≤ θ ^ 4 := one_le_pow₀ (not_lt.1 hc)
    linarith
  refine ⟨θ, θ0, θ1, le_of_eq ?_⟩
  rw [θ4, hr]
  have := hν.ne'
  have := Real.pi_ne_zero
  field_simp

theorem solR3_sharp {ν : ℝ} (hν : 0 < ν) (c0 : E → E) (h : SmoothDivFree c0) (hd : Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 512 / 3 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  have hf : Rapid c0 := ⟨h.1, hd⟩
  have hfd : ∀ j, Rapid (fun x => dx c0 j x) := fun j => rapid_dx hf j
  have hfD : ∀ j m, Rapid (Diter j m c0) := fun j m => rapid_Diter hf j m

  choose Cv hCv0 hCv using rapid_val hf 8
  choose Cg hCg0 hCg using fun j => rapid_val (hfd j) 8
  choose Ch hCh0 hCh using fun (jm : Fin 3 × ℕ) => rapid_val (hfD jm.1 jm.2) 8
  set E0 := E37P21.energyR3 c0 with hE0
  set G0 := E37P21.gradR3 c0 with hG0
  have hE00 : 0 ≤ E0 := integral_nonneg fun _ => sq_nonneg _
  have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

  have hroom : ∀ᶠ ε : ℝ in 𝓝[>] 0, (E0 + ε) * (G0 + ε) < 512 / 3 * π^2 * ν^4 := by
    have hc : Tendsto (fun ε : ℝ => (E0 + ε) * (G0 + ε)) (𝓝[>] 0) (𝓝 ((E0 + 0) * (G0 + 0))) :=
      (((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero, add_zero] at hc
    exact hc.eventually (Iio_mem_nhds hsmall)
  obtain ⟨ε, hε, hε0⟩ := (hroom.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  obtain ⟨θ, t0, t1, t2⟩ := margin_sharp hν (mul_nonneg (add_nonneg hE00 hε0.le) (add_nonneg hG00 hε0.le)) hε
  set av : ℝ := 2 * Tc Cv * (∫ x, ‖c0 x‖) + Tc Cv ^2 with hav
  set ag : ℝ := ∑ j, (2 * Tc (Cg j) * (∫ x, ‖dx c0 j x‖) + Tc (Cg j) ^2) with hag
  have av0 : 0 ≤ av := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn hCv0))
    (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)
  have ag0 : 0 ≤ ag := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn (hCg0 j)))
    (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)
  set N : ℝ := 1 + (av + ag) / ε with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact le_add_of_nonneg_right (div_nonneg (add_nonneg av0 ag0) hε0.le)
  set L : ℕ → ℝ := fun n => N + n with hLd
  have L1 : ∀ n, 1 ≤ L n := fun n => by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hLd]; linarith
  have Lt : Tendsto L atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have herr : ∀ n, (av + ag) / L n ≤ ε := by
    intro n
    have hL0 : 0 < L n := lt_of_lt_of_le one_pos (L1 n)
    rw [div_le_iff₀ hL0]
    have h1 : (av + ag) / ε ≤ L n := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      simp only [hLd, hN]; linarith
    rw [div_le_iff₀ hε0] at h1
    linarith
  set c : ℕ → E → E := fun n x => Pz (L n) c0 (x - E37P21.centre (L n)) with hcd
  have csm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (c n) := fun n =>
    (smooth_Pz (L1 n) hf).comp (contDiff_id.sub contDiff_const)
  have cdx : ∀ n j x, dx (c n) j x = Pz (L n) (fun y => dx c0 j y) (x - E37P21.centre (L n)) := by
    intro n j x
    rw [← dx_Pz (L1 n) hf]
    unfold Clay.NavierStokes.dx
    simp only [hcd]
    rw [fderiv_comp_sub]
  have cdiv : ∀ n x, div (c n) x = 0 := by
    intro n x
    unfold Clay.NavierStokes.div
    set y := x - E37P21.centre (L n) with hy
    have e : ∀ j : Fin 3, comp (dx (c n) j x) j
        = ∑' m : Fin 3 → ℤ, (dx c0 j (y + E37P21.lv (L n) m)) j := by
      intro j
      rw [comp_eq, cdx]
      exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).map_tsum (summable_shift (L1 n) (hfd j) y)
    simp_rw [e]
    have sj : ∀ j : Fin 3, Summable (fun m : Fin 3 → ℤ => (dx c0 j (y + E37P21.lv (L n) m)) j) := fun j =>
      (summable_shift (L1 n) (hfd j) y).map (EuclideanSpace.proj j : E →L[ℝ] ℝ)
        (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous
    rw [← Summable.tsum_finsetSum (fun j _ => sj j)]
    have z : ∀ m : Fin 3 → ℤ, ∑ j : Fin 3, (dx c0 j (y + E37P21.lv (L n) m)) j = 0 := by
      intro m
      have h1 := h.2 (y + E37P21.lv (L n) m)
      unfold Clay.NavierStokes.div at h1
      simp only [comp_eq] at h1
      exact h1
    simp [z]
  have hdv : ∀ j n x, ‖Diter j n (c n) x‖ = ‖Diter j n (c n) x‖ := fun _ _ _ => rfl
  let A : Approx ν θ c0 :=
    { L := L
      c := c
      one_le := L1
      tends := Lt
      sdf := fun n => ⟨csm n, cdiv n⟩
      per := fun n j x => by
        simp only [hcd]
        rw [show x + L n • Clay.NavierStokes.e j - E37P21.centre (L n)
          = (x - E37P21.centre (L n)) + L n • Clay.NavierStokes.e j by abel]
        exact Pz_per (L n) c0 j _
      E1 := E0 + ε
      G1 := G0 + ε
      I1 := (∫ x, ‖c0 x‖) + Tc Cv
      Q := fun j m => (∫ x, ‖Diter j m c0 x‖^2)
        + (2 * Tc (Ch (j,m)) * (∫ x, ‖Diter j m c0 x‖) + Tc (Ch (j,m)) ^2)
      energy := fun n => by
        have h1 := (period_bounds (L1 n) hf hCv0 hCv).1
        refine h1.trans (add_le_add le_rfl (le_trans ?_ (herr n)))
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ag0) (le_trans zero_le_one (L1 n))
      gradb := fun n => by
        unfold E37P21.physGL
        have h1 : ∀ j, ∫ x in E37P21.cubeL (L n), ‖dx (c n) j x‖^2
            ≤ (∫ x, ‖dx c0 j x‖^2) + (2 * Tc (Cg j) * (∫ x, ‖dx c0 j x‖) + Tc (Cg j) ^2) / L n := by
          intro j
          simp_rw [cdx]
          exact (period_bounds (L1 n) (hfd j) (hCg0 j) (hCg j)).1
        refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← hag]
        refine add_le_add le_rfl (le_trans ?_ (herr n))
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left av0) (le_trans zero_le_one (L1 n))
      l1 := fun n => (period_bounds (L1 n) hf hCv0 hCv).2
      high := fun n j m => by
        have e : ∀ x, Diter j m (c n) x = Pz (L n) (Diter j m c0) (x - E37P21.centre (L n)) := by
          intro x
          simp only [hcd]
          rw [Diter_shift, Diter_Pz (L1 n) hf]
        simp_rw [e]
        have h1 := (period_bounds (L1 n) (hfD j m) (hCh0 (j,m)) (hCh (j,m))).1
        refine h1.trans (add_le_add le_rfl ?_)
        exact div_le_self (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn (hCh0 (j,m))))
          (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)) (L1 n)
      small := t2
      lim := fun x => by
        have e : ∀ n, c n (x + E37P21.centre (L n)) = Pz (L n) c0 x := fun n => by
          simp only [hcd]
          rw [add_sub_cancel_right]
        simp_rw [e]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hb : Tendsto (fun n => Tc Cv * (L n ^8)⁻¹) atTop (𝓝 (Tc Cv * 0)) :=
          ((tendsto_pow_atTop (n := 8) (by norm_num)).comp Lt).inv_tendsto_atTop.const_mul _
        rw [mul_zero] at hb
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
        filter_upwards [Lt.eventually_ge_atTop (2 * ‖x‖)] with n hn
        refine tail (L1 n) hf hCv0 hCv fun i => ?_
        have h1 := E37P21.coord_le x i
        linarith }
  obtain ⟨u, p, h1, h2, h3, h4, h5, h6, _⟩ := A.solution hν t0 t1
  exact ⟨u, p, h1, h2, h3, h4, h5, h6⟩

end Jacobs.Geometry.Whole

#print axioms Jacobs.Geometry.Whole.family'
#print axioms Jacobs.Geometry.Whole.solR3_sharp
