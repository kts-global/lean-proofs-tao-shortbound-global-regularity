import E37_WhatSurvives
import E37P21_Gradient_v2

set_option autoImplicit false

open MeasureTheory Set
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.K5.Closed (modeSq_nn)
open scoped BigOperators Real

namespace Jacobs.Geometry.Periodic

noncomputable section

abbrev R3 := ℝ × ℝ × ℝ

def unit : Measure ℝ := volume.restrict (Icc 0 1)
def box : Measure R3 := unit.prod (unit.prod unit)

instance : IsProbabilityMeasure unit := ⟨by unfold unit; simp [Real.volume_Icc]⟩
instance : IsProbabilityMeasure box := by unfold box; infer_instance

lemma integrable_box {E : Type*} [NormedAddCommGroup E] (g : R3 → E) (hg : Continuous g) :
    Integrable g box := by
  have e : box = (volume : Measure R3).restrict (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) := by
    unfold box unit
    rw [Measure.prod_restrict, Measure.prod_restrict]
    rfl
  rw [e]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

def wv (k : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * ((k : ℂ) * (x : ℂ)))

lemma wv_add (m n : ℤ) (x : ℝ) : wv (m + n) x = wv m x * wv n x := by
  unfold wv
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_wv (k : ℤ) (x : ℝ) : ‖wv k x‖ = 1 := by
  have e : 2 * (π:ℂ) * Complex.I * ((k : ℂ) * (x : ℂ)) = ((2 * π * k * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold wv
  rw [e]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_wv (k : ℤ) (x : ℝ) : star (wv k x) = wv (-k) x := by
  unfold wv
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  push_cast
  ring

lemma wv_per (k : ℤ) : Function.Periodic (wv k) 1 := fun x => by
  unfold wv
  have e : 2 * (π:ℂ) * Complex.I * ((k : ℂ) * (((x + 1 : ℝ)) : ℂ))
      = 2 * π * Complex.I * ((k : ℂ) * (x : ℂ)) + (k:ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma hasDeriv_wv (k : ℤ) (x : ℝ) : HasDerivAt (wv k) (2 * π * Complex.I * (k:ℂ) * wv k x) x := by
  have h : HasDerivAt (fun t : ℝ => 2 * (π:ℂ) * Complex.I * ((k : ℂ) * (t : ℂ))) (2 * π * Complex.I * (k:ℂ)) x := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k:ℂ)).const_mul (2 * (π:ℂ) * Complex.I)
    simpa using this
  show HasDerivAt (fun t : ℝ => Complex.exp (2 * π * Complex.I * ((k : ℂ) * (t : ℂ)))) _ x
  refine h.cexp.congr_deriv ?_
  unfold wv
  ring

lemma cont_wv (k : ℤ) : Continuous (wv k) := by
  unfold wv; fun_prop

def ec (n : Mode) (p : R3) : ℂ := wv (n 0) p.1 * (wv (n 1) p.2.1 * wv (n 2) p.2.2)

lemma ec_add (m n : Mode) (p : R3) : ec (m + n) p = ec m p * ec n p := by
  simp only [ec, Pi.add_apply, wv_add]; ring

lemma norm_ec (n : Mode) (p : R3) : ‖ec n p‖ = 1 := by simp [ec, norm_wv]

lemma star_ec (n : Mode) (p : R3) : star (ec n p) = ec (-n) p := by
  simp only [ec, star_mul', star_wv, Pi.neg_apply]

lemma cont_ec (n : Mode) : Continuous (ec n) :=
  ((cont_wv _).comp continuous_fst).mul (((cont_wv _).comp (continuous_fst.comp continuous_snd)).mul
    ((cont_wv _).comp (continuous_snd.comp continuous_snd)))

lemma int_wv (k : ℤ) : ∫ x, wv k x ∂unit = if k = 0 then 1 else 0 := by
  unfold unit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · simp [h, wv]
  · have c0 : (2 * (π:ℂ) * Complex.I * (k:ℂ)) ≠ 0 := by
      simp [h, Real.pi_ne_zero]
    have e : wv k = fun x : ℝ => Complex.exp ((2 * π * Complex.I * (k:ℂ)) * (x:ℂ)) := by
      funext x; unfold wv; congr 1; ring
    rw [e, integral_exp_mul_complex c0]
    have o : Complex.exp (2 * π * Complex.I * (k:ℂ) * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [o]
    simp

lemma int_ec (n : Mode) : ∫ p, ec n p ∂box = if n = 0 then 1 else 0 := by
  unfold box ec
  rw [integral_prod_mul (f := wv (n 0)) (g := fun q : ℝ × ℝ => wv (n 1) q.1 * wv (n 2) q.2),
    integral_prod_mul (f := wv (n 1)) (g := wv (n 2)), int_wv, int_wv, int_wv]
  by_cases h : n = 0
  · simp [h]
  · rw [if_neg h]
    by_cases h0 : n 0 = 0
    · by_cases h1 : n 1 = 0
      · have h2 : n 2 ≠ 0 := fun h2 => h (funext fun i => by fin_cases i <;> simpa)
        simp [h2]
      · simp [h1]
    · simp [h0]

def ser (a : Mode → ℂ) (p : R3) : ℂ := ∑' n, a n * ec n p

variable {a b c : Mode → ℂ}

lemma summ_ser (ha : Summable fun n => ‖a n‖) (p : R3) : Summable fun n => ‖a n * ec n p‖ :=
  ha.congr fun n => by rw [norm_mul, norm_ec, mul_one]

lemma cont_ser (ha : Summable fun n => ‖a n‖) : Continuous (ser a) :=
  continuous_tsum (fun n => continuous_const.mul (cont_ec n)) ha (fun n p => by rw [norm_mul, norm_ec, mul_one])

lemma norm_ser_le (ha : Summable fun n => ‖a n‖) (p : R3) : ‖ser a p‖ ≤ ∑' n, ‖a n‖ :=
  (norm_tsum_le_tsum_norm (summ_ser ha p)).trans (le_of_eq (tsum_congr fun n => by rw [norm_mul, norm_ec, mul_one]))

lemma int_ec_ser (hc : Summable fun n => ‖c n‖) (m : Mode) : ∫ p, ec m p * ser c p ∂box = c (-m) := by
  have e1 : (fun p => ec m p * ser c p) = fun p => ∑' l, c l * ec (m + l) p := funext fun p => by
    unfold ser; rw [← tsum_mul_left]; exact tsum_congr fun l => by rw [ec_add]; ring
  rw [e1, ← integral_tsum_of_summable_integral_norm
    (fun l => integrable_box (fun p => c l * ec (m + l) p) (continuous_const.mul (cont_ec _)))]
  · have t : ∀ l, ∫ p, c l * ec (m + l) p ∂box = if l = -m then c l else 0 := fun l => by
      rw [integral_const_mul, int_ec]
      by_cases h : l = -m
      · simp [h]
      · rw [if_neg h, if_neg (fun h' => h (eq_neg_of_add_eq_zero_right h')), mul_zero]
    rw [tsum_congr t, tsum_eq_single (-m) (fun l hl => if_neg hl), if_pos rfl]
  · refine hc.congr fun l => ?_
    simp [norm_ec]

lemma int_ser2 (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    ∫ p, ser a p * ser b p ∂box = ∑' m, a m * b (-m) := by
  have e1 : (fun p => ser a p * ser b p) = fun p => ∑' m, a m * (ec m p * ser b p) := funext fun p => by
    show (∑' m, a m * ec m p) * ser b p = _
    rw [← tsum_mul_right]; exact tsum_congr fun m => by ring
  have ct : ∀ m, Continuous fun p => a m * (ec m p * ser b p) := fun m =>
    continuous_const.mul ((cont_ec m).mul (cont_ser hb))
  rw [e1, ← integral_tsum_of_summable_integral_norm (fun m => integrable_box _ (ct m))]
  · exact tsum_congr fun m => by rw [integral_const_mul, int_ec_ser hb]
  · refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun p => norm_nonneg _) (fun m => ?_)
      (ha.mul_right (∑' n, ‖b n‖))
    have h : ∫ p, ‖a m * (ec m p * ser b p)‖ ∂box ≤ ∫ _p, ‖a m‖ * ∑' n, ‖b n‖ ∂box :=
      integral_mono (integrable_box _ (ct m).norm) (integrable_const _) fun p => by
        rw [norm_mul, norm_mul, norm_ec, one_mul]
        exact mul_le_mul_of_nonneg_left (norm_ser_le hb p) (norm_nonneg _)
    simpa using h

lemma int_ser3 (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (hc : Summable fun n => ‖c n‖) :
    ∫ p, ser a p * ser b p * ser c p ∂box = ∑' q : Mode × Mode, a q.1 * b q.2 * c (-(q.1 + q.2)) := by
  have e1 : (fun p => ser a p * ser b p * ser c p)
      = fun p => ∑' q : Mode × Mode, a q.1 * b q.2 * (ec (q.1 + q.2) p * ser c p) := funext fun p => by
    have h := tsum_mul_tsum_of_summable_norm (summ_ser ha p) (summ_ser hb p)
    show (∑' m, a m * ec m p) * (∑' m, b m * ec m p) * ser c p = _
    rw [h, ← tsum_mul_right]; exact tsum_congr fun q => by rw [ec_add]; ring
  have ct : ∀ q : Mode × Mode, Continuous fun p => a q.1 * b q.2 * (ec (q.1 + q.2) p * ser c p) := fun q =>
    continuous_const.mul ((cont_ec _).mul (cont_ser hc))
  rw [e1, ← integral_tsum_of_summable_integral_norm (fun q => integrable_box _ (ct q))]
  · exact tsum_congr fun q => by rw [integral_const_mul, int_ec_ser hc]
  · have s := (Summable.mul_of_nonneg ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right
      (∑' n, ‖c n‖)
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun p => norm_nonneg _) (fun q => ?_) s
    have h : ∫ p, ‖a q.1 * b q.2 * (ec (q.1 + q.2) p * ser c p)‖ ∂box
        ≤ ∫ _p, ‖a q.1‖ * ‖b q.2‖ * ∑' n, ‖c n‖ ∂box :=
      integral_mono (integrable_box _ (ct q).norm) (integrable_const _) fun p => by
        rw [norm_mul, norm_mul, norm_mul, norm_ec, one_mul]
        exact mul_le_mul_of_nonneg_left (norm_ser_le hc p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa using h

lemma summ3 (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (hc : Summable fun n => ‖c n‖) :
    Summable fun q : Mode × Mode => a q.1 * b q.2 * c (-(q.1 + q.2)) :=
  Summable.of_norm_bounded ((Summable.mul_of_nonneg ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right
    (∑' n, ‖c n‖)) fun q => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hc.le_tsum _ fun _ _ => norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma ser_real (h : ∀ k, a (-k) = star (a k)) (p : R3) : (ser a p).im = 0 := by
  have hs : star (ser a p) = ser a p := by
    unfold ser
    rw [tsum_star]
    have e : (fun n => star (a n * ec n p)) = (fun n => a n * ec n p) ∘ (Equiv.neg Mode) := funext fun n => by
      show star (a n * ec n p) = a (-n) * ec (-n) p
      rw [star_mul', star_ec, h]
    rw [e]
    exact (Equiv.neg Mode).tsum_eq (fun n => a n * ec n p)
  exact Complex.conj_eq_iff_im.1 hs

lemma ser_ofReal (h : ∀ k, a (-k) = star (a k)) (p : R3) : ser a p = ((ser a p).re : ℂ) :=
  Complex.ext (by simp) (by simp [ser_real h p])

lemma parseval_real (h : ∀ k, a (-k) = star (a k)) (ha : Summable fun n => ‖a n‖) :
    HasSum (fun m => ‖a m‖ ^ 2) (∫ p, (ser a p).re ^ 2 ∂box) := by
  have s2 : Summable fun m => ‖a m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) (ha.mul_right (∑' n, ‖a n‖))
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (ha.le_tsum _ fun _ _ => norm_nonneg _) (norm_nonneg _)
  have key : ((∫ p, (ser a p).re ^ 2 ∂box : ℝ) : ℂ) = ((∑' m, ‖a m‖ ^ 2 : ℝ) : ℂ) := by
    have e : (fun p => (((ser a p).re ^ 2 : ℝ) : ℂ)) = fun p => ser a p * ser a p := funext fun p => by
      rw [pow_two, Complex.ofReal_mul, ← ser_ofReal h p]
    rw [← integral_complex_ofReal, e, int_ser2 ha ha, Complex.ofReal_tsum]
    exact tsum_congr fun m => by rw [h m, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_injective key]
  exact s2.hasSum

def dF (i : Fin 3) (f : Field) : Field := fun k a => (2 * π * Complex.I * (k i : ℂ)) * f k a

lemma norm_dF (i : Fin 3) (f : Field) (k : Mode) (a : Fin 3) :
    ‖dF i f k a‖ = 2 * π * |((k i : ℤ) : ℝ)| * ‖f k a‖ := by
  simp only [dF, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_ofNat]
  ring

lemma inHs_dF {s : ℝ} {f : Field} (hf : InHs (s + 1) f) (i : Fin 3) : InHs s (dF i f) := fun a => by
  have h : Summable fun k => weight (s + 1) k ^ 2 * ‖f k a‖ ^ 2 := hf a
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_)
    (h.mul_left (4 * π ^ 2))
  have m0 := modeSq_nn k
  have c : (((k i : ℤ) : ℝ)) ^ 2 ≤ 1 + modeSq k := by
    have : (((k i : ℤ) : ℝ)) ^ 2 ≤ modeSq k :=
      Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have e : weight (s + 1) k ^ 2 = weight s k ^ 2 * (1 + modeSq k) := by
    rw [OpenObligations.Torus.Lowreg.wsq, OpenObligations.Torus.Lowreg.wsq, Real.rpow_add (by linarith),
      Real.rpow_one]
  show weight s k ^ 2 * ‖dF i f k a‖ ^ 2 ≤ 4 * π ^ 2 * (weight (s + 1) k ^ 2 * ‖f k a‖ ^ 2)
  rw [norm_dF, e, mul_pow, mul_pow, mul_pow, sq_abs]
  have : 0 ≤ weight s k ^ 2 * (π ^ 2 * ‖f k a‖ ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left c this]

lemma summ_coeff {g : Field} (hg : InHs 2 g) (a : Fin 3) : Summable fun k => ‖g k a‖ :=
  E37P21.summable_coeff_norm hg a

lemma real_dF {f : Field} (hr : IsRealField f) (i : Fin 3) : IsRealField (dF i f) := fun k a => by
  simp only [dF, hr k a, star_mul', Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_ofNat, Pi.neg_apply, Int.cast_neg]
  ring

lemma divFree_dF {f : Field} (hd : DivFree f) (v : Fin 3) : DivFree (dF v f) := fun k => by
  have e : ∑ i, (k i : ℂ) * dF v f k i = (2 * π * Complex.I * (k v : ℂ)) * ∑ i, (k i : ℂ) * f k i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold dF; ring
  rw [e, hd k, mul_zero]

def U (f : Field) (i a : Fin 3) (p : R3) : ℝ := (ser (fun k => dF i f k a) p).re

def Sm (f : Field) (i j : Fin 3) (p : R3) : ℝ := (U f i j p + U f j i p) / 2

def om (f : Field) (a : Fin 3) : Mode → ℂ := fun k => (2 * π : ℂ) * vort f k a

lemma ser_sub (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (p : R3) :
    ser (fun k => a k - b k) p = ser a p - ser b p := by
  unfold ser
  rw [← Summable.tsum_sub (summ_ser ha p).of_norm (summ_ser hb p).of_norm]
  exact tsum_congr fun k => by ring

theorem stretching_eq_det {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f = -4 * ∫ p, (Matrix.of fun i j => Sm f i j p).det ∂box := by
  have h3' : InHs (2 + 1) f := by norm_num; exact h3
  have sd : ∀ i a, Summable fun k => ‖dF i f k a‖ := fun i a => summ_coeff (inHs_dF h3' i) a
  have hv : InHs 2 (vort f) := vort_inHs h3'
  have so : ∀ a, Summable fun k => ‖om f a k‖ := fun a =>
    ((summ_coeff hv a).mul_left (2 * π)).congr fun k => by
      unfold om
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_ofNat]
  have cA : ∀ i a, Continuous (ser fun k => dF i f k a) := fun i a => cont_ser (sd i a)
  have cW : ∀ a, Continuous (ser (om f a)) := fun a => cont_ser (so a)
  have cU : ∀ i a, Continuous (U f i a) := fun i a => Complex.continuous_re.comp (cA i a)
  have stepA : ∫ p, (∑ a, ∑ i, ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p) ∂box
      = ((4 * π ^ 2 : ℝ) : ℂ) * (2 * π * Complex.I) * ∑' q, tri3 (vort f) f (vort f) q := by
    set σ : Mode × Mode ≃ Mode × Mode := Equiv.prodCongr (Equiv.neg Mode) (Equiv.refl Mode) with hσ
    have one : ∀ a i, ∫ p, ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p ∂box
        = ∑' q : Mode × Mode, om f a (-q.1) * om f i q.2 * dF i f (-(-q.1 + q.2)) a := fun a i => by
      rw [int_ser3 (so a) (so i) (sd i a)]
      exact (σ.tsum_eq (fun q : Mode × Mode => om f a q.1 * om f i q.2 * dF i f (-(q.1 + q.2)) a)).symm
    have su : ∀ a i, Summable fun q : Mode × Mode => om f a (-q.1) * om f i q.2 * dF i f (-(-q.1 + q.2)) a :=
      fun a i => (Equiv.summable_iff σ).2 (summ3 (so a) (so i) (sd i a))
    have it : ∀ a i, Integrable (fun p => ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p) box :=
      fun a i => integrable_box _ (((cW a).mul (cW i)).mul (cA i a))
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun i _ => it a i)]
    have inner : ∀ a, ∫ p, (∑ i, ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p) ∂box
        = ∑ i, ∑' q : Mode × Mode, om f a (-q.1) * om f i q.2 * dF i f (-(-q.1 + q.2)) a := fun a => by
      rw [integral_finsetSum _ (fun i _ => it a i)]
      exact Finset.sum_congr rfl fun i _ => one a i
    rw [Finset.sum_congr rfl fun a _ => inner a, ← tsum_mul_left]
    have sw : (∑ a, ∑ i, ∑' q : Mode × Mode, om f a (-q.1) * om f i q.2 * dF i f (-(-q.1 + q.2)) a)
        = ∑' q : Mode × Mode, ∑ a, ∑ i, om f a (-q.1) * om f i q.2 * dF i f (-(-q.1 + q.2)) a := by
      rw [Summable.tsum_finsetSum fun a _ => summable_sum fun i _ => su a i]
      exact Finset.sum_congr rfl fun a _ => (Summable.tsum_finsetSum fun i _ => su a i).symm
    rw [sw]
    refine tsum_congr fun q => ?_
    have wr : ∀ a, om f a (-q.1) = (2 * π : ℂ) * star (vort f q.1 a) := fun a => by
      unfold om; rw [vort_real hr q.1 a]
    have en : -(-q.1 + q.2) = q.1 - q.2 := by abel
    simp only [Fin.sum_univ_three, tri3, en]
    simp only [wr]
    simp only [om, dF]
    push_cast
    ring
  have tr : ∀ p, U f 0 0 p + U f 1 1 p + U f 2 2 p = 0 := fun p => by
    have h : ser (fun k => dF 0 f k 0) p + ser (fun k => dF 1 f k 1) p + ser (fun k => dF 2 f k 2) p = 0 := by
      unfold ser
      rw [← Summable.tsum_add (summ_ser (sd 0 0) p).of_norm (summ_ser (sd 1 1) p).of_norm,
        ← Summable.tsum_add ((summ_ser (sd 0 0) p).of_norm.add (summ_ser (sd 1 1) p).of_norm)
          (summ_ser (sd 2 2) p).of_norm]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      have h0 := hd k
      rw [Fin.sum_univ_three] at h0
      unfold dF
      linear_combination (2 * (π:ℂ) * Complex.I * ec k p) * h0
    have := congrArg Complex.re h
    unfold U
    simpa only [Complex.add_re, Complex.zero_re] using this
  have A_r : ∀ i a p, ser (fun k => dF i f k a) p = (U f i a p : ℂ) := fun i a p =>
    ser_ofReal (fun k => real_dF hr i k a) p
  have w0 : ∀ p, ser (om f 0) p = ((U f 1 2 p - U f 2 1 p : ℝ) : ℂ) := fun p => by
    have e : om f 0 = fun k => dF 1 f k 2 - dF 2 f k 1 := funext fun k => by
      simp [om, vort, dF]; ring
    rw [e, ser_sub (sd 1 2) (sd 2 1), A_r, A_r, Complex.ofReal_sub]
  have w1 : ∀ p, ser (om f 1) p = ((U f 2 0 p - U f 0 2 p : ℝ) : ℂ) := fun p => by
    have e : om f 1 = fun k => dF 2 f k 0 - dF 0 f k 2 := funext fun k => by
      simp [om, vort, dF]; ring
    rw [e, ser_sub (sd 2 0) (sd 0 2), A_r, A_r, Complex.ofReal_sub]
  have w2 : ∀ p, ser (om f 2) p = ((U f 0 1 p - U f 1 0 p : ℝ) : ℂ) := fun p => by
    have e : om f 2 = fun k => dF 0 f k 1 - dF 1 f k 0 := funext fun k => by
      simp [om, vort, dF]; ring
    rw [e, ser_sub (sd 0 1) (sd 1 0), A_r, A_r, Complex.ofReal_sub]
  have ptB : ∀ p, (∑ a, ∑ i, ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p)
      = ((4 * (Matrix.of fun a i => U f i a p).det - 4 * (Matrix.of fun i j => Sm f i j p).det : ℝ) : ℂ) := fun p => by
    simp only [Fin.sum_univ_three, w0, w1, w2, A_r, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have h22 : U f 2 2 p = -U f 0 0 p - U f 1 1 p := by linarith [tr p]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Sm, h22]
    ring
  have cM : Continuous fun p => (Matrix.of fun a i => U f i a p).det :=
    Continuous.matrix_det (continuous_pi fun a => continuous_pi fun i => cU i a)
  have cS : Continuous fun p => (Matrix.of fun i j => Sm f i j p).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ((cU i j).add (cU j i)).div_const 2)
  have stepC : ∫ p, (Matrix.of fun a i => U f i a p).det ∂box = 0 := by
    set T : Fin 3 → Fin 3 → Fin 3 → R3 → ℂ := fun i j k p =>
      ser (fun m => dF i f m 0) p * ser (fun m => dF j f m 1) p * ser (fun m => dF k f m 2) p with hT
    have Th : ∀ i j k, HasSum (fun q : Mode × Mode => dF i f q.1 0 * dF j f q.2 1 * dF k f (-(q.1 + q.2)) 2)
        (∫ p, T i j k p ∂box) := fun i j k => by
      have e : ∫ p, T i j k p ∂box = ∑' q : Mode × Mode, dF i f q.1 0 * dF j f q.2 1 * dF k f (-(q.1 + q.2)) 2 :=
        int_ser3 (sd i 0) (sd j 1) (sd k 2)
      rw [e]
      exact (summ3 (sd i 0) (sd j 1) (sd k 2)).hasSum
    have comb := (((((Th 0 1 2).sub (Th 0 2 1)).sub (Th 1 0 2)).add (Th 1 2 0)).add (Th 2 0 1)).sub (Th 2 1 0)
    have I0 := comb.unique (hasSum_zero.congr_fun fun q => by
      simp only [dF, Pi.neg_apply, Pi.add_apply, Int.cast_neg, Int.cast_add]; ring)
    have it : ∀ i j k, Integrable (T i j k) box := fun i j k =>
      integrable_box _ (((cA i 0).mul (cA j 1)).mul (cA k 2))
    have dc : ∀ p, (((Matrix.of fun a i => U f i a p).det : ℝ) : ℂ)
        = T 0 1 2 p - T 0 2 1 p - T 1 0 2 p + T 1 2 0 p + T 2 0 1 p - T 2 1 0 p := fun p => by
      simp only [hT, A_r, Matrix.det_fin_three, Matrix.of_apply]
      push_cast
      ring
    have z : ((∫ p, (Matrix.of fun a i => U f i a p).det ∂box : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal, integral_congr_ae (Filter.Eventually.of_forall dc),
        integral_sub, integral_add, integral_add, integral_sub, integral_sub]
      · exact I0
      all_goals
        repeat' first
          | exact it _ _ _
          | apply Integrable.sub
          | apply Integrable.add
    exact_mod_cast z
  have J : ∫ p, (∑ a, ∑ i, ser (om f a) p * ser (om f i) p * ser (fun k => dF i f k a) p) ∂box
      = ((-4 * ∫ p, (Matrix.of fun i j => Sm f i j p).det ∂box : ℝ) : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall ptB), integral_complex_ofReal,
      integral_sub ((integrable_box _ cM).const_mul 4) ((integrable_box _ cS).const_mul 4),
      integral_const_mul, integral_const_mul, stepC]
    congr 1
    ring
  have K : (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑' q, tri3 (vort f) f (vort f) q)
      = ((-4 * ∫ p, (Matrix.of fun i j => Sm f i j p).det ∂box : ℝ) : ℂ) := by
    rw [← J, stepA]; ring
  unfold stretching
  rw [K, Complex.ofReal_re]

def sco (f : Field) (i j : Fin 3) : Mode → ℂ := fun k => (dF i f k j + dF j f k i) / 2

lemma real_sco {f : Field} (hr : IsRealField f) (i j : Fin 3) : ∀ k, sco f i j (-k) = star (sco f i j k) := fun k => by
  unfold sco
  rw [real_dF hr i k j, real_dF hr j k i]
  simp only [Complex.star_def, map_div₀, map_add, map_ofNat]

lemma summ_sco {f : Field} (h3 : InHs 3 f) (i j : Fin 3) : Summable fun k => ‖sco f i j k‖ := by
  have h3' : InHs (2 + 1) f := by norm_num; exact h3
  have sd : ∀ i a, Summable fun k => ‖dF i f k a‖ := fun i a => summ_coeff (inHs_dF h3' i) a
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (((sd i j).add (sd j i)).div_const 2)
  unfold sco
  rw [norm_div, RCLike.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

lemma Sm_eq {f : Field} (h3 : InHs 3 f) (i j : Fin 3) (p : R3) : Sm f i j p = (ser (sco f i j) p).re := by
  have h3' : InHs (2 + 1) f := by norm_num; exact h3
  have sd : ∀ i a, Summable fun k => ‖dF i f k a‖ := fun i a => summ_coeff (inHs_dF h3' i) a
  have e : ser (sco f i j) p = (ser (fun k => dF i f k j) p + ser (fun k => dF j f k i) p) / 2 := by
    unfold ser sco
    rw [← Summable.tsum_add (summ_ser (sd i j) p).of_norm (summ_ser (sd j i) p).of_norm, ← tsum_div_const]
    exact tsum_congr fun k => by ring
  rw [e]
  unfold Sm U
  rw [Complex.div_ofNat_re, Complex.add_re]

lemma sum_sco_sq {f : Field} (hd : DivFree f) (k : Mode) :
    ∑ i, ∑ j, ‖sco f i j k‖ ^ 2 = waveSq k * modeE f k / 2 := by
  have e : ∀ i j, sco f i j k = ((π : ℂ) * Complex.I) * ((k i : ℂ) * f k j + (k j : ℂ) * f k i) := fun i j => by
    unfold sco dF; ring
  have h := hd k
  rw [Fin.sum_univ_three] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
  simp only [e, waveSq, modeSq, modeE, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_I, mul_one, Fin.sum_univ_three]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
  linear_combination (2 * π ^ 2 * (((k 0 : ℤ) : ℝ) * (f k 0).re + ((k 1 : ℤ) : ℝ) * (f k 1).re
      + ((k 2 : ℤ) : ℝ) * (f k 2).re)) * hre
    + (2 * π ^ 2 * (((k 0 : ℤ) : ℝ) * (f k 0).im + ((k 1 : ℤ) : ℝ) * (f k 1).im
      + ((k 2 : ℤ) : ℝ) * (f k 2).im)) * him

theorem hasSum_strain {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    HasSum (fun k => waveSq k * modeE f k) (2 * ∑ i, ∑ j, ∫ p, Sm f i j p ^ 2 ∂box) := by
  have one : ∀ i j, HasSum (fun k => ‖sco f i j k‖ ^ 2) (∫ p, Sm f i j p ^ 2 ∂box) := fun i j => by
    have e : (fun p => Sm f i j p ^ 2) = fun p => (ser (sco f i j) p).re ^ 2 := funext fun p => by
      rw [Sm_eq h3]
    rw [e]
    exact parseval_real (real_sco hr i j) (summ_sco h3 i j)
  have all := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ =>
    hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => one i j
  have h := (all.congr_fun (g := fun k => waveSq k * modeE f k / 2) fun k => (sum_sco_sq hd k).symm).mul_left 2
  exact h.congr_fun fun k => by ring

theorem grad_strain {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    ∑ i, ∑ j, ∫ p, Sm f i j p ^ 2 ∂box = gradSq f / 2 := by
  have h := (hasSum_strain h3 hd hr).tsum_eq
  unfold gradSq
  rw [h]; ring

theorem lap_strain {f : Field} (h4 : InHs 4 f) (hd : DivFree f) (hr : IsRealField f) :
    ∑ v, ∑ i, ∑ j, ∫ p, Sm (dF v f) i j p ^ 2 ∂box = lapSq f / 2 := by
  have h4' : InHs (3 + 1) f := by norm_num; exact h4
  have one : ∀ v, HasSum (fun k => waveSq k * modeE (dF v f) k)
      (2 * ∑ i, ∑ j, ∫ p, Sm (dF v f) i j p ^ 2 ∂box) := fun v =>
    hasSum_strain (inHs_dF h4' v) (divFree_dF hd v) (real_dF hr v)
  have all := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun v _ => one v
  have e : ∀ k, ∑ v, waveSq k * modeE (dF v f) k = waveSq k ^ 2 * modeE f k := fun k => by
    have m : ∀ v, modeE (dF v f) k = 4 * π ^ 2 * (((k v : ℤ) : ℝ)) ^ 2 * modeE f k := fun v => by
      unfold modeE
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_dF, mul_pow, mul_pow, sq_abs]; ring
    simp only [m, waveSq, modeSq, Fin.sum_univ_three]
    ring
  have h := (all.congr_fun (g := fun k => waveSq k ^ 2 * modeE f k) fun k => (e k).symm).tsum_eq
  unfold lapSq
  rw [h, ← Finset.mul_sum]
  ring

lemma sco_dF (f : Field) (v i j : Fin 3) (k : Mode) :
    sco (dF v f) i j k = (2 * π * Complex.I * (k v : ℂ)) * sco f i j k := by
  unfold sco dF; ring

lemma hasDeriv_ser_re {a a' : Mode → ℂ} (ha : Summable fun n => ‖a n‖) (ha' : Summable fun n => ‖a' n‖)
    (g : ℝ → R3) (x : ℝ) (m : Mode → ℤ) (e' : ∀ n, a' n = (2 * π * Complex.I * (m n : ℂ)) * a n)
    (hg : ∀ n t, HasDerivAt (fun s => ec n (g s)) (2 * π * Complex.I * (m n : ℂ) * ec n (g t)) t) :
    HasDerivAt (fun t => (ser a (g t)).re) ((ser a' (g x)).re) x := by
  have h : HasDerivAt (fun t => ∑' n, a n * ec n (g t)) (∑' n, a' n * ec n (g x)) x := by
    refine hasDerivAt_tsum (g := fun n t => a n * ec n (g t)) (g' := fun n t => a' n * ec n (g t))
      (u := fun n => ‖a' n‖) ha' (fun n t => ?_) (fun n t => ?_) (y₀ := x) ?_ x
    · refine ((hg n t).const_mul (a n)).congr_deriv ?_
      rw [e' n]; ring
    · rw [norm_mul, norm_ec, mul_one]
    · exact (summ_ser ha (g x)).of_norm
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

lemma d_ec1 (n : Mode) (y z t : ℝ) :
    HasDerivAt (fun s => ec n (s, y, z)) (2 * π * Complex.I * (n 0 : ℂ) * ec n (t, y, z)) t := by
  show HasDerivAt (fun s => wv (n 0) s * (wv (n 1) y * wv (n 2) z))
    (2 * π * Complex.I * (n 0 : ℂ) * (wv (n 0) t * (wv (n 1) y * wv (n 2) z))) t
  refine ((hasDeriv_wv (n 0) t).mul_const _).congr_deriv ?_
  ring

lemma d_ec2 (n : Mode) (x z t : ℝ) :
    HasDerivAt (fun s => ec n (x, s, z)) (2 * π * Complex.I * (n 1 : ℂ) * ec n (x, t, z)) t := by
  show HasDerivAt (fun s => wv (n 0) x * (wv (n 1) s * wv (n 2) z))
    (2 * π * Complex.I * (n 1 : ℂ) * (wv (n 0) x * (wv (n 1) t * wv (n 2) z))) t
  refine (((hasDeriv_wv (n 1) t).mul_const _).const_mul _).congr_deriv ?_
  ring

lemma d_ec3 (n : Mode) (x y t : ℝ) :
    HasDerivAt (fun s => ec n (x, y, s)) (2 * π * Complex.I * (n 2 : ℂ) * ec n (x, y, t)) t := by
  show HasDerivAt (fun s => wv (n 0) x * (wv (n 1) y * wv (n 2) s))
    (2 * π * Complex.I * (n 2 : ℂ) * (wv (n 0) x * (wv (n 1) y * wv (n 2) t))) t
  refine (((hasDeriv_wv (n 2) t).const_mul _).const_mul _).congr_deriv ?_
  ring

section
variable {f : Field} (h4 : InHs 4 f)
include h4

lemma inHs3_of4 : InHs 3 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h4

lemma inHs3_dF (v : Fin 3) : InHs 3 (dF v f) := inHs_dF (s := 3) (by norm_num; exact h4) v

lemma cont_Sm (i j : Fin 3) : Continuous (Sm f i j) := by
  have e : Sm f i j = fun p => (ser (sco f i j) p).re := funext fun p => Sm_eq (inHs3_of4 h4) i j p
  rw [e]
  exact Complex.continuous_re.comp (cont_ser (summ_sco (inHs3_of4 h4) i j))

lemma cont_Sm_dF (v i j : Fin 3) : Continuous (Sm (dF v f) i j) := by
  have e : Sm (dF v f) i j = fun p => (ser (sco (dF v f) i j) p).re :=
    funext fun p => Sm_eq (inHs3_dF h4 v) i j p
  rw [e]
  exact Complex.continuous_re.comp (cont_ser (summ_sco (inHs3_dF h4 v) i j))

lemma hasDeriv_S1 (i j : Fin 3) (x y z : ℝ) :
    HasDerivAt (fun t => Sm f i j (t, y, z)) (Sm (dF 0 f) i j (x, y, z)) x := by
  have e : (fun t => Sm f i j (t, y, z)) = fun t => (ser (sco f i j) (t, y, z)).re :=
    funext fun t => Sm_eq (inHs3_of4 h4) i j _
  rw [e, Sm_eq (inHs3_dF h4 0)]
  exact hasDeriv_ser_re (summ_sco (inHs3_of4 h4) i j) (summ_sco (inHs3_dF h4 0) i j) (fun t => (t, y, z)) x
    (fun n => n 0) (fun n => sco_dF f 0 i j n) (fun n t => d_ec1 n y z t)

lemma hasDeriv_S2 (i j : Fin 3) (x y z : ℝ) :
    HasDerivAt (fun t => Sm f i j (x, t, z)) (Sm (dF 1 f) i j (x, y, z)) y := by
  have e : (fun t => Sm f i j (x, t, z)) = fun t => (ser (sco f i j) (x, t, z)).re :=
    funext fun t => Sm_eq (inHs3_of4 h4) i j _
  rw [e, Sm_eq (inHs3_dF h4 1)]
  exact hasDeriv_ser_re (summ_sco (inHs3_of4 h4) i j) (summ_sco (inHs3_dF h4 1) i j) (fun t => (x, t, z)) y
    (fun n => n 1) (fun n => sco_dF f 1 i j n) (fun n t => d_ec2 n x z t)

lemma hasDeriv_S3 (i j : Fin 3) (x y z : ℝ) :
    HasDerivAt (fun t => Sm f i j (x, y, t)) (Sm (dF 2 f) i j (x, y, z)) z := by
  have e : (fun t => Sm f i j (x, y, t)) = fun t => (ser (sco f i j) (x, y, t)).re :=
    funext fun t => Sm_eq (inHs3_of4 h4) i j _
  rw [e, Sm_eq (inHs3_dF h4 2)]
  exact hasDeriv_ser_re (summ_sco (inHs3_of4 h4) i j) (summ_sco (inHs3_dF h4 2) i j) (fun t => (x, y, t)) z
    (fun n => n 2) (fun n => sco_dF f 2 i j n) (fun n t => d_ec3 n x y t)

lemma per_S1 (i j : Fin 3) (y z : ℝ) : Function.Periodic (fun t => Sm f i j (t, y, z)) 1 := fun t => by
  have h : ∀ n, ec n (t + 1, y, z) = ec n (t, y, z) := fun n => by
    unfold ec; rw [wv_per (n 0) t]
  simp only [Sm_eq (inHs3_of4 h4), ser, h]

lemma per_S2 (i j : Fin 3) (x z : ℝ) : Function.Periodic (fun t => Sm f i j (x, t, z)) 1 := fun t => by
  have h : ∀ n, ec n (x, t + 1, z) = ec n (x, t, z) := fun n => by
    unfold ec; rw [wv_per (n 1) t]
  simp only [Sm_eq (inHs3_of4 h4), ser, h]

lemma per_S3 (i j : Fin 3) (x y : ℝ) : Function.Periodic (fun t => Sm f i j (x, y, t)) 1 := fun t => by
  have h : ∀ n, ec n (x, y, t + 1) = ec n (x, y, t) := fun n => by
    unfold ec; rw [wv_per (n 2) t]
  simp only [Sm_eq (inHs3_of4 h4), ser, h]

end

end

end Jacobs.Geometry.Periodic

#print axioms Jacobs.Geometry.Periodic.stretching_eq_det
#print axioms Jacobs.Geometry.Periodic.grad_strain
#print axioms Jacobs.Geometry.Periodic.lap_strain
