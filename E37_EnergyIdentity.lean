import E37P29_Preserve_v2
import TaoShortBound.Tao_S547_filled
open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def modeE (f : Field) (k : Mode) : ℝ := ∑ a, ‖f k a‖ ^ 2

def gradSq (f : Field) : ℝ := ∑' k, waveSq k * modeE f k

def transfer (f : Field) (k : Mode) : ℝ := (∑ a, star (f k a) * nonlin f k a).re

lemma modeE_nn (f : Field) (k : Mode) : 0 ≤ modeE f k := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma waveSq_nn (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq; have := OpenObligations.Torus.K5.Closed.modeSq_nn k; positivity

lemma w0 (k : Mode) : weight 0 k = 1 := OpenObligations.Torus.Fidelity.weight_zero k

lemma w1 (k : Mode) : weight 1 k ^ 2 = 1 + modeSq k := by
  rw [OpenObligations.Torus.Lowreg.wsq, Real.rpow_one]

lemma hasSum_hs (s : ℝ) {f : Field} (hf : InHs s f) :
    HasSum (fun k => weight s k ^ 2 * modeE f k) (hsNormSq s f) := by
  have h : HasSum (fun k => ∑ i, weight s k ^ 2 * ‖f k i‖ ^ 2) (∑ i, hsNormSqS s fun k => f k i) :=
    hasSum_sum fun i _ => (hf i).hasSum
  simpa [modeE, Finset.mul_sum, hsNormSq] using h

lemma hasSum_l2 {f : Field} (hf : InHs 0 f) : HasSum (modeE f) (hsNormSq 0 f) := by
  simpa [w0] using hasSum_hs 0 hf

theorem h1_split {f : Field} (hf : InHs 1 f) (h0 : InHs 0 f) :
    Summable (fun k => waveSq k * modeE f k) ∧
      hsNormSq 1 f = hsNormSq 0 f + gradSq f / (4 * π ^ 2) := by
  have a := hasSum_hs 1 hf
  have b := hasSum_l2 h0
  have c := (a.sub b).mul_left (4 * π ^ 2)
  have e : (fun k => 4 * π ^ 2 * (weight 1 k ^ 2 * modeE f k - modeE f k)) = fun k => waveSq k * modeE f k := by
    funext k; rw [w1]; unfold waveSq; ring
  rw [e] at c
  refine ⟨c.summable, ?_⟩
  unfold gradSq
  rw [c.tsum_eq]; field_simp; ring

def tri (f : Field) (p : Mode × Mode) : ℂ :=
  ∑ a, star (f p.1 a) * ((∑ i, f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * f (p.1 - p.2) a)

def exch : Mode × Mode ≃ Mode × Mode where
  toFun p := (p.2 - p.1, p.2)
  invFun p := (p.2 - p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma tri_exch {f : Field} (hd : DivFree f) (hr : IsRealField f) (p : Mode × Mode) :
    tri f (exch p) = - tri f p := by
  obtain ⟨k, j⟩ := p
  have e1 : ∀ a, star (f (j - k) a) = f (k - j) a := fun a => by
    rw [← hr (j - k) a]; congr 1; abel
  have e2 : ∀ a, f (j - k - j) a = star (f k a) := fun a => by
    rw [← hr k a]; congr 1; abel
  have e3 : (∑ i, f j i * (((j - k - j) i : ℤ) : ℂ)) = - ∑ i, f j i * (((k - j) i : ℤ) : ℂ) := by
    have h := hd j
    have : (∑ i, f j i * (((j - k - j) i : ℤ) : ℂ)) + (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) = - ∑ i, (j i : ℂ) * f j i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]; push_cast; ring
    rw [h] at this
    linear_combination this
  show (∑ a, star (f (j - k) a) * ((∑ i, f j i * (((j - k - j) i : ℤ) : ℂ)) * f (j - k - j) a)) =
    - ∑ a, star (f k a) * ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a)
  rw [e3, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [e1, e2]; ring

lemma shift_summable {g : Mode → ℝ} (h : Summable g) (j : Mode) : Summable fun m => g (m + j) :=
  (Equiv.summable_iff (Equiv.addRight j) (f := g)).2 h

lemma shift_tsum (g : Mode → ℝ) (j : Mode) : ∑' m, g (m + j) = ∑' m, g m := (Equiv.addRight j).tsum_eq g

def toPair : Mode × Mode ≃ Mode × Mode where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.2 + p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma toPair_summable {G : Mode × Mode → ℝ} (h : Summable G) : Summable fun p : Mode × Mode => G (p.2, p.1 - p.2) :=
  (Equiv.summable_iff toPair (f := G)).2 h

lemma pair_summable {A P Q : Mode → ℝ} (hA0 : ∀ j, 0 ≤ A j) (hP0 : ∀ j, 0 ≤ P j) (hQ0 : ∀ j, 0 ≤ Q j)
    (hA : Summable A) (hP : Summable P) (hQ : Summable Q) :
    Summable fun p : Mode × Mode => A p.1 * (P p.2 + Q (p.2 + p.1)) := by
  have hnn : 0 ≤ fun p : Mode × Mode => A p.1 * (P p.2 + Q (p.2 + p.1)) :=
    fun p => mul_nonneg (hA0 _) (add_nonneg (hP0 _) (hQ0 _))
  rw [summable_prod_of_nonneg hnn]
  refine ⟨fun j => (hP.add (shift_summable hQ j)).mul_left (A j), ?_⟩
  have e : ∀ j, ∑' m, A j * (P m + Q (m + j)) = A j * ((∑' m, P m) + ∑' m, Q m) := fun j => by
    rw [tsum_mul_left, hP.tsum_add (shift_summable hQ j), shift_tsum]
  exact (hA.mul_right ((∑' m, P m) + ∑' m, Q m)).congr fun j => (e j).symm

lemma tri_summable {f : Field} (hf : InHs 2 f) : Summable (tri f) := by
  have hA := (P_bound 2 (by norm_num) f hf).1
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf
  have hf0 : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf

  have h0 := fun a => (hf0 a : Summable fun k => weight 0 k ^ 2 * ‖f k a‖ ^ 2)
  have h1 := fun a => (hf1 a : Summable fun k => weight 1 k ^ 2 * ‖f k a‖ ^ 2)
  have key : ∀ a, Summable fun p : Mode × Mode =>
      Acomp f p.1 * (weight 1 p.2 ^ 2 * ‖f p.2 a‖ ^ 2 + weight 0 (p.2 + p.1) ^ 2 * ‖f (p.2 + p.1) a‖ ^ 2) := fun a =>
    pair_summable (A := Acomp f) (P := fun k => weight 1 k ^ 2 * ‖f k a‖ ^ 2) (Q := fun k => weight 0 k ^ 2 * ‖f k a‖ ^ 2)
      (Acomp_nn f) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hA (h1 a) (h0 a)
  have key2 : Summable fun p : Mode × Mode => ∑ a,
      Acomp f p.2 * (weight 1 (p.1 - p.2) ^ 2 * ‖f (p.1 - p.2) a‖ ^ 2 + weight 0 p.1 ^ 2 * ‖f p.1 a‖ ^ 2) := by
    refine summable_sum fun a _ => ?_
    refine (toPair_summable (key a)).congr fun p => ?_
    simp only [sub_add_cancel]
  refine Summable.of_norm_bounded key2 fun p => ?_
  unfold tri
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_mul, norm_star, w0]
  have hn := norm_dot_le f p.2 (p.1 - p.2)
  have hw := weight_nn 1 (p.1 - p.2)
  have hA0 := Acomp_nn f p.2
  calc ‖f p.1 a‖ * (‖∑ i, f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)‖ * ‖f (p.1 - p.2) a‖)
      ≤ ‖f p.1 a‖ * ((Acomp f p.2 * weight 1 (p.1 - p.2)) * ‖f (p.1 - p.2) a‖) := by gcongr
    _ = Acomp f p.2 * ((weight 1 (p.1 - p.2) * ‖f (p.1 - p.2) a‖) * ‖f p.1 a‖) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [sq_nonneg (weight 1 (p.1 - p.2) * ‖f (p.1 - p.2) a‖ - ‖f p.1 a‖),
        sq_nonneg (weight 1 (p.1 - p.2) * ‖f (p.1 - p.2) a‖), sq_nonneg (‖f p.1 a‖)]

theorem transfer_cancels {f : Field} (hf : InHs 2 f) (hd : DivFree f) (hr : IsRealField f) :
    HasSum (transfer f) 0 := by
  have hs := tri_summable hf
  have hz : ∑' p, tri f p = 0 := by
    have h := exch.tsum_eq (tri f)
    simp only [tri_exch hd hr, tsum_neg] at h
    exact self_eq_neg.1 h.symm
  have h1 : HasSum (fun k => ∑' j, tri f (k, j)) 0 := by
    have := hs.hasSum.prod_fiberwise fun k => (hs.prod_factor k).hasSum
    rwa [hz] at this
  have e : ∀ k, ∑ a, star (f k a) * nonlin f k a = (2 * π * Complex.I) * ∑' j, tri f (k, j) := by
    intro k
    have hN := fun a => (Nform_bound 2 (by norm_num) k a f f hf hf).1
    have ht : ∀ j, tri f (k, j) = ∑ a, star (f k a) * ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a) := fun _ => rfl
    simp only [ht]
    rw [Summable.tsum_finsetSum fun a _ => (hN a).mul_left _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_left]; unfold nonlin; ring
  have h2 := Complex.hasSum_re (h1.mul_left (2 * π * Complex.I))
  have e' : transfer f = fun k => ((2 * π * Complex.I) * ∑' j, tri f (k, j)).re := funext fun k => congrArg Complex.re (e k)
  rw [mul_zero, Complex.zero_re] at h2
  rw [e']; exact h2

lemma transfer_leray {f : Field} (hd : DivFree f) (k : Mode) :
    (∑ a, star (f k a) * lerayField (nonlin f) k a) = ∑ a, star (f k a) * nonlin f k a := by
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ a, nonlin f 0 a = 0 := fun a => by
      have : ∀ j : Mode, (∑ i, f j i * (((0 : Mode) - j) i : ℂ)) * f (0 - j) a = 0 := fun j => by
        have h := hd j
        have e : (∑ i, f j i * (((0 : Mode) - j) i : ℂ)) = - ∑ i, (j i : ℂ) * f j i := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          simp [Pi.sub_apply]; ring
        rw [e, h]; simp
      show (2 * π * Complex.I) * ∑' j : Mode, (∑ i, f j i * (((0 : Mode) - j) i : ℂ)) * f (0 - j) a = 0
      rw [tsum_congr this, tsum_zero, mul_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [lerayField, leray, h0]
  · have hc : ∑ a, star (f k a) * (k a : ℂ) = 0 := by
      have h := congrArg star (hd k)
      simp only [star_sum, star_mul', star_zero] at h
      rw [← h]; refine Finset.sum_congr rfl fun a _ => ?_
      have : star ((k a : ℤ) : ℂ) = ((k a : ℤ) : ℂ) := by simp
      rw [this]; ring
    simp only [lerayField, leray, hk, ite_false, mul_sub, Finset.sum_sub_distrib]
    have : ∀ c : ℂ, ∑ a, star (f k a) * (c * (k a : ℂ)) = 0 := fun c => by
      rw [← mul_zero c, ← hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, sub_zero]

lemma leray_cont {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun τ => lerayField (nonlin (u τ)) k a) (Icc 0 T) := by
  have h := duhamel_integrand_continuousOn 2 0 (by norm_num) T u hu.inHs hu.continuous 0 k
  have h2 := (continuousOn_pi.1 h) a
  simpa [heatMult] using h2

lemma mode_formula {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t k a = (heatMult ν t k : ℂ) * (u₀ k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) := by
  have h := congrFun (hu.duhamel t ht k) a
  have hi := mild_duhamel_integrable 2 ν T (by norm_num) u₀ u hu t ht k
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) a).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.proj_apply] at hp
  rw [h, Pi.sub_apply, ← hp, mul_sub, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have : heatMult ν (t - τ) k = heatMult ν t k * heatMult ν (-τ) k := by
    unfold heatMult; rw [← Real.exp_add]; congr 1; ring
  simp only [this]; push_cast; ring

lemma hm_cont (ν : ℝ) (k : Mode) : Continuous fun t : ℝ => (heatMult ν t k : ℂ) := by
  unfold heatMult; exact Complex.continuous_ofReal.comp (by fun_prop)

lemma integrand_cont {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun τ : ℝ => (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) (Icc 0 T) :=
  ((hm_cont ν k).comp continuous_neg).continuousOn.mul (leray_cont hu k a)

lemma mode_cont {T : ℝ} (hT : 0 ≤ T) {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun t => u t k a) (Icc 0 T) := by
  have hI : ContinuousOn (fun t => ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun τ => (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a)
      (by rw [uIcc_of_le hT]; exact (integrand_cont hu k a).integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  exact ((hm_cont ν k).continuousOn.mul (continuousOn_const.sub hI)).congr fun t ht => mode_formula hu k a ht

lemma mode_deriv {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => u t k a) (-((ν * waveSq k : ℝ) : ℂ) * u t k a - lerayField (nonlin (u t)) k a) t := by
  have hc := integrand_cont hu k a
  have hco : ContinuousOn (fun τ : ℝ => (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) (Ioo 0 T) := hc.mono Ioo_subset_Icc_self
  have hi : IntervalIntegrable (fun τ : ℝ => (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht.1.le]; exact hc.mono (Icc_subset_Icc_right ht.2.le)
  have hI := intervalIntegral.integral_hasDerivAt_right hi
    (hco.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hco.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hH : HasDerivAt (fun t : ℝ => (heatMult ν t k : ℂ)) ((heatMult ν t k * (-(ν * waveSq k)) : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(ν * waveSq k * t)) (-(ν * waveSq k)) t := by
      simpa only [neg_mul, mul_one] using (hasDerivAt_id' t).const_mul (-(ν * waveSq k))
    exact h1.exp.ofReal_comp
  have h := hH.mul ((hasDerivAt_const t (u₀ k a)).sub hI)
  have hev : (fun t => u t k a) =ᶠ[nhds t] fun t => (heatMult ν t k : ℂ) * (u₀ k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (u τ)) k a) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact mode_formula hu k a (Ioo_subset_Icc_self hs)
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [mode_formula hu k a (Ioo_subset_Icc_self ht)]
  have hone : (heatMult ν t k : ℂ) * (heatMult ν (-t) k : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; unfold heatMult; rw [← Real.exp_add]; simp
  simp only [Pi.sub_apply]
  push_cast
  linear_combination (- lerayField (nonlin (u t)) k a) * hone

theorem modeE_deriv {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (hd : DivFree u₀) (k : Mode)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => modeE (u t) k) (-(2 * ν) * (waveSq k * modeE (u t) k) - 2 * transfer (u t) k) t := by
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hd t (Ioo_subset_Icc_self ht)
  have h : HasDerivAt (fun t => ∑ a, ‖u t k a‖ ^ 2) _ t :=
    HasDerivAt.fun_sum fun a _ => (mode_deriv hu k a ht).norm_sq
  refine h.congr_deriv ?_
  unfold transfer modeE
  rw [← transfer_leray hdt, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.star_def]
  ring

lemma transfer_abs_le (f : Field) (k : Mode) : |transfer f k| ≤ modeE f k + modeE (nonlin f) k := by
  unfold transfer modeE
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f k a‖ - ‖nonlin f k a‖), sq_nonneg ‖f k a‖, sq_nonneg ‖nonlin f k a‖]

lemma transfer_cont {T : ℝ} (hT : 0 ≤ T) {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) :
    ContinuousOn (fun t => transfer (u t) k) (Icc 0 T) := by
  unfold transfer
  refine Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun a _ => ?_)
  exact (continuous_star.comp_continuousOn (mode_cont hT hu k a)).mul
    (nonlin_continuousOn 2 (by norm_num) T u hu.inHs hu.continuous k a)

lemma modeE_cont {T : ℝ} (hT : 0 ≤ T) {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) :
    ContinuousOn (fun t => modeE (u t) k) (Icc 0 T) := by
  unfold modeE
  exact continuousOn_finsetSum _ fun a _ => (mode_cont hT hu k a).norm.pow 2

lemma partial_le (s : ℝ) (hs : 0 ≤ s) {f : Field} (hf : InHs s f) (S : Finset Mode) : ∑ k ∈ S, modeE f k ≤ hsNormSq s f := by
  have h := hasSum_hs s hf
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h.summable.sum_le_tsum S fun k _ => mul_nonneg (sq_nonneg _) (modeE_nn f k)) |>.trans h.tsum_eq.le
  have := one_le_weight hs k
  nlinarith [modeE_nn f k, mul_nonneg (sub_nonneg.2 (one_le_pow₀ (n := 2) this)) (modeE_nn f k)]

lemma hs_cont {s : ℝ} (hs2 : s ≤ 2) {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) :
    ContinuousOn (fun t => hsNormSq s (u t)) (Icc 0 T) := by
  have hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t) := fun t ht => OpenObligations.Torus.Smooth.inHs_mono hs2 (hu.inHs t ht)
  have hle : ∀ {f : Field}, InHs 2 f → hsNorm s f ≤ hsNorm 2 f := fun {f} hf => by
    apply Real.sqrt_le_sqrt
    have a := hasSum_hs s (OpenObligations.Torus.Smooth.inHs_mono hs2 hf)
    refine hasSum_le (fun k => ?_) a (hasSum_hs 2 hf)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nn s k) (weight_mono hs2 k) 2) (modeE_nn f k)
  have hn : ContinuousOn (fun t => hsNorm s (u t)) (Icc 0 T) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hu.continuous t ht (ε ^ 2) (by positivity)
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have h1 := h t' ht' (by simpa [Real.dist_eq] using hd)
    have hdif : InHs 2 (u t' - u t) := inHs_sub (hu.inHs t' ht') (hu.inHs t ht)
    have h2 : hsNorm s (u t' - u t) < ε := (hle hdif).trans_lt ((Real.sqrt_lt' hε).2 h1)
    have hds : InHs s (u t' - u t) := OpenObligations.Torus.Smooth.inHs_mono hs2 hdif
    have hneg : hsNorm s (u t - u t') = hsNorm s (u t' - u t) := by
      unfold hsNorm; rw [← neg_sub, OpenObligations.Torus.Uniq.hsNormSq_neg]
    have a : hsNorm s (u t') ≤ hsNorm s (u t) + hsNorm s (u t' - u t) := by
      have h := OpenObligations.Torus.Picard.hsNorm_add_le s (hin t ht) hds
      rwa [show u t + (u t' - u t) = u t' from add_sub_cancel _ _] at h
    have b : hsNorm s (u t) ≤ hsNorm s (u t') + hsNorm s (u t - u t') := by
      have h := OpenObligations.Torus.Picard.hsNorm_add_le s (hin t' ht') (inHs_sub (hin t ht) (hin t' ht'))
      rwa [show u t' + (u t - u t') = u t from add_sub_cancel _ _] at h
    rw [hneg] at b
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine (hn.pow 2).congr fun t _ => ?_
  exact (Real.sq_sqrt (hsNormSq_nn s (u t))).symm

theorem gradSq_cont {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) :
    ContinuousOn (fun t => gradSq (u t)) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => 4 * π ^ 2 * (hsNormSq 1 (u t) - hsNormSq 0 (u t))) (Icc 0 T) :=
    continuousOn_const.mul ((hs_cont (by norm_num) hu).sub (hs_cont (by norm_num) hu))
  refine hc.congr fun t ht => ?_
  have h := (h1_split (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs t ht))
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs t ht))).2
  show gradSq (u t) = 4 * π ^ 2 * (hsNormSq 1 (u t) - hsNormSq 0 (u t))
  rw [h]; field_simp; ring

theorem energy_identity {T : ℝ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν) {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 ν T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) :
    IntervalIntegrable (fun t => gradSq (u t)) volume 0 T ∧
    hsNormSq 0 (u T) + 2 * ν * ∫ t in (0 : ℝ)..T, gradSq (u t) = hsNormSq 0 u₀ := by
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hd
  have hrt := Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu hr
  have hin1 : ∀ t ∈ Icc (0 : ℝ) T, InHs 1 (u t) := fun t ht => OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs t ht)
  have hin0 : ∀ t ∈ Icc (0 : ℝ) T, InHs 0 (u t) := fun t ht => OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs t ht)
  obtain ⟨M, hM0, hM⟩ := OpenObligations.Torus.Uniq.bounded_on_Icc 2 T u hu.inHs hu.continuous
  obtain ⟨B, hB0, hB⟩ := OpenObligations.Torus.K5c.Gf_bound 2 (by norm_num) T u hu.inHs hu.continuous
  let D : Mode → ℝ → ℝ := fun k t => -(2 * ν) * (waveSq k * modeE (u t) k) - 2 * transfer (u t) k
  have hDc : ∀ k, ContinuousOn (D k) (Icc 0 T) := fun k =>
    (continuousOn_const.mul (continuousOn_const.mul (modeE_cont hT hu k))).sub (continuousOn_const.mul (transfer_cont hT hu k))
  have hDi : ∀ k, IntervalIntegrable (D k) volume 0 T := fun k => by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact hDc k
  have hF : ∀ k, ∫ t in (0 : ℝ)..T, D k t = modeE (u T) k - modeE u₀ k := fun k => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (modeE_cont hT hu k) (fun t ht => modeE_deriv hu hd k ht) (hDi k), hu.initial]

  set C : ℝ := 2 * ν * (4 * π ^ 2 * M ^ 2) + 2 * (M ^ 2 + B ^ 2) with hC
  have hpart : ∀ t ∈ Icc (0 : ℝ) T, ∀ S : Finset Mode, ∑ k ∈ S, ‖D k t‖ ≤ C := by
    intro t ht S
    have h1 : ∑ k ∈ S, waveSq k * modeE (u t) k ≤ 4 * π ^ 2 * M ^ 2 := by
      have hh := hasSum_hs 2 (hu.inHs t ht)
      have h2 : ∑ k ∈ S, weight 2 k ^ 2 * modeE (u t) k ≤ M ^ 2 :=
        (hh.summable.sum_le_tsum S fun k _ => mul_nonneg (sq_nonneg _) (modeE_nn _ k)).trans (hh.tsum_eq.le.trans (hM t ht))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hw : modeSq k ≤ weight 2 k ^ 2 := by
        have a1 := w1 k
        have a2 := pow_le_pow_left₀ (weight_nn 1 k) (weight_mono (a := 1) (s := 2) (by norm_num) k) 2
        linarith
      unfold waveSq
      have := mul_le_mul_of_nonneg_right hw (modeE_nn (u t) k)
      have hp : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hp]
    have h3 : ∑ k ∈ S, |transfer (u t) k| ≤ M ^ 2 + B ^ 2 := by
      refine (Finset.sum_le_sum fun k _ => transfer_abs_le (u t) k).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add ((partial_le 2 (by norm_num) (hu.inHs t ht) S).trans (hM t ht))
        ((partial_le (2 - 1) (by norm_num) (hB t ht).1 S).trans (hB t ht).2)
    calc ∑ k ∈ S, ‖D k t‖ ≤ ∑ k ∈ S, (2 * ν * (waveSq k * modeE (u t) k) + 2 * |transfer (u t) k|) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
          · rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg (waveSq_nn k) (modeE_nn _ k))]
          · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      _ = 2 * ν * ∑ k ∈ S, waveSq k * modeE (u t) k + 2 * ∑ k ∈ S, |transfer (u t) k| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ C := by rw [hC]; gcongr
  have hInt : ∀ k, Integrable (D k) (volume.restrict (Ioc 0 T)) := fun k => by
    have := hDi k; rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at this
  have hsum : Summable fun k => ∫ t in Ioc 0 T, ‖D k t‖ := by
    refine summable_of_sum_le (c := ∫ _ in Ioc (0 : ℝ) T, C) (fun k => integral_nonneg fun t => norm_nonneg _) fun S => ?_
    rw [← integral_finsetSum S fun k _ => (hInt k).norm]
    refine setIntegral_mono_on (integrable_finsetSum S fun k _ => (hInt k).norm) (by simp) measurableSet_Ioc fun t ht => ?_
    exact hpart t (Ioc_subset_Icc_self ht) S
  have hmain := hasSum_integral_of_summable_integral_norm hInt hsum
  have htsum : ∀ t ∈ Icc (0 : ℝ) T, ∑' k, D k t = -(2 * ν) * gradSq (u t) := fun t ht => by
    have a := (h1_split (hin1 t ht) (hin0 t ht)).1.hasSum.mul_left (-(2 * ν))
    have b := (transfer_cancels (hu.inHs t ht) (hdt t ht) (hrt t ht)).mul_left 2
    have := (a.sub b).tsum_eq
    simpa [D, gradSq] using this
  have hTm : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hu0 : InHs 0 u₀ := by have := hin0 0 h0m; rwa [hu.initial] at this
  have hleft : HasSum (fun k => ∫ t in Ioc 0 T, D k t) (hsNormSq 0 (u T) - hsNormSq 0 u₀) := by
    have h := (hasSum_l2 (hin0 T hTm)).sub (hasSum_l2 hu0)
    have e : (fun k => ∫ t in Ioc 0 T, D k t) = fun k => modeE (u T) k - modeE u₀ k := by
      funext k; rw [← intervalIntegral.integral_of_le hT, hF]
    rw [e]; exact h
  have hval := hmain.unique hleft
  have hcongr : ∫ t in Ioc 0 T, ∑' k, D k t = -(2 * ν) * ∫ t in (0 : ℝ)..T, gradSq (u t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => htsum t (Ioc_subset_Icc_self ht), MeasureTheory.integral_const_mul,
      intervalIntegral.integral_of_le hT]
  rw [hcongr] at hval
  refine ⟨?_, by linarith⟩
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
  exact gradSq_cont hu

lemma gradSq_nn (f : Field) : 0 ≤ gradSq f := tsum_nonneg fun k => mul_nonneg (waveSq_nn k) (modeE_nn f k)

theorem core_global_of_unit
    (hQ : ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → u₀ 0 = 0 → IsRealField u₀ →
      ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u) : GlobalRegularityTorus := by
  intro ν hν u₀ hs hd hz hr
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have ss : ∀ r, InHs r (Scaling.fscale ν⁻¹ u₀) := fun r => Scaling.inHs_fscale r _ _ (hs r)
  have sd : DivFree (Scaling.fscale ν⁻¹ u₀) := fun k => by
    have : (∑ i, (k i : ℂ) * (Scaling.fscale ν⁻¹ u₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u₀ k i := by
      unfold Scaling.fscale; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hd k, mul_zero]
  have sz : Scaling.fscale ν⁻¹ u₀ 0 = 0 := by
    funext i; simp [Scaling.fscale, hz]
  have sr : IsRealField (Scaling.fscale ν⁻¹ u₀) := fun k i => by
    show (ν⁻¹ : ℝ) * u₀ (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u₀ k i)
    rw [hr k i]; simp [star_mul']
  obtain ⟨w, hw⟩ := hQ _ ss sd sz sr
  refine ⟨fun t => Scaling.fscale ν (w (ν * t)), fun T hT => ?_⟩
  have := Scaling.mild_scale_up 2 ν T hν hT (Scaling.fscale ν⁻¹ u₀) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : Scaling.fscale ν (Scaling.fscale ν⁻¹ u₀) = u₀ := by
    funext k a
    simp only [Scaling.fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  rwa [e] at this

end
end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.h1_split
#print axioms OpenObligations.Torus.Energy.transfer_cancels
#print axioms OpenObligations.Torus.Energy.energy_identity
