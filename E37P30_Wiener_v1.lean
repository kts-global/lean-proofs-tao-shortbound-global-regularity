import E37P22_Tower_v3

set_option autoImplicit false

open MeasureTheory Set Filter
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open OpenObligations.Torus.Scaling
open scoped BigOperators Real Topology

namespace E37P22

lemma nrm_has {f : Field} (hf : E35P4D.RDF f) (m : ℕ) : HasSum (fun k => kap k ^ m * Af f k) (nrm m f) :=
  (summable_kA hf m).hasSum

lemma nrm_interp {f : Field} (hf : E35P4D.RDF f) (m : ℕ) : nrm m f * nrm 1 f ≤ nrm 0 f * nrm (m + 1) f := by
  have h1 := (nrm_has hf m).mul_const (nrm 1 f)
  have key : ∀ s : Finset Mode, (∑ k ∈ s, kap k ^ m * Af f k) * (∑ k ∈ s, kap k ^ 1 * Af f k)
      ≤ (∑ k ∈ s, kap k ^ 0 * Af f k) * (∑ k ∈ s, kap k ^ (m + 1) * Af f k) := by
    intro s
    have h : ∀ p q : Mode, 0 ≤ Af f p * Af f q * ((kap p ^ m - kap q ^ m) * (kap p - kap q)) := by
      intro p q
      refine mul_nonneg (mul_nonneg (Af_nn _ _) (Af_nn _ _)) ?_
      rcases le_total (kap p) (kap q) with hc | hc
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (kap_nn _) hc m)) (sub_nonpos.2 hc)
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (kap_nn _) hc m)) (sub_nonneg.2 hc)
    have hsum : 0 ≤ ∑ p ∈ s, ∑ q ∈ s, Af f p * Af f q * ((kap p ^ m - kap q ^ m) * (kap p - kap q)) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => h p q
    set P := ∑ k ∈ s, kap k ^ m * Af f k with hP
    set Q := ∑ k ∈ s, kap k ^ 1 * Af f k with hQ
    set R := ∑ k ∈ s, kap k ^ 0 * Af f k with hR
    set W := ∑ k ∈ s, kap k ^ (m + 1) * Af f k with hW
    have e : ∑ p ∈ s, ∑ q ∈ s, Af f p * Af f q * ((kap p ^ m - kap q ^ m) * (kap p - kap q))
        = W * R + R * W - P * Q - Q * P := by
      have a1 : W * R = ∑ p ∈ s, ∑ q ∈ s, (kap p ^ (m + 1) * Af f p) * (kap q ^ 0 * Af f q) :=
        Finset.sum_mul_sum _ _ _ _
      have a2 : R * W = ∑ p ∈ s, ∑ q ∈ s, (kap p ^ 0 * Af f p) * (kap q ^ (m + 1) * Af f q) :=
        Finset.sum_mul_sum _ _ _ _
      have a3 : P * Q = ∑ p ∈ s, ∑ q ∈ s, (kap p ^ m * Af f p) * (kap q ^ 1 * Af f q) :=
        Finset.sum_mul_sum _ _ _ _
      have a4 : Q * P = ∑ p ∈ s, ∑ q ∈ s, (kap p ^ 1 * Af f p) * (kap q ^ m * Af f q) :=
        Finset.sum_mul_sum _ _ _ _
      rw [a1, a2, a3, a4, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e] at hsum
    nlinarith
  have tn : ∀ j : ℕ, Filter.Tendsto (fun s : Finset Mode => ∑ k ∈ s, kap k ^ j * Af f k) Filter.atTop (nhds (nrm j f)) :=
    fun j => nrm_has hf j
  have h2 := (tn m).mul (tn 1)
  have h3 := (tn 0).mul (tn (m + 1))
  exact le_of_tendsto_of_tendsto' h2 h3 key

lemma young_nrm {f : Field} (hf : E35P4D.RDF f) (m : ℕ) {A ν : ℝ} (hν : 0 < ν) :
    A * nrm (m + 1) f ≤ ν * nrm (m + 2) f + A ^ 2 / (4 * ν) * nrm m f := by
  unfold nrm
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_kA hf (m + 2)).mul_left ν).tsum_add ((summable_kA hf m).mul_left (A ^ 2 / (4 * ν)))]
  refine ((summable_kA hf (m + 1)).mul_left A).tsum_le_tsum (fun k => ?_)
    (((summable_kA hf (m + 2)).mul_left ν).add ((summable_kA hf m).mul_left (A ^ 2 / (4 * ν))))
  have h : A * kap k ^ (m + 1) ≤ ν * kap k ^ (m + 2) + A ^ 2 / (4 * ν) * kap k ^ m := by
    have e : ν * kap k ^ (m + 2) + A ^ 2 / (4 * ν) * kap k ^ m - A * kap k ^ (m + 1)
        = kap k ^ m * (ν * (kap k - A / (2 * ν)) ^ 2) := by
      have hne := hν.ne'
      field_simp
      ring
    have h0 : 0 ≤ kap k ^ m * (ν * (kap k - A / (2 * ν)) ^ 2) :=
      mul_nonneg (pow_nonneg (kap_nn k) m) (mul_nonneg hν.le (sq_nonneg _))
    linarith
  have := mul_le_mul_of_nonneg_right h (Af_nn f k)
  linarith

lemma nonlin_nrm {f : Field} (hf : E35P4D.RDF f) (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    nrm m (lerayField (nonlin f)) ≤ ν * nrm (m + 2) f + (4 ^ (m + 2) / ν * nrm 0 f ^ 2) * nrm m f := by
  have e : nonlin f = nonlin2 f f := (nonlin2_self f).symm
  have hN := nrm_nl2 hf hf m
  have hS : Summable (fun k => kap k ^ m * Af (lerayField (nonlin f)) k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (kap_nn k) m) (Af_nn _ _)) (fun k => ?_)
      (hN.1.mul_left 4)
    rw [e]
    have := mul_le_mul_of_nonneg_left (Af_leray_le (nonlin2 f f) k) (pow_nonneg (kap_nn k) m)
    linarith
  have h1 : nrm m (lerayField (nonlin f)) ≤ 4 * nrm m (nonlin2 f f) := by
    unfold nrm
    rw [← tsum_mul_left]
    refine hS.tsum_le_tsum (fun k => ?_) (hN.1.mul_left 4)
    rw [e]
    have := mul_le_mul_of_nonneg_left (Af_leray_le (nonlin2 f f) k) (pow_nonneg (kap_nn k) m)
    linarith
  have h2 : nrm m (nonlin2 f f) ≤ 2 ^ (m + 1) * (nrm 0 f * nrm (m + 1) f) := by
    refine hN.2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (nrm_interp hf m) (show (0:ℝ) ≤ 2 ^ m by positivity)
    rw [pow_succ]
    nlinarith [h3]
  have h4 := young_nrm hf m (A := 2 ^ (m + 3) * nrm 0 f) hν
  have e5 : (2 ^ (m + 3) * nrm 0 f) ^ 2 / (4 * ν) = 4 ^ (m + 2) / ν * nrm 0 f ^ 2 := by
    have e6 : ((2:ℝ) ^ (m + 3)) ^ 2 = 4 ^ (m + 2) * 4 := by
      rw [← pow_succ, ← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring
    rw [mul_pow, e6]
    have hne := hν.ne'
    field_simp
  rw [e5] at h4
  have h7 : 4 * (2 ^ (m + 1) * (nrm 0 f * nrm (m + 1) f)) = (2 ^ (m + 3) * nrm 0 f) * nrm (m + 1) f := by
    rw [show m + 3 = (m + 1) + 2 by ring, pow_add]
    ring
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (h7 ▸ h4))

lemma cont_nrm {T : ℝ} {ψ : ℝ → Field} (h : E35P3R.Reg T ψ) (m : ℕ) :
    ContinuousOn (fun t => nrm m (ψ t)) (Icc 0 T) := by
  obtain ⟨C, _, hb⟩ := reg_bnd h m
  refine continuousOn_tsum (fun k => ?_) (summable_w4.mul_left C) (fun k t ht => ?_)
  · refine continuousOn_const.mul ?_
    exact continuousOn_finsetSum _ fun a _ => (h.2 k a).norm
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (kap_nn k) m) (Af_nn _ _))]
    exact hb t ht k

lemma int_tsum {F : Mode → ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (hc : ∀ k, ContinuousOn (F k) (Icc 0 t))
    (h0 : ∀ k, ∀ s ∈ Icc 0 t, 0 ≤ F k s) (hb : ∀ k, ∀ s ∈ Icc 0 t, F k s ≤ C * w4 k) :
    HasSum (fun k => ∫ s in (0:ℝ)..t, F k s) (∫ s in (0:ℝ)..t, ∑' k, F k s) := by
  set p : ℝ → ℝ := fun r => (projIcc 0 t ht r : ℝ) with hp
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : ∀ r, p r ∈ Icc 0 t := fun r => (projIcc 0 t ht r).2
  have hpid : ∀ r ∈ Icc 0 t, p r = r := fun r hr => by rw [hp]; simp [projIcc_of_mem ht hr]
  have hGc : ∀ k, Continuous (fun r => F k (p r)) := fun k => (hc k).comp_continuous hpc hpm
  have hn : ∀ k r, ‖F k (p r)‖ ≤ C * w4 k := fun k r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 k _ (hpm r))]
    exact hb k _ (hpm r)
  have huIcc : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have e1 : ∀ k, ∫ s in (0:ℝ)..t, F k s = ∫ s in (0:ℝ)..t, F k (p s) := fun k =>
    intervalIntegral.integral_congr fun s hs => by rw [hpid s (huIcc ▸ hs)]
  have e2 : ∫ s in (0:ℝ)..t, ∑' k, F k s = ∫ s in (0:ℝ)..t, ∑' k, F k (p s) :=
    intervalIntegral.integral_congr fun s hs => by simp only [hpid s (huIcc ▸ hs)]
  simp_rw [e1]
  rw [e2]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => C * w4 k)
    (fun k => (hGc k).aestronglyMeasurable) (fun k => ?_) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun r _ => hn k r
  · exact Filter.Eventually.of_forall fun _ _ => summable_w4.mul_left C
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun r _ => ?_
    exact (Summable.of_norm_bounded (summable_w4.mul_left C) (fun k => hn k r)).hasSum

lemma scalar_duhamel {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (y g : ℝ → ℂ)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-(a:ℂ) * y t + g t) (Icc 0 T) t) (hg : ContinuousOn g (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖y t‖ + a * ∫ s in (0:ℝ)..t, ‖y s‖ ≤ ‖y 0‖ + ∫ s in (0:ℝ)..t, ‖g s‖ := by
  intro t ht
  set p : ℝ → ℝ := fun r => (projIcc 0 T hT r : ℝ) with hp
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : ∀ r, p r ∈ Icc 0 T := fun r => (projIcc 0 T hT r).2
  have hpid : ∀ r ∈ Icc 0 T, p r = r := fun r hr => by rw [hp]; simp [projIcc_of_mem hT hr]
  set G : ℝ → ℂ := fun r => g (p r) with hG
  have hGc : Continuous G := hg.comp_continuous hpc hpm
  have hyc : ContinuousOn y (Icc 0 T) := fun s hs => (hy s hs).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2

  set z : ℝ → ℝ := fun s => Real.exp (-a * s) * (‖y 0‖ + ∫ r in (0:ℝ)..s, Real.exp (a * r) * ‖G r‖) with hz
  have hIc : Continuous (fun r => Real.exp (a * r) * ‖G r‖) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hGc.norm
  have hzd : ∀ s, HasDerivAt z (-a * z s + ‖G s‖) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * -a) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    have h2 : HasDerivAt (fun s => ‖y 0‖ + ∫ r in (0:ℝ)..s, Real.exp (a * r) * ‖G r‖)
        (Real.exp (a * s) * ‖G s‖) s := ((hIc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
    refine (h1.mul h2).congr_deriv ?_
    have e : Real.exp (-a * s) * Real.exp (a * s) = 1 := by
      rw [← Real.exp_add]
      simp
    simp only [hz]
    linear_combination ‖G s‖ * e
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hzd s).continuousAt
  have hyz : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ z s := by
    intro s hs
    have hsubs : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
    have hEc : Continuous (fun r : ℝ => Complex.exp ((a:ℂ) * (r:ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hed : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Complex.exp ((a:ℂ) * (r:ℂ))) (Complex.exp ((a:ℂ) * (r:ℂ)) * (a:ℂ)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => (a:ℂ) * (r:ℂ)) (a:ℂ) r := by
        simpa using (hasDerivAt_id r).ofReal_comp.const_mul (a:ℂ)
      exact h1.cexp
    have hFTC : ∫ r in (0:ℝ)..s, Complex.exp ((a:ℂ) * (r:ℂ)) * G r
        = Complex.exp ((a:ℂ) * (s:ℂ)) * y s - Complex.exp ((a:ℂ) * ((0:ℝ):ℂ)) * y 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (f := fun r : ℝ => Complex.exp ((a:ℂ) * (r:ℂ)) * y r)
        (hEc.continuousOn.mul (hyc.mono hsubs)) (fun r hr => ?_) ((hEc.mul hGc).intervalIntegrable _ _)
      have hr' : r ∈ Icc 0 T := hsubs ⟨hr.1.le, hr.2.le⟩
      have hrT : r < T := lt_of_lt_of_le hr.2 hs.2
      have h1 : HasDerivAt y (-(a:ℂ) * y r + g r) r := (hy r hr').hasDerivAt (Icc_mem_nhds hr.1 hrT)
      refine ((hed r).mul h1).congr_deriv ?_
      have eG : G r = g r := by simp only [hG, hpid r hr']
      rw [eG]
      ring
    have hn : ∀ r : ℝ, ‖Complex.exp ((a:ℂ) * (r:ℂ))‖ = Real.exp (a * r) := fun r => by
      rw [Complex.norm_exp]
      simp
    have h1 : ‖Complex.exp ((a:ℂ) * (s:ℂ)) * y s‖ ≤ ‖y 0‖ + ∫ r in (0:ℝ)..s, Real.exp (a * r) * ‖G r‖ := by
      have e : Complex.exp ((a:ℂ) * (s:ℂ)) * y s = y 0 + ∫ r in (0:ℝ)..s, Complex.exp ((a:ℂ) * (r:ℂ)) * G r := by
        rw [hFTC]
        simp
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans (le_of_eq ?_)
      exact intervalIntegral.integral_congr fun r _ => by rw [norm_mul, hn]
    rw [norm_mul, hn] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a * s)).le
    have e2 : Real.exp (-a * s) * (Real.exp (a * s) * ‖y s‖) = ‖y s‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [e2] at h2
    exact h2
  have hz0 : z 0 = ‖y 0‖ := by
    simp [hz]
  have hFz : ∫ s in (0:ℝ)..t, (-a * z s + ‖G s‖) = z t - z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hzd s)
      (((continuous_const.mul hzc).add hGc.norm).intervalIntegrable _ _)
  have hsplit : ∫ s in (0:ℝ)..t, (-a * z s + ‖G s‖) = -a * (∫ s in (0:ℝ)..t, z s) + ∫ s in (0:ℝ)..t, ‖G s‖ := by
    have i1 : IntervalIntegrable (fun s => -a * z s) volume 0 t := (continuous_const.mul hzc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => ‖G s‖) volume 0 t := hGc.norm.intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have hGg : ∫ s in (0:ℝ)..t, ‖G s‖ = ∫ s in (0:ℝ)..t, ‖g s‖ :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      simp only [hG, hpid s (hsub hs)]
  have hyint : ∫ s in (0:ℝ)..t, ‖y s‖ ≤ ∫ s in (0:ℝ)..t, z s := by
    refine intervalIntegral.integral_mono_on ht.1 ?_ (hzc.intervalIntegrable _ _) (fun s hs => hyz s (hsub hs))
    exact (hyc.norm.mono hsub).intervalIntegrable_of_Icc ht.1
  have h3 := mul_le_mul_of_nonneg_left hyint ha
  have h4 := hyz t ht
  rw [hGg] at hsplit
  linarith

theorem nrm_growth {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 ν T u₀ u) (m : ℕ) :
    ∀ t ∈ Icc 0 T, nrm m (u t) ≤ nrm m u₀ * Real.exp (4 ^ (m + 2) / ν * ∫ s in (0:ℝ)..t, nrm 0 (u s) ^ 2) := by
  have hD : ∀ n, E35P3R.DiffN T n u := fun n => E35P3S.diffN_u ν T hν hT u₀ hs u hu n
  have hreg : E35P3R.Reg T u := E35P3R.DiffN.reg T 0 (hD 0)
  set F : ℝ → Field := fun s => lerayField (nonlin2 (u s) (u s)) with hF
  have hFreg : E35P3R.Reg T F :=
    E35P3R.DiffN.reg T 0 (diffN_leray 0 (E35P3R.diffN_nl2 T hT 0 (hD 0) (hD 0)))
  have hFe : ∀ s, F s = lerayField (nonlin (u s)) := fun s => by simp only [hF, nonlin2_self]
  have hrdf : ∀ s ∈ Icc 0 T, E35P4D.RDF (u s) := fun s hs' => E35P4F.rdf_of_reg hreg hs'
  have hrdF : ∀ s ∈ Icc 0 T, E35P4D.RDF (F s) := fun s hs' => E35P4F.rdf_of_reg hFreg hs'
  have hmode : ∀ (k : Mode), ∀ t ∈ Icc 0 T,
      Af (u t) k + ν * waveSq k * (∫ s in (0:ℝ)..t, Af (u s) k) ≤ Af u₀ k + ∫ s in (0:ℝ)..t, Af (F s) k := by
    intro k t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have ha : ∀ a, ‖u t k a‖ + ν * waveSq k * (∫ s in (0:ℝ)..t, ‖u s k a‖)
        ≤ ‖u₀ k a‖ + ∫ s in (0:ℝ)..t, ‖F s k a‖ := by
      intro a
      have h := scalar_duhamel (a := ν * waveSq k) (T := T) (mul_nonneg hν.le (waveSq_nn k)) hT
        (fun s => u s k a) (fun s => -(F s k a)) (fun s hs' => by
          have h1 := E35P1b.fixed_mode_deriv ν T hT u₀ u hu k a s hs'
          refine h1.congr_deriv ?_
          rw [hFe]
          ring) (hFreg.2 k a).neg t ht
      simp only [norm_neg] at h
      rwa [hu.initial] at h
    have i1 : ∀ a, IntervalIntegrable (fun s => ‖u s k a‖) volume 0 t := fun a =>
      ((hreg.2 k a).norm.mono hsub).intervalIntegrable_of_Icc ht.1
    have i2 : ∀ a, IntervalIntegrable (fun s => ‖F s k a‖) volume 0 t := fun a =>
      ((hFreg.2 k a).norm.mono hsub).intervalIntegrable_of_Icc ht.1
    have := Finset.sum_le_sum (s := Finset.univ) fun a _ => ha a
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum (fun a _ => i1 a),
      ← intervalIntegral.integral_finsetSum (fun a _ => i2 a)] at this
    exact this
  intro t ht
  have hsum : ∀ t ∈ Icc 0 T, nrm m (u t) ≤ nrm m u₀
      + ∫ s in (0:ℝ)..t, (4 ^ (m + 2) / ν * nrm 0 (u s) ^ 2) * nrm m (u s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hu0 : E35P4D.RDF u₀ := by
      have := hrdf 0 ⟨le_rfl, hT⟩
      rwa [hu.initial] at this
    obtain ⟨C1, _, b1⟩ := reg_bnd hreg (m + 2)
    obtain ⟨C2, _, b2⟩ := reg_bnd hFreg m
    have c1 : ∀ k, ContinuousOn (fun s => kap k ^ (m + 2) * Af (u s) k) (Icc 0 t) := fun k =>
      continuousOn_const.mul (continuousOn_finsetSum _ fun a _ => ((hreg.2 k a).norm.mono hsub))
    have c2 : ∀ k, ContinuousOn (fun s => kap k ^ m * Af (F s) k) (Icc 0 t) := fun k =>
      continuousOn_const.mul (continuousOn_finsetSum _ fun a _ => ((hFreg.2 k a).norm.mono hsub))
    have s1 := int_tsum (F := fun k s => kap k ^ (m + 2) * Af (u s) k) ht.1 c1
      (fun k s _ => mul_nonneg (pow_nonneg (kap_nn k) _) (Af_nn _ _)) (fun k s hs' => b1 s (hsub hs') k)
    have s2 := int_tsum (F := fun k s => kap k ^ m * Af (F s) k) ht.1 c2
      (fun k s _ => mul_nonneg (pow_nonneg (kap_nn k) _) (Af_nn _ _)) (fun k s hs' => b2 s (hsub hs') k)
    have hpt : ∀ k, kap k ^ m * Af (u t) k + ν * (∫ s in (0:ℝ)..t, kap k ^ (m + 2) * Af (u s) k)
        ≤ kap k ^ m * Af u₀ k + ∫ s in (0:ℝ)..t, kap k ^ m * Af (F s) k := by
      intro k
      have h := mul_le_mul_of_nonneg_left (hmode k t ht) (pow_nonneg (kap_nn k) m)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
      rw [pow_add, kap_sq]
      ring
    have hL := (nrm_has (hrdf t ht) m).add (s1.mul_left ν)
    have hR := (nrm_has hu0 m).add s2
    have hle := hasSum_le hpt hL hR
    have hcont : ∀ j, ContinuousOn (fun s => nrm j (u s)) (Icc 0 t) := fun j => (cont_nrm hreg j).mono hsub
    have hcF : ContinuousOn (fun s => nrm m (F s)) (Icc 0 t) := (cont_nrm hFreg m).mono hsub
    have j1 : IntervalIntegrable (fun s => ν * nrm (m + 2) (u s)) volume 0 t :=
      (continuousOn_const.mul (hcont (m + 2))).intervalIntegrable_of_Icc ht.1
    have j2 : IntervalIntegrable (fun s => (4 ^ (m + 2) / ν * nrm 0 (u s) ^ 2) * nrm m (u s)) volume 0 t :=
      ((continuousOn_const.mul ((hcont 0).pow 2)).mul (hcont m)).intervalIntegrable_of_Icc ht.1
    have hmono : ∫ s in (0:ℝ)..t, nrm m (F s) ≤ ∫ s in (0:ℝ)..t,
        (ν * nrm (m + 2) (u s) + (4 ^ (m + 2) / ν * nrm 0 (u s) ^ 2) * nrm m (u s)) := by
      refine intervalIntegral.integral_mono_on ht.1 (hcF.intervalIntegrable_of_Icc ht.1) (j1.add j2)
        (fun s hs' => ?_)
      rw [hFe]
      exact nonlin_nrm (hrdf s (hsub hs')) m hν
    rw [intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul] at hmono
    have e1 : (∫ s in (0:ℝ)..t, ∑' k, kap k ^ (m + 2) * Af (u s) k) = ∫ s in (0:ℝ)..t, nrm (m + 2) (u s) := rfl
    have e2 : (∫ s in (0:ℝ)..t, ∑' k, kap k ^ m * Af (F s) k) = ∫ s in (0:ℝ)..t, nrm m (F s) := rfl
    rw [e1, e2] at hle
    linarith
  have hg : ContinuousOn (fun s => nrm m (u s)) (Icc 0 T) := cont_nrm hreg m
  have hac : ContinuousOn (fun s => 4 ^ (m + 2) / ν * nrm 0 (u s) ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((cont_nrm hreg 0).pow 2)
  have h := E37P20.gronwall_var hT hg hac (fun s _ => mul_nonneg (div_nonneg (by positivity) hν.le) (sq_nonneg _))
    hsum t ht
  rwa [intervalIntegral.integral_const_mul] at h

lemma summable_waveSq_modeE {f : Field} (h : InHs 3 f) :
    Summable (fun k => waveSq k * modeE f k) ∧ Summable (fun k => waveSq k ^ 2 * modeE f k) := by
  have h3 : ∀ i, Summable (fun k : Mode => weight 3 k ^ 2 * ‖f k i‖ ^ 2) := fun i => h i
  have hS : Summable (fun k : Mode => ∑ i : Fin 3, weight 3 k ^ 2 * ‖f k i‖ ^ 2) := summable_sum fun i _ => h3 i
  have hw : ∀ k : Mode, weight 3 k ^ 2 = (1 + modeSq k) ^ 3 := by
    intro k
    have h0 : (0:ℝ) ≤ 1 + modeSq k := by have := modeSq_nn k; linarith
    unfold weight
    rw [← Real.rpow_natCast ((1 + modeSq k) ^ ((3:ℝ) / 2)) 2, ← Real.rpow_mul h0, ← Real.rpow_natCast (1 + modeSq k) 3]
    congr 1
    norm_num
  have hb : ∀ (j : ℕ), j ≤ 3 → ∀ k, waveSq k ^ j * modeE f k
      ≤ (4 * π ^ 2) ^ j * ∑ i : Fin 3, weight 3 k ^ 2 * ‖f k i‖ ^ 2 := by
    intro j hj k
    have h0 := modeSq_nn k
    have h1 : modeSq k ^ j ≤ (1 + modeSq k) ^ 3 :=
      (pow_le_pow_left₀ h0 (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
    unfold waveSq modeE
    rw [mul_pow, mul_assoc, Finset.mul_sum (s := Finset.univ) (a := modeSq k ^ j)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [hw]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hnn : ∀ (j : ℕ) k, 0 ≤ waveSq k ^ j * modeE f k := fun j k =>
    mul_nonneg (pow_nonneg (waveSq_nn k) j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨?_, Summable.of_nonneg_of_le (hnn 2) (hb 2 (by norm_num)) (hS.mul_left _)⟩
  have := Summable.of_nonneg_of_le (hnn 1) (hb 1 (by norm_num)) (hS.mul_left _)
  simpa using this

lemma modeSq_pos {k : Mode} (hk : k ≠ 0) : 0 < modeSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : (((k i : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hi
  refine lt_of_lt_of_le (by positivity : (0:ℝ) < (((k i : ℤ) : ℝ)) ^ 2) ?_
  exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

noncomputable def flu (f : Field) (k : Mode) : ℝ := if k = 0 then 0 else Af f k

lemma flu_nn (f : Field) (k : Mode) : 0 ≤ flu f k := by
  unfold flu; split_ifs
  · exact le_rfl
  · exact Af_nn _ _

lemma l1_sq {f : Field} (h3 : InHs 3 f) {lam : ℝ} (hlam : 0 < lam) :
    (∑' k, flu f k) ^ 2 ≤ 3 * (lapSq f + lam ^ 2 * gradSq f) / (4 * π * lam) := by
  obtain ⟨sG, sH⟩ := summable_waveSq_modeE h3
  set A : ℝ := 3 * (lapSq f + lam ^ 2 * gradSq f) with hA
  set B : ℝ := 1 / (4 * π * lam) with hB
  have hE : ∀ k, 0 ≤ modeE f k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hν : 0 < lam / (2 * π) := div_pos hlam (by positivity)
  obtain ⟨sl, bl⟩ := E37P20.lattice_sum_bound hν
  have hfin : ∀ F : Finset Mode, (∀ k ∈ F, k ≠ 0) → (∑ k ∈ F, Af f k) ^ 2 ≤ A * B := by
    intro F hF
    set w : Mode → ℝ := fun k => waveSq k * (waveSq k + lam ^ 2) with hw
    have hwpos : ∀ k ∈ F, 0 < w k := by
      intro k hk
      have h1 : 0 < waveSq k := mul_pos (by positivity) (modeSq_pos (hF k hk))
      have h2 : 0 < waveSq k + lam ^ 2 := add_pos h1 (pow_pos hlam 2)
      exact mul_pos h1 h2
    have h1 : (∑ k ∈ F, Af f k) ^ 2 ≤ (∑ k ∈ F, Af f k ^ 2 * w k) * ∑ k ∈ F, (w k)⁻¹ := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul F (fun k hk => mul_nonneg (sq_nonneg _) (hwpos k hk).le)
        (fun k hk => (inv_pos.2 (hwpos k hk)).le) (fun k hk => ?_)
      rw [mul_assoc, mul_inv_cancel₀ (hwpos k hk).ne', mul_one]
    have h2 : ∑ k ∈ F, Af f k ^ 2 * w k ≤ A := by
      have h3' : ∀ k, Af f k ^ 2 ≤ 3 * modeE f k := by
        intro k
        unfold Af modeE
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖f k 0‖ - ‖f k 1‖), sq_nonneg (‖f k 1‖ - ‖f k 2‖), sq_nonneg (‖f k 0‖ - ‖f k 2‖)]
      have h4 : ∑ k ∈ F, Af f k ^ 2 * w k
          ≤ ∑ k ∈ F, 3 * (waveSq k ^ 2 * modeE f k + lam ^ 2 * (waveSq k * modeE f k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (mul_le_mul_of_nonneg_right (h3' k) (hwpos k hk).le).trans (le_of_eq ?_)
        simp only [hw]
        ring
      refine h4.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hA]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (by norm_num)
      · exact sH.sum_le_tsum F (fun k _ => mul_nonneg (pow_nonneg (waveSq_nn k) 2) (hE k))
      · exact sG.sum_le_tsum F (fun k _ => mul_nonneg (waveSq_nn k) (hE k))
    have h5 : ∑ k ∈ F, (w k)⁻¹ ≤ B := by
      have e : ∀ k ∈ F, (w k)⁻¹ = (16 * π ^ 4)⁻¹ * E37P20.lamT (lam / (2 * π)) k := by
        intro k hk
        have hm := modeSq_pos (hF k hk)
        unfold E37P20.lamT
        rw [if_neg (hF k hk), ← mul_inv]
        congr 1
        simp only [hw, waveSq]
        have hp := Real.pi_pos
        field_simp
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have h6 : ∑ k ∈ F, E37P20.lamT (lam / (2 * π)) k ≤ 2 * π ^ 2 / (lam / (2 * π)) :=
        le_trans (sl.sum_le_tsum F (fun k _ => E37P20.lamT_nonneg _ k)) bl
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
      rw [hB]
      have hp := Real.pi_pos
      field_simp
      ring
    refine h1.trans (mul_le_mul h2 h5 (Finset.sum_nonneg fun k hk => (inv_pos.2 (hwpos k hk)).le) ?_)
    rw [hA]
    refine mul_nonneg (by norm_num) (add_nonneg (tsum_nonneg fun k => ?_) (mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun k => ?_)))
    · exact mul_nonneg (pow_nonneg (waveSq_nn k) 2) (hE k)
    · exact mul_nonneg (waveSq_nn k) (hE k)
  have hAB : 0 ≤ A * B := by
    have := hfin ∅ (by simp)
    simpa using this
  have hle : ∑' k, flu f k ≤ Real.sqrt (A * B) := by
    refine Real.tsum_le_of_sum_le (flu_nn f) (fun F => ?_)
    have e : ∑ k ∈ F, flu f k = ∑ k ∈ F.filter (fun k => k ≠ 0), Af f k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold flu
      by_cases hk : k = 0 <;> simp [hk]
    rw [e]
    refine Real.le_sqrt_of_sq_le (hfin _ fun k hk => (Finset.mem_filter.1 hk).2)
  have h := pow_le_pow_left₀ (tsum_nonneg (flu_nn f)) hle 2
  rw [Real.sq_sqrt hAB] at h
  refine h.trans (le_of_eq ?_)
  rw [hB]
  ring

lemma young_S {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) {ν : ℝ} (hν : 0 < ν) :
    stretching f ≤ ν * lapSq f / 2 + 3 * gradSq f ^ 3 / (32 * π ^ 2 * ν ^ 3) := by
  obtain ⟨sG, sH⟩ := summable_waveSq_modeE h3
  have hE : ∀ k, 0 ≤ modeE f k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 : 0 ≤ gradSq f := tsum_nonneg fun k => mul_nonneg (waveSq_nn k) (hE k)
  have hH0 : 0 ≤ lapSq f := tsum_nonneg fun k => mul_nonneg (pow_nonneg (waveSq_nn k) 2) (hE k)
  have he0 : 0 ≤ E37P20.eng f := tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := E37P20.field_any_mean h3 hd hr
  set c : ℝ := 3 / (32 * π ^ 2 * ν ^ 3) with hc
  have hc0 : 0 ≤ c := by positivity
  have erhs : 3 * gradSq f ^ 3 / (32 * π ^ 2 * ν ^ 3) = c * gradSq f ^ 3 := by rw [hc]; ring
  rw [erhs]
  rcases eq_or_lt_of_le he0 with he | he
  · have hG : gradSq f = 0 := by
      rw [← he, zero_mul] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    have hz : ∀ k, waveSq k * modeE f k = 0 := by
      intro k
      refine le_antisymm ?_ (mul_nonneg (waveSq_nn k) (hE k))
      rw [← hG]
      exact sG.le_tsum k (fun j _ => mul_nonneg (waveSq_nn j) (hE j))
    have hH : lapSq f = 0 := by
      unfold lapSq
      have : ∀ k, waveSq k ^ 2 * modeE f k = 0 := fun k => by
        rw [pow_two, mul_assoc, hz k, mul_zero]
      simp [this]
    have h4 := E37P20.diff_le_cubic h3 hd hr
    rw [hH, hG] at h4
    have h5 : stretching f ≤ 0 := by
      have e : (3 * (0:ℝ) ^ 3 / (256 * π ^ 2)) = 0 := by simp
      rw [e] at h4
      linarith
    rw [hH, hG]
    simpa using h5
  · have h4 : (E37P20.eng f * lapSq f - gradSq f ^ 2) ^ 2 ≤ (E37P20.eng f * lapSq f) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      have := sq_nonneg (gradSq f)
      linarith
    have h5 : 9 * π ^ 2 * stretching f ^ 4 ≤ gradSq f ^ 3 * lapSq f ^ 3 := by
      have h6 := h1.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_nonneg hG0 3) hH0))
      have h7 : E37P20.eng f ^ 2 * (9 * π ^ 2 * stretching f ^ 4)
          ≤ E37P20.eng f ^ 2 * (gradSq f ^ 3 * lapSq f ^ 3) := by
        refine le_trans (le_of_eq (by ring)) (h6.trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_left h7 (pow_pos he 2)
    by_contra hcon
    have hlt : ν * lapSq f / 2 + c * gradSq f ^ 3 < stretching f := not_le.1 hcon
    set x : ℝ := ν * lapSq f / 6 with hx
    set y : ℝ := c * gradSq f ^ 3 with hy
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 ≤ y := mul_nonneg hc0 (pow_nonneg hG0 3)
    have hxy : ν * lapSq f / 2 + y = 3 * x + y := by rw [hx]; ring
    have h8 : 256 * x ^ 3 * y ≤ (3 * x + y) ^ 4 := by
      have e : (3 * x + y) ^ 4 - 256 * x ^ 3 * y = (x - y) ^ 2 * (81 * x ^ 2 + 14 * x * y + y ^ 2) := by ring
      have h0 : 0 ≤ (x - y) ^ 2 * (81 * x ^ 2 + 14 * x * y + y ^ 2) := mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h9 : (3 * x + y) ^ 4 < stretching f ^ 4 :=
      pow_lt_pow_left₀ (hxy ▸ hlt) (by positivity) (by norm_num)
    have h10 : 9 * π ^ 2 * (256 * x ^ 3 * y) = gradSq f ^ 3 * lapSq f ^ 3 := by
      rw [hx, hy, hc]
      have hp := Real.pi_pos
      have hne := hν.ne'
      field_simp
      ring
    have h11 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h8 h9) (show (0:ℝ) < 9 * π ^ 2 by positivity)
    linarith

lemma eng_mild_one {T : ℝ} {b₀ : Field} {b : ℝ → Field} (hu : MildSolution 2 1 T b₀ b) (hd : DivFree b₀)
    (hr : IsRealField b₀) (hT : 0 ≤ T) :
    E37P20.eng (b T) ≤ E37P20.eng b₀ ∧ ∫ s in (0:ℝ)..T, gradSq (b s) ≤ E37P20.eng b₀ / 2 := by
  have h := E37P20.energy_at hu hd hr hT (t := T) ⟨hT, le_rfl⟩
  have h0 : 0 ≤ ∫ s in (0:ℝ)..T, gradSq (b s) :=
    intervalIntegral.integral_nonneg hT fun s _ => tsum_nonneg fun k =>
      mul_nonneg (waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ E37P20.eng (b T) := tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith

lemma mild_mode_zero {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : u t 0 = u₀ 0 := by
  rw [hu.duhamel t ht 0]
  funext a
  have h0 : ∀ τ : ℝ, (fun a => (heatMult ν (t - τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 a) = (0 : Fin 3 → ℂ) := by
    intro τ
    funext b
    simp [lerayField, leray]
  rw [show (∫ τ in (0:ℝ)..t, fun a => (heatMult ν (t - τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 a) = 0 from by
    rw [funext h0]
    exact intervalIntegral.integral_zero]
  simp [heatMult, waveSq, modeSq]

lemma fscale_divFree (c : ℝ) {f : Field} (h : DivFree f) : DivFree (fscale c f) := by
  intro k
  have : (∑ i, (k i : ℂ) * (fscale c f k i)) = (c : ℂ) * ∑ i, (k i : ℂ) * f k i := by
    simp only [fscale]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h k, mul_zero]

lemma fscale_real (c : ℝ) {f : Field} (h : IsRealField f) : IsRealField (fscale c f) := by
  intro k i
  show (c : ℂ) * f (-k) i = star ((c : ℂ) * f k i)
  rw [h k i, star_mul']
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]

lemma inHs3_of_rdf {f : Field} (h : E35P4D.RDF f) : InHs 3 f := by
  intro i
  obtain ⟨C, C0, hb⟩ := h 7
  show Summable (fun k : Mode => weight 3 k ^ 2 * ‖f k i‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_)
    (summable_w4.mul_left (C ^ 2))
  have h0 : (0:ℝ) < 1 + modeSq k := by have := modeSq_nn k; linarith
  have h1 : (1:ℝ) ≤ 1 + modeSq k := by have := modeSq_nn k; linarith
  have e : weight 7 k = weight 3 k * (1 + modeSq k) ^ 2 := by
    unfold weight
    rw [← Real.rpow_natCast (1 + modeSq k) 2, ← Real.rpow_add h0]
    congr 1
    norm_num
  have hw3 : 0 ≤ weight 3 k := Real.rpow_nonneg h0.le _
  have h2 : ‖f k i‖ ≤ OpenObligations.Torus.Fidelity.Acomp f k :=
    Finset.single_le_sum (f := fun j => ‖f k j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : weight 3 k * ‖f k i‖ * (1 + modeSq k) ^ 2 ≤ C := by
    have h4 := hb k
    rw [e] at h4
    refine le_trans ?_ h4
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw3 (pow_nonneg h0.le 2))
    linarith
  have h5 : weight 3 k * ‖f k i‖ ≤ C / (1 + modeSq k) ^ 2 := (le_div_iff₀ (pow_pos h0 2)).2 h3
  have h6 := pow_le_pow_left₀ (mul_nonneg hw3 (norm_nonneg _)) h5 2
  have h7 : (C / (1 + modeSq k) ^ 2) ^ 2 ≤ C ^ 2 * w4 k := by
    have e2 : (C / (1 + modeSq k) ^ 2) ^ 2 = C ^ 2 * (w4 k * w4 k) := by
      unfold w4
      rw [div_pow, div_eq_mul_inv, pow_two ((1 + modeSq k) ^ 2), mul_inv]
    rw [e2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (w4_nn k) (w4_le_one k)) (sq_nonneg _)
  rw [← mul_pow]
  exact h6.trans h7

lemma nrm0_int {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {a : Field} {u : ℝ → Field} (hs : ∀ r, InHs r a)
    (hd : DivFree a) (hr : IsRealField a) (hu : MildSolution 2 ν T a u) {lam : ℝ} (hlam : 0 < lam) :
    ∫ s in (0:ℝ)..T, nrm 0 (u s) ^ 2 ≤ 2 * Af a 0 ^ 2 * T
      + 3 / (2 * π * lam) * ((∫ s in (0:ℝ)..T, lapSq (u s)) + lam ^ 2 * ∫ s in (0:ℝ)..T, gradSq (u s)) := by
  have hD : ∀ n, E35P3R.DiffN T n u := fun n => E35P3S.diffN_u ν T hν hT a hs u hu n
  have hreg : E35P3R.Reg T u := E35P3R.DiffN.reg T 0 (hD 0)
  obtain ⟨iH, _, _⟩ := gradient_balance hT hν hu hd hr
  have iG : IntervalIntegrable (fun s => gradSq (u s)) volume 0 T := by
    obtain ⟨C, C0, hb⟩ := reg_bnd hreg 0

    obtain ⟨C1, C10, hb1⟩ := reg_bnd hreg 1
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    have e : ∀ s, gradSq (u s) = ∑' k, waveSq k * modeE (u s) k := fun s => rfl
    simp_rw [e]
    refine continuousOn_tsum (u := fun k => C1 * C1 * w4 k) (fun k => ?_) (summable_w4.mul_left _)
      (fun k s hs' => ?_)
    · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((hreg.2 k i).norm.pow 2))
    · have hE0 : 0 ≤ modeE (u s) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (waveSq_nn k) hE0)]
      have h1 : modeE (u s) k ≤ Af (u s) k ^ 2 := by
        unfold modeE Af
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (u s k 0), norm_nonneg (u s k 1), norm_nonneg (u s k 2),
          mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 1)),
          mul_nonneg (norm_nonneg (u s k 1)) (norm_nonneg (u s k 2)),
          mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 2))]
      have h2 := hb1 s hs' k
      rw [pow_one] at h2
      have h3 := pow_le_pow_left₀ (mul_nonneg (kap_nn k) (Af_nn _ _)) h2 2
      have h4 : w4 k ^ 2 ≤ w4 k := by
        rw [pow_two]
        exact mul_le_of_le_one_right (w4_nn k) (w4_le_one k)
      calc waveSq k * modeE (u s) k ≤ waveSq k * Af (u s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (waveSq_nn k)
        _ = (kap k * Af (u s) k) ^ 2 := by rw [mul_pow, kap_sq]
        _ ≤ (C1 * w4 k) ^ 2 := h3
        _ = C1 * C1 * w4 k ^ 2 := by ring
        _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)
  have hpt : ∀ s ∈ Icc 0 T, nrm 0 (u s) ^ 2
      ≤ 2 * Af a 0 ^ 2 + 3 / (2 * π * lam) * (lapSq (u s) + lam ^ 2 * gradSq (u s)) := by
    intro s hs'
    have hrdf : E35P4D.RDF (u s) := E35P4F.rdf_of_reg hreg hs'
    have f1 : InHs 3 (u s) := inHs3_of_rdf hrdf
    have hA := summable_A hrdf
    have e0 : Af (u s) 0 = Af a 0 := by
      unfold Af
      rw [mild_mode_zero hu hs']
    have e1 : nrm 0 (u s) = Af a 0 + ∑' k, flu (u s) k := by
      have h1 : nrm 0 (u s) = ∑' k, Af (u s) k := by
        unfold nrm
        exact tsum_congr fun k => by rw [pow_zero, one_mul]
      rw [h1, hA.tsum_eq_add_tsum_ite 0, e0]
      rfl
    have h2 := l1_sq f1 hlam
    have h3 : nrm 0 (u s) ^ 2 ≤ 2 * Af a 0 ^ 2 + 2 * (∑' k, flu (u s) k) ^ 2 := by
      rw [e1]
      nlinarith [sq_nonneg (Af a 0 - ∑' k, flu (u s) k)]
    refine h3.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (le_of_eq ?_)
    have hp := Real.pi_pos.ne'
    have hne := hlam.ne'
    field_simp
    ring
  have i0 : IntervalIntegrable (fun s => nrm 0 (u s) ^ 2) volume 0 T :=
    ((cont_nrm hreg 0).pow 2).intervalIntegrable_of_Icc hT
  have i1 : IntervalIntegrable (fun s => 3 / (2 * π * lam) * (lapSq (u s) + lam ^ 2 * gradSq (u s))) volume 0 T :=
    (iH.add (iG.const_mul _)).const_mul _
  have h := intervalIntegral.integral_mono_on hT i0 (intervalIntegrable_const.add i1) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const i1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add iH (iG.const_mul _),
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  ring

end E37P22

namespace Jacobs.Geometry.Continuation

open E37P22

lemma hs2_le_nrm {f : Field} (h : E35P4D.RDF f) : hsNormSq 2 f ≤ (nrm 0 f + nrm 2 f) ^ 2 := by
  set a : Mode → ℝ := fun k => (1 + modeSq k) * Af f k with ha
  have a0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (by have := modeSq_nn k; linarith) (Af_nn f k)
  have s0 := summable_kA h 0
  have s2 := summable_kA h 2
  have hle : ∀ k, a k ≤ kap k ^ 0 * Af f k + kap k ^ 2 * Af f k := by
    intro k
    have hm : modeSq k ≤ kap k ^ 2 := by
      rw [kap_sq]
      unfold waveSq
      have h1 : (1:ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
      exact le_mul_of_one_le_left (modeSq_nn k) h1
    have := mul_le_mul_of_nonneg_right hm (Af_nn f k)
    simp only [ha, pow_zero, one_mul]
    nlinarith
  have sa : Summable a := Summable.of_nonneg_of_le a0 hle (s0.add s2)
  have hS : ∑' k, a k ≤ nrm 0 f + nrm 2 f := by
    refine (sa.tsum_le_tsum hle (s0.add s2)).trans (le_of_eq ?_)
    rw [s0.tsum_add s2]
    rfl
  set S := ∑' k, a k with hSd
  have S0 : 0 ≤ S := tsum_nonneg a0
  have hsqle : ∀ k, a k ^ 2 ≤ S * a k := fun k => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (sa.le_tsum k fun j _ => a0 j) (a0 k)
  have sq : Summable fun k => a k ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hsqle (sa.mul_left S)
  have hw : ∀ k, weight 2 k = 1 + modeSq k := fun k => by
    unfold weight
    rw [show (2:ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hcomp : ∀ k, ∑ i : Fin 3, weight 2 k ^ 2 * ‖f k i‖ ^ 2 ≤ a k ^ 2 := by
    intro k
    rw [hw k, ← Finset.mul_sum]
    have h3 : ∑ i : Fin 3, ‖f k i‖ ^ 2 ≤ Af f k ^ 2 := by
      unfold Af
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [mul_nonneg (norm_nonneg (f k 0)) (norm_nonneg (f k 1)),
        mul_nonneg (norm_nonneg (f k 1)) (norm_nonneg (f k 2)),
        mul_nonneg (norm_nonneg (f k 0)) (norm_nonneg (f k 2))]
    simp only [ha]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have si : ∀ i : Fin 3, Summable fun k => weight 2 k ^ 2 * ‖f k i‖ ^ 2 := by
    intro i
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_) sq
    exact (Finset.single_le_sum (f := fun j => weight 2 k ^ 2 * ‖f k j‖ ^ 2)
      (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans (hcomp k)
  have e : hsNormSq 2 f = ∑' k, ∑ i : Fin 3, weight 2 k ^ 2 * ‖f k i‖ ^ 2 := by
    unfold hsNormSq hsNormSqS
    exact (Summable.tsum_finsetSum fun i _ => si i).symm
  have sc : Summable fun k => ∑ i : Fin 3, weight 2 k ^ 2 * ‖f k i‖ ^ 2 :=
    summable_sum fun i _ => si i
  have h1 : hsNormSq 2 f ≤ S ^ 2 := by
    rw [e]
    refine (sc.tsum_le_tsum hcomp sq).trans ?_
    refine (sq.tsum_le_tsum hsqle (sa.mul_left S)).trans (le_of_eq ?_)
    rw [tsum_mul_left, ← hSd, pow_two]
  exact h1.trans (pow_le_pow_left₀ S0 hS 2)

noncomputable def wienerCeil (ν t K G0 A0 : ℝ) : ℝ :=
  2 * A0 ^ 2 * t + 3 / (2 * π) * ((G0 + 2 * (3 * K ^ 3 / (32 * π ^ 2 * ν ^ 3)) * t) / ν + K * t)

theorem wiener_integral_le {ν t K : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) {a : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r a) (hd : DivFree a) (hr : IsRealField a) (hu : MildSolution 2 ν t a u)
    (hK : ∀ s ∈ Icc 0 t, gradSq (u s) ≤ K) :
    ∫ s in (0:ℝ)..t, nrm 0 (u s) ^ 2 ≤ wienerCeil ν t K (gradSq a) (Af a 0) := by
  have hD : ∀ n, E35P3R.DiffN t n u := fun n => E35P3S.diffN_u ν t hν ht a hs u hu n
  have hreg : E35P3R.Reg t u := E35P3R.DiffN.reg t 0 (hD 0)
  obtain ⟨iH, iS, hbal⟩ := gradient_balance ht hν hu hd hr
  have G0nn : ∀ f : Field, 0 ≤ gradSq f := fun f => tsum_nonneg fun k =>
    mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have K0 : 0 ≤ K := (G0nn _).trans (hK 0 ⟨le_rfl, ht⟩)
  set c : ℝ := 3 * K ^ 3 / (32 * π ^ 2 * ν ^ 3) with hc
  have c0 : 0 ≤ c := by positivity
  have hpt : ∀ s ∈ Icc 0 t, stretching (u s) ≤ ν / 2 * lapSq (u s) + c := by
    intro s hs'
    have f1 : InHs 3 (u s) := inHs3_of_rdf (E35P4F.rdf_of_reg hreg hs')
    have f2 : DivFree (u s) := Jacobs.Geometry.Preserve.divFree_preserved 2 ν t a u hu hd s hs'
    have f3 : IsRealField (u s) :=
      Jacobs.Geometry.Preserve.real_preserved 2 ν t a u (by norm_num) hν hu hr s hs'
    refine (young_S f1 f2 f3 hν).trans ?_
    have h3 : 3 * gradSq (u s) ^ 3 / (32 * π ^ 2 * ν ^ 3) ≤ c := by
      rw [hc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G0nn _) (hK s hs') 3) (by norm_num)) (by positivity)
    have e : ν * lapSq (u s) / 2 = ν / 2 * lapSq (u s) := by ring
    linarith
  have hIS : ∫ s in (0:ℝ)..t, stretching (u s) ≤ ν / 2 * (∫ s in (0:ℝ)..t, lapSq (u s)) + c * t := by
    have h := intervalIntegral.integral_mono_on ht iS ((iH.const_mul (ν / 2)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (iH.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    linarith
  have hIH : ∫ s in (0:ℝ)..t, lapSq (u s) ≤ (gradSq a + 2 * c * t) / ν := by
    have G1 := G0nn (u t)
    have h : ν * (∫ s in (0:ℝ)..t, lapSq (u s)) ≤ gradSq a + 2 * c * t := by nlinarith
    rw [le_div_iff₀ hν, mul_comm]
    exact h
  have hIG : ∫ s in (0:ℝ)..t, gradSq (u s) ≤ K * t := by
    by_cases iG : IntervalIntegrable (fun s => gradSq (u s)) volume 0 t
    · have h := intervalIntegral.integral_mono_on ht iG intervalIntegrable_const hK
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      linarith
    · rw [intervalIntegral.integral_undef iG]
      exact mul_nonneg K0 ht
  have h := nrm0_int hν ht hs hd hr hu (lam := 1) one_pos
  refine h.trans ?_
  unfold wienerCeil
  rw [← hc, mul_one, one_pow, one_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hIH hIG) (by positivity))

theorem h2_of_grad {ν t K B : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) {a : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r a) (hd : DivFree a) (hr : IsRealField a) (hu : MildSolution 2 ν t a u)
    (hK : ∀ s ∈ Icc 0 t, gradSq (u s) ≤ K) (hB : wienerCeil ν t K (gradSq a) (Af a 0) ≤ B) :
    hsNormSq 2 (u t) ≤ (nrm 0 a * Real.exp (16 / ν * B) + nrm 2 a * Real.exp (256 / ν * B)) ^ 2 := by
  have hD : ∀ n, E35P3R.DiffN t n u := fun n => E35P3S.diffN_u ν t hν ht a hs u hu n
  have hreg : E35P3R.Reg t u := E35P3R.DiffN.reg t 0 (hD 0)
  have tI : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hI := (wiener_integral_le hν ht hs hd hr hu hK).trans hB
  have g0 := nrm_growth hν ht hs hu 0 t tI
  have g2 := nrm_growth hν ht hs hu 2 t tI
  have b0 : nrm 0 (u t) ≤ nrm 0 a * Real.exp (16 / ν * B) := by
    refine g0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (nrm_nn _ _))
    rw [show ((4:ℝ) ^ (0 + 2)) = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have b2 : nrm 2 (u t) ≤ nrm 2 a * Real.exp (256 / ν * B) := by
    refine g2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (nrm_nn _ _))
    rw [show ((4:ℝ) ^ (2 + 2)) = 256 by norm_num]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  refine (hs2_le_nrm (E35P4F.rdf_of_reg hreg tI)).trans ?_
  exact pow_le_pow_left₀ (add_nonneg (nrm_nn _ _) (nrm_nn _ _)) (add_le_add b0 b2) 2

theorem grad_unbounded {ν : ℝ} (hν : 0 < ν) {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 ν u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (K : ℝ) (hK : ∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → gradSq (u t) ≤ K) : False := by
  have hlim := OpenObligations.Torus.Blowup.K7_blowup_alternative 2 ν (by norm_num) hν u₀ (hs 2) hd
    Tstar u hmax htop
  obtain ⟨Ts, hTs⟩ : ∃ Ts : ℝ, Ts = Tstar.toReal := ⟨_, rfl⟩
  rw [← hTs] at hlim hK
  have hTspos : 0 < Ts := by rw [hTs]; exact ENNReal.toReal_pos hmax.pos.ne' htop
  have hlt : ∀ t : ℝ, t < Ts → ENNReal.ofReal t < Tstar := fun t ht => by
    have : Tstar = ENNReal.ofReal Ts := by rw [hTs]; exact (ENNReal.ofReal_toReal htop).symm
    rw [this]; exact (ENNReal.ofReal_lt_ofReal_iff hTspos).2 ht
  have G0nn : ∀ f : Field, 0 ≤ gradSq f := fun f => tsum_nonneg fun k =>
    mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have K0 : 0 ≤ K := (G0nn _).trans (hK 0 le_rfl hTspos)
  set B : ℝ := wienerCeil ν Ts K (gradSq u₀) (Af u₀ 0) with hB
  set M : ℝ := (nrm 0 u₀ * Real.exp (16 / ν * B) + nrm 2 u₀ * Real.exp (256 / ν * B)) ^ 2 with hM
  have hbound : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNormSq 2 (u t) ≤ M := by
    intro t t0 tT
    have mono : wienerCeil ν t K (gradSq u₀) (Af u₀ 0) ≤ B := by
      rw [hB]
      unfold wienerCeil
      have G1 := G0nn u₀
      gcongr
    exact h2_of_grad hν t0 hs hd hr (hmax.mild t t0 (hlt t tT))
      (fun s hs' => hK s hs'.1 (lt_of_le_of_lt hs'.2 tT)) mono
  have hev := hlim.eventually (Filter.eventually_gt_atTop M)
  have hIoo : Set.Ioo (0 : ℝ) Ts ∈ nhdsWithin Ts (Set.Iio Ts) := Ioo_mem_nhdsLT hTspos
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Filter.eventually_of_mem hIoo (fun x hx => hx))).exists
  exact absurd ht1 (not_lt.2 (hbound t ht2.1.le ht2.2))

end Jacobs.Geometry.Continuation

section
open intervalIntegral OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)
namespace OpenObligations.Torus.Energy

theorem h1_unbounded {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    (M : ℝ) (hM : ∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → hsNorm 1 (u t) ≤ M) : False := by
  refine Jacobs.Geometry.Continuation.grad_unbounded one_pos hs hd hr hmax htop (4 * π ^ 2 * M ^ 2) fun t h0 ht => ?_
  have hu : MildSolution 2 1 t u₀ u := hmax.mild t h0 ((ENNReal.ofReal_lt_iff_lt_toReal h0 htop).2 ht)
  have hin := hu.inHs t ⟨h0, le_rfl⟩
  have h1' : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) hin
  have h0' : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) hin
  have hsplit := (h1_split h1' h0').2
  have hsq : hsNormSq 1 (u t) ≤ M ^ 2 := (Real.sqrt_le_iff.mp (hM t h0 ht)).2
  have n0 := hsNormSq_nn 0 (u t)
  have hG4 : gradSq (u t) / (4 * π ^ 2) ≤ M ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at hG4
  linarith

theorem failure_shape (hG : ¬ GlobalRegularityTorus) :
    ∃ u₀ : Field, (∀ r, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ ∧
      ∃ Ts : ℝ, 0 < Ts ∧ ∃ u : ℝ → Field,
        (∀ t, 0 ≤ t → t < Ts → MildSolution 2 1 t u₀ u) ∧
        (∀ t, 0 ≤ t → t < Ts → hsNormSq 0 (u t) + 2 * ∫ τ in (0 : ℝ)..t, gradSq (u τ) = hsNormSq 0 u₀) ∧
        (∀ t, 0 ≤ t → t < Ts → ∫ τ in (0 : ℝ)..t, gradSq (u τ) ≤ hsNormSq 0 u₀ / 2) ∧
        ∀ M : ℝ, ∃ t, 0 ≤ t ∧ t < Ts ∧ M < gradSq (u t) := by
  by_contra hne
  refine hG (core_global_of_unit fun u₀ hs hd hz hr => ?_)
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  by_cases htop : Tstar = ⊤
  · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  exfalso
  have hTspos : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have hmild : ∀ t, 0 ≤ t → t < Tstar.toReal → MildSolution 2 1 t u₀ u := fun t h0 ht =>
    hmax.mild t h0 ((ENNReal.ofReal_lt_iff_lt_toReal h0 htop).2 ht)
  have hen : ∀ t, 0 ≤ t → t < Tstar.toReal → hsNormSq 0 (u t) + 2 * ∫ τ in (0 : ℝ)..t, gradSq (u τ) = hsNormSq 0 u₀ :=
    fun t h0 ht => by simpa using (energy_identity h0 one_pos (hmild t h0 ht) hd hr).2
  refine hne ⟨u₀, hs, hd, hz, hr, Tstar.toReal, hTspos, u, hmild, hen, fun t h0 ht => ?_, fun M => ?_⟩
  · have := hen t h0 ht
    have := hsNormSq_nn 0 (u t)
    linarith
  · by_contra hb
    push Not at hb
    refine h1_unbounded hs hd hr hmax htop (Real.sqrt (hsNormSq 0 u₀ + M / (4 * π ^ 2))) fun t h0 ht => ?_
    apply Real.sqrt_le_sqrt
    have hin := (hmild t h0 ht).inHs t ⟨h0, le_rfl⟩
    rw [(h1_split (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hin) (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hin)).2]
    have h1 := hen t h0 ht
    have h2 : 0 ≤ ∫ τ in (0 : ℝ)..t, gradSq (u τ) := intervalIntegral.integral_nonneg h0 fun τ _ => gradSq_nn _
    have h3 := hb t h0 ht
    have h4 : gradSq (u t) / (4 * π ^ 2) ≤ M / (4 * π ^ 2) := by gcongr
    linarith

theorem failure_collects_stretching (hG : ¬ GlobalRegularityTorus) :
    ∃ u₀ : Field, (∀ r, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ ∧
      ∃ Ts : ℝ, 0 < Ts ∧ ∃ u : ℝ → Field,
        (∀ t, 0 ≤ t → t < Ts → MildSolution 2 1 t u₀ u) ∧
        (∀ t, 0 ≤ t → t < Ts → ∫ τ in (0 : ℝ)..t, gradSq (u τ) ≤ hsNormSq 0 u₀ / 2) ∧
        (∀ t, 0 ≤ t → t < Ts → gradSq (u t) + 2 * ∫ τ in (0 : ℝ)..t, lapSq (u τ) = gradSq u₀ + 2 * ∫ τ in (0 : ℝ)..t, stretching (u τ)) ∧
        ∀ M : ℝ, ∃ t, 0 ≤ t ∧ t < Ts ∧ M < (∫ τ in (0 : ℝ)..t, stretching (u τ)) - ∫ τ in (0 : ℝ)..t, lapSq (u τ) := by
  obtain ⟨u₀, hs, hd, hz, hr, Ts, hTs, u, hmild, -, hacc, hun⟩ := failure_shape hG
  have hbal : ∀ t, 0 ≤ t → t < Ts → gradSq (u t) + 2 * ∫ τ in (0 : ℝ)..t, lapSq (u τ) = gradSq u₀ + 2 * ∫ τ in (0 : ℝ)..t, stretching (u τ) :=
    fun t h0 ht => by simpa using (gradient_balance h0 one_pos (hmild t h0 ht) hd hr).2.2
  refine ⟨u₀, hs, hd, hz, hr, Ts, hTs, u, hmild, hacc, hbal, fun M => ?_⟩
  obtain ⟨t, h0, ht, hM⟩ := hun (2 * M + gradSq u₀)
  exact ⟨t, h0, ht, by have := hbal t h0 ht; linarith⟩

end OpenObligations.Torus.Energy
end

#print axioms Jacobs.Geometry.Continuation.grad_unbounded
#print axioms OpenObligations.Torus.Energy.h1_unbounded
#print axioms OpenObligations.Torus.Energy.failure_shape
#print axioms OpenObligations.Torus.Energy.failure_collects_stretching
