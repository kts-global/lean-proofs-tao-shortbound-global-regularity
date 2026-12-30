import E37P20_Entry_v1

set_option autoImplicit false

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P21

open E37P20

noncomputable def qQ (f : Field) : ℝ := eng f * lapSq f + gradSq f ^ 2
noncomputable def qD (f : Field) : ℝ :=
  (eng f * lapSq f) ^ 2 - 6 * (eng f * lapSq f) * gradSq f ^ 2 + (gradSq f ^ 2) ^ 2

lemma qQ_nonneg (f : Field) : 0 ≤ qQ f :=
  add_nonneg (mul_nonneg (eng_nonneg f) (lapSq_nn f)) (sq_nonneg _)

lemma deficit_identity (f : Field) :
    qQ f ^ 4 - qD f ^ 2
      = 16 * (eng f * lapSq f) * gradSq f ^ 2 * (eng f * lapSq f - gradSq f ^ 2) ^ 2 := by
  unfold qQ qD; ring

lemma deficit_nonneg (f : Field) : 0 ≤ qQ f ^ 4 - qD f ^ 2 := by
  rw [deficit_identity]
  have h1 : 0 ≤ eng f * lapSq f := mul_nonneg (eng_nonneg f) (lapSq_nn f)
  positivity

theorem spectral_field {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    144 * π ^ 2 * (eng f * stretching f) ^ 4 ≤ (eng f * gradSq f) * (qQ f ^ 4 - qD f ^ 2) := by
  have h := (field_any_mean h3 hd hr).1
  have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 16 * eng f ^ 2 by positivity)
  rw [deficit_identity]
  calc 144 * π ^ 2 * (eng f * stretching f) ^ 4
      = 16 * eng f ^ 2 * (9 * π ^ 2 * eng f ^ 2 * stretching f ^ 4) := by ring
    _ ≤ 16 * eng f ^ 2 * (gradSq f ^ 3 * lapSq f * (eng f * lapSq f - gradSq f ^ 2) ^ 2) := h2
    _ = (eng f * gradSq f)
          * (16 * (eng f * lapSq f) * gradSq f ^ 2 * (eng f * lapSq f - gradSq f ^ 2) ^ 2) := by ring

theorem spectral_universal {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) {v : ℝ}
    (hv : 0 ≤ v) (hP : eng f * gradSq f ≤ 144 * π ^ 2 * v ^ 4) :
    4 * qQ f ^ 3 * (eng f * stretching f) ≤ v * (4 * qQ f ^ 4 - qD f ^ 2) := by
  have hQ := qQ_nonneg f
  have hdef := deficit_nonneg f
  have h := spectral_field h3 hd hr
  have h4 : (eng f * stretching f) ^ 4 ≤ v ^ 4 * (qQ f ^ 4 - qD f ^ 2) := by
    have h' : 144 * π ^ 2 * (eng f * stretching f) ^ 4
        ≤ 144 * π ^ 2 * (v ^ 4 * (qQ f ^ 4 - qD f ^ 2)) := by
      refine h.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hP hdef
    exact le_of_mul_le_mul_left h' (by positivity)
  rcases eq_or_lt_of_le hv with hv0 | hv0
  · have hx : eng f * stretching f = 0 := by
      have : (eng f * stretching f) ^ 4 ≤ 0 := by rw [← hv0] at h4; simpa using h4
      have h0 : (eng f * stretching f) ^ 4 = 0 := le_antisymm this (by positivity)
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h0
    rw [hx, ← hv0]; simp
  · have key : 4 * (v * qQ f) ^ 3 * (eng f * stretching f)
        ≤ (eng f * stretching f) ^ 4 + 3 * (v * qQ f) ^ 4 := by
      have e : (eng f * stretching f) ^ 4 + 3 * (v * qQ f) ^ 4
          - 4 * (v * qQ f) ^ 3 * (eng f * stretching f)
          = (eng f * stretching f - v * qQ f) ^ 2
            * ((eng f * stretching f + v * qQ f) ^ 2 + 2 * (v * qQ f) ^ 2) := by ring
      have : 0 ≤ (eng f * stretching f - v * qQ f) ^ 2
          * ((eng f * stretching f + v * qQ f) ^ 2 + 2 * (v * qQ f) ^ 2) := by positivity
      linarith
    have h5 : v ^ 3 * (4 * qQ f ^ 3 * (eng f * stretching f))
        ≤ v ^ 3 * (v * (4 * qQ f ^ 4 - qD f ^ 2)) := by
      have e1 : v ^ 3 * (4 * qQ f ^ 3 * (eng f * stretching f))
          = 4 * (v * qQ f) ^ 3 * (eng f * stretching f) := by ring
      have e2 : v ^ 3 * (v * (4 * qQ f ^ 4 - qD f ^ 2))
          = v ^ 4 * (qQ f ^ 4 - qD f ^ 2) + 3 * (v * qQ f) ^ 4 := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left h5 (by positivity)

theorem growth_window {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (hg : qQ f < eng f * stretching f) :
    144 * π ^ 2 < eng f * gradSq f ∧
      (eng f * gradSq f) * qD f ^ 2 < (eng f * gradSq f - 144 * π ^ 2) * qQ f ^ 4 := by
  have hQ := qQ_nonneg f
  have h := spectral_field h3 hd hr
  have hx4 : qQ f ^ 4 < (eng f * stretching f) ^ 4 := pow_lt_pow_left₀ hg hQ (by norm_num)
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have h1 : 144 * π ^ 2 * qQ f ^ 4 < (eng f * gradSq f) * (qQ f ^ 4 - qD f ^ 2) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hx4 hM) h
  have hP0 : 0 ≤ eng f * gradSq f := mul_nonneg (eng_nonneg f) (gradSq_nn f)
  have h2 : (eng f * gradSq f) * (qQ f ^ 4 - qD f ^ 2) ≤ (eng f * gradSq f) * qQ f ^ 4 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (qD f)]) hP0
  refine ⟨?_, by nlinarith [h1]⟩
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2) (pow_nonneg hQ 4)

theorem region_point {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (hP : eng f * gradSq f ≤ 144 * π ^ 2) :
    4 * qQ f ^ 3 * (eng f * stretching f - qQ f) + qD f ^ 2 ≤ 0 := by
  have h := spectral_universal h3 hd hr (v := 1) zero_le_one (by simpa using hP)
  have e : 4 * qQ f ^ 3 * (eng f * stretching f - qQ f) + qD f ^ 2
      = 4 * qQ f ^ 3 * (eng f * stretching f) - (1 * (4 * qQ f ^ 4 - qD f ^ 2)) := by ring
  rw [e]; linarith

theorem region_point_div {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (hP : eng f * gradSq f ≤ 144 * π ^ 2) :
    2 * (eng f * (stretching f - lapSq f) - gradSq f ^ 2) ≤ -(qD f ^ 2 / qQ f ^ 3 / 2) := by
  have e : eng f * (stretching f - lapSq f) - gradSq f ^ 2 = eng f * stretching f - qQ f := by
    unfold qQ; ring
  rw [e]
  rcases eq_or_lt_of_le (qQ_nonneg f) with hQ | hQ
  · have h4 := (spectral_field h3 hd hr).trans
      (mul_le_mul_of_nonneg_right hP (deficit_nonneg f))
    rw [← hQ] at h4
    have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
    have h5 : (eng f * stretching f) ^ 4 ≤ 0 := by
      have : 144 * π ^ 2 * (eng f * stretching f) ^ 4 ≤ 144 * π ^ 2 * 0 := by
        refine h4.trans ?_
        have : (0:ℝ) ^ 4 - qD f ^ 2 ≤ 0 := by nlinarith [sq_nonneg (qD f)]
        have := mul_le_mul_of_nonneg_left this hM.le
        simpa using this
      exact le_of_mul_le_mul_left this hM
    have hx : eng f * stretching f = 0 :=
      pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (le_antisymm h5 (by positivity))
    rw [hx, ← hQ]; simp
  · have h := region_point h3 hd hr hP
    have hQ3 : 0 < qQ f ^ 3 := pow_pos hQ 3
    have h' : eng f * stretching f - qQ f ≤ -(qD f ^ 2 / (4 * qQ f ^ 3)) := by
      rw [← neg_div, le_div_iff₀ (by positivity)]
      linarith
    have e2 : qD f ^ 2 / qQ f ^ 3 / 2 = 2 * (qD f ^ 2 / (4 * qQ f ^ 3)) := by
      field_simp
      ring
    linarith

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma weight_sq_one_add (s : ℝ) (k : Mode) : weight s k ^ 2 = (1 + modeSq k) ^ s := by
  have h : 0 ≤ 1 + modeSq k := by have := modeSq_nonneg' k; linarith
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  congr 1
  push_cast
  ring

lemma lapSq_eq_hs {f : Field} (hf : InHs 2 f) :
    lapSq f = 16 * π ^ 4 * (hsNormSq 2 f - 2 * hsNormSq 1 f + hsNormSq 0 f) := by
  have h2 := hasSum_hs 2 hf
  have h1 := hasSum_hs 1 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) hf)
  have h0 := hasSum_hs 0 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) hf)
  have h := ((h2.sub (h1.mul_left 2)).add h0).mul_left (16 * π ^ 4)
  unfold lapSq
  rw [← h.tsum_eq]
  refine tsum_congr fun k => ?_
  have hm : 0 ≤ modeSq k := modeSq_nonneg' k
  have w2 : weight 2 k ^ 2 = (1 + modeSq k) ^ 2 := by
    rw [weight_sq_one_add]; exact Real.rpow_natCast _ 2
  have w1 : weight 1 k ^ 2 = 1 + modeSq k := by
    rw [weight_sq_one_add, Real.rpow_one]
  have w0 : weight 0 k ^ 2 = 1 := by
    rw [weight_sq_one_add, Real.rpow_zero]
  rw [w2, w1, w0]
  unfold waveSq
  ring

lemma lapSq_cont (hu : MildSolution 2 1 T u₀ u) : ContinuousOn (fun t => lapSq (u t)) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => 16 * π ^ 4 * (hsNormSq 2 (u t) - 2 * hsNormSq 1 (u t) + hsNormSq 0 (u t)))
      (Icc 0 T) :=
    continuousOn_const.mul
      (((hs_cont le_rfl hu).sub (continuousOn_const.mul (hs_cont (by norm_num) hu))).add
        (hs_cont (by norm_num) hu))
  exact hc.congr fun t ht => lapSq_eq_hs (hu.inHs t ht)

lemma dissip_int (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    IntervalIntegrable (fun r => qD (u r) ^ 2 / qQ (u r) ^ 3) volume 0 T := by
  have he := eng_cont hu hd hr hT
  have hg := gradSq_cont hu
  have hh := lapSq_cont hu
  have hQ : ContinuousOn (fun r => qQ (u r)) (Icc 0 T) := (he.mul hh).add (hg.pow 2)
  have hD : ContinuousOn (fun r => qD (u r)) (Icc 0 T) :=
    (((he.mul hh).pow 2).sub ((continuousOn_const.mul (he.mul hh)).mul (hg.pow 2))).add
      ((hg.pow 2).pow 2)
  have hQi : IntervalIntegrable (fun r => qQ (u r)) volume 0 T := hQ.intervalIntegrable_of_Icc hT
  refine hQi.mono_fun' ?_ ?_
  · have hsub : Set.uIoc (0:ℝ) T ⊆ Icc 0 T := by
      rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self
    have m1 : AEMeasurable (fun r => qD (u r)) (volume.restrict (Set.uIoc (0:ℝ) T)) :=
      (hD.mono hsub).aemeasurable measurableSet_uIoc
    have m2 : AEMeasurable (fun r => qQ (u r)) (volume.restrict (Set.uIoc (0:ℝ) T)) :=
      (hQ.mono hsub).aemeasurable measurableSet_uIoc
    exact ((m1.pow_const 2).div (m2.pow_const 3)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun r => ?_
    have hq := qQ_nonneg (u r)
    have hn : 0 ≤ qD (u r) ^ 2 / qQ (u r) ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hq 3)
    show ‖qD (u r) ^ 2 / qQ (u r) ^ 3‖ ≤ qQ (u r)
    rw [Real.norm_of_nonneg hn]
    rcases eq_or_lt_of_le hq with hq0 | hq0
    · rw [← hq0]; simp
    · rw [div_le_iff₀ (pow_pos hq0 3)]
      have h := deficit_nonneg (u r)
      nlinarith [h]

theorem spectral_dissipation (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) (h0 : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2)
    {s t : ℝ} (hs' : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    eng (u t) * gradSq (u t) + (1 / 2) * (∫ r in s..t, qD (u r) ^ 2 / qQ (u r) ^ 3)
      ≤ eng (u s) * gradSq (u s) := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hs') (by rw [Set.uIcc_of_le hT]; exact ht)
  have hi := (prod_int hu hd hr hT).mono_set hsub
  have hj := (dissip_int hu hd hr hT).mono_set hsub
  have hreg := product_region hs hu hd hr hT h0
  have hmono : (∫ r in s..t, 2 * (eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2))
      ≤ ∫ r in s..t, -(qD (u r) ^ 2 / qQ (u r) ^ 3 / 2) := by
    refine intervalIntegral.integral_mono_on hst (hi.const_mul 2) (hj.div_const 2).neg fun r hr' => ?_
    have hrI : r ∈ Icc (0:ℝ) T := ⟨hs'.1.trans hr'.1, hr'.2.trans ht.2⟩
    obtain ⟨a, b, c⟩ := field_facts hs hu hd hr hrI
    exact region_point_div a b c (hreg r hrI)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_div] at hmono
  have hp := product_increment hu hd hr hT hs' ht hst
  linarith

end E37P21

#print axioms E37P21.spectral_field
#print axioms E37P21.spectral_universal
#print axioms E37P21.growth_window
#print axioms E37P21.region_point
#print axioms E37P21.lapSq_cont
#print axioms E37P21.spectral_dissipation
