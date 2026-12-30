import E37P20_Global_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

lemma grad_unbounded {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    (M : ℝ) (hM : ∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → gradSq (u t) ≤ M) : False := by
  refine h1_unbounded hs hd hr hmax htop (Real.sqrt (hsNormSq 0 u₀ + M / (4 * π ^ 2)))
    (fun t ht0 htlt => ?_)
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  have htI : t ∈ Icc (0:ℝ) t := ⟨ht0, le_rfl⟩
  have h2 : InHs 2 (u t) := hu.inHs t htI
  have h1' : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h2
  have h0' : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h2
  have hsplit := (h1_split h1' h0').2
  have hen := (energy_identity ht0 one_pos hu hd hr).2
  have hI : 0 ≤ ∫ s in (0:ℝ)..t, gradSq (u s) :=
    intervalIntegral.integral_nonneg ht0 (fun s _ => gradSq_nn _)
  have hpi : (0:ℝ) ≤ 4 * π ^ 2 := by positivity
  have hg4 := div_le_div_of_nonneg_right (hM t ht0 htlt) hpi
  unfold hsNorm
  exact Real.sqrt_le_sqrt (by linarith)

lemma no_strict_entry {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {a : ℝ} (ha0 : 0 ≤ a) (halt : a < Tstar.toReal)
    (hP : eng (u a) * gradSq (u a) < 144 * π ^ 2) : False := by
  have hua : MildSolution 2 1 a u₀ u :=
    hmax.mild a ha0 ((ENNReal.ofReal_lt_iff_lt_toReal ha0 htop).2 halt)
  have haI : a ∈ Icc (0:ℝ) a := ⟨ha0, le_rfl⟩
  have hsa : ∀ r, InHs r (u a) := by
    rcases eq_or_lt_of_le ha0 with h | h
    · intro r
      rw [← h, hua.initial]
      exact hs r
    · intro r
      exact OpenObligations.Torus.Smooth.K6_smoothing 2 1 a (by norm_num) one_pos u₀ u hua r a ⟨h, le_rfl⟩
  obtain ⟨-, hda, hra⟩ := field_facts hs hua hd hr haI
  obtain ⟨v, hv⟩ := global_of_region hsa hda hra hP
  have hL0 : 0 ≤ Tstar.toReal := ENNReal.toReal_nonneg
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn (gradSq_cont hua)
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (gradSq_cont (hv _ hL0))
  refine grad_unbounded hs hd hr hmax htop (max C0 C1) (fun t ht0 htlt => ?_)
  rcases le_total t a with hta | hat
  · exact le_trans ((le_abs_self _).trans (hC0 t ⟨ht0, hta⟩)) (le_max_left _ _)
  have hut : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  have hta0 : 0 ≤ t - a := sub_nonneg.2 hat
  have hrs := OpenObligations.Torus.Restart.mild_restart 2 1 t (by norm_num) u₀ u hut a ⟨ha0, hat⟩
  have heq := OpenObligations.Torus.Restart.K5_uniqueness 2 1 (t - a) (by norm_num) one_pos (u a)
    (fun s => u (a + s)) v hrs (hv _ hta0) (t - a) ⟨hta0, le_rfl⟩
  have e : a + (t - a) = t := by ring
  simp only [e] at heq
  rw [heq]
  have hmem : t - a ∈ Icc (0:ℝ) Tstar.toReal := ⟨hta0, by linarith⟩
  exact le_trans ((le_abs_self _).trans (hC1 _ hmem)) (le_max_right _ _)

theorem product_ge_of_finite {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {t : ℝ} (ht0 : 0 ≤ t) (htlt : t < Tstar.toReal) :
    144 * π ^ 2 ≤ eng (u t) * gradSq (u t) := by
  by_contra h
  exact no_strict_entry hs hd hr hmax htop ht0 htlt (not_le.1 h)

lemma eng_hasDeriv {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u) {r : ℝ}
    (hr' : r ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => eng u₀ - 2 * ∫ τ in (0:ℝ)..s, gradSq (u τ)) (-(2 * gradSq (u r))) r := by
  have hgc := gradSq_cont hu
  have hi : IntervalIntegrable (fun s => gradSq (u s)) volume 0 r :=
    (hgc.mono (Icc_subset_Icc le_rfl hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le
  have hm : StronglyMeasurableAtFilter (fun s => gradSq (u s)) (nhds r) volume :=
    (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr'
  have hc : ContinuousAt (fun s => gradSq (u s)) r := hgc.continuousAt (Icc_mem_nhds hr'.1 hr'.2)
  exact ((intervalIntegral.integral_hasDerivAt_right hi hm hc).const_mul 2).const_sub (eng u₀)

lemma sq_drop {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hP : ∀ r ∈ Icc a b, 144 * π ^ 2 ≤ eng (u r) * gradSq (u r)) :
    eng (u b) ^ 2 ≤ eng (u a) ^ 2 - 576 * π ^ 2 * (b - a) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => eng u₀ - 2 * ∫ τ in (0:ℝ)..s, gradSq (u τ) := ⟨_, rfl⟩
  have hEe : ∀ r ∈ Icc (0:ℝ) T, E r = eng (u r) := fun r hr' => by
    rw [hE]
    exact (energy_at hu hd hr hT hr').symm
  have hsub : Icc a b ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha hb
  have hEc : ContinuousOn E (Icc a b) :=
    ((eng_cont hu hd hr hT).congr (fun r hr' => hEe r hr')).mono hsub
  have hgc : ContinuousOn (fun r => gradSq (u r)) (Icc a b) := (gradSq_cont hu).mono hsub
  have hder : ∀ r ∈ Ioo a b, HasDerivAt (fun r => E r ^ 2) (-(4 * (E r * gradSq (u r)))) r := by
    intro r hr'
    have h := eng_hasDeriv hu (r := r) ⟨lt_of_le_of_lt ha hr'.1, lt_of_lt_of_le hr'.2 hb⟩
    rw [← hE] at h
    refine (h.pow 2).congr_deriv ?_
    push_cast
    ring
  have hint : IntervalIntegrable (fun r => -(4 * (E r * gradSq (u r)))) volume a b :=
    ((continuousOn_const.mul (hEc.mul hgc)).neg).intervalIntegrable_of_Icc hab
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hEc.pow 2) hder hint
  have hmono : (∫ r in a..b, -(4 * (E r * gradSq (u r)))) ≤ ∫ _r in a..b, -(576 * π ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const (fun r hr' => ?_)
    rw [hEe r (hsub hr')]
    have := hP r hr'
    linarith
  rw [key, intervalIntegral.integral_const, smul_eq_mul] at hmono
  simp only [Pi.pow_apply] at hmono
  rw [hEe b (hsub ⟨hab, le_rfl⟩), hEe a (hsub ⟨le_rfl, hab⟩)] at hmono
  linarith

lemma gap_any {f : Field} (h3 : InHs 3 f) : 4 * π ^ 2 * eng f ≤ gradSq f := by
  have h2 : InHs 2 (noMean f) :=
    noMean_inHs (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2:ℝ) ≤ 3) h3)
  have h := E37P16.gap_of_zero_mean h2 (noMean_zero f)
  have e : ∑' k, modeE (noMean f) k * waveSq k = gradSq (noMean f) := tsum_congr fun k => mul_comm _ _
  rw [e, gradSq_noMean] at h
  exact h

lemma exp_drop {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u)
    (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ T) :
    eng (u b) ≤ eng u₀ * Real.exp (-(8 * π ^ 2) * b) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => eng u₀ - 2 * ∫ τ in (0:ℝ)..s, gradSq (u τ) := ⟨_, rfl⟩
  have hEe : ∀ r ∈ Icc (0:ℝ) T, E r = eng (u r) := fun r hr' => by
    rw [hE]
    exact (energy_at hu hd hr hT hr').symm
  have hsub : Icc 0 b ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hb
  have hEc : ContinuousOn E (Icc 0 b) :=
    ((eng_cont hu hd hr hT).congr (fun r hr' => hEe r hr')).mono hsub
  have hgc : ContinuousOn (fun r => gradSq (u r)) (Icc 0 b) := (gradSq_cont hu).mono hsub
  have hxc : ContinuousOn (fun s : ℝ => Real.exp (8 * π ^ 2 * s)) (Icc 0 b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hder : ∀ r ∈ Ioo (0:ℝ) b, HasDerivAt (fun s => E s * Real.exp (8 * π ^ 2 * s))
      (-(2 * gradSq (u r)) * Real.exp (8 * π ^ 2 * r)
        + E r * (Real.exp (8 * π ^ 2 * r) * (8 * π ^ 2))) r := by
    intro r hr'
    have h := eng_hasDeriv hu (r := r) ⟨hr'.1, lt_of_lt_of_le hr'.2 hb⟩
    rw [← hE] at h
    have hx : HasDerivAt (fun s : ℝ => Real.exp (8 * π ^ 2 * s))
        (Real.exp (8 * π ^ 2 * r) * (8 * π ^ 2)) r := by
      simpa using ((hasDerivAt_id r).const_mul (8 * π ^ 2)).exp
    exact h.mul hx
  have hint : IntervalIntegrable (fun r => -(2 * gradSq (u r)) * Real.exp (8 * π ^ 2 * r)
      + E r * (Real.exp (8 * π ^ 2 * r) * (8 * π ^ 2))) volume 0 b :=
    (((continuousOn_const.mul hgc).neg.mul hxc).add
      (hEc.mul (hxc.mul continuousOn_const))).intervalIntegrable_of_Icc hb0
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 (hEc.mul hxc) hder hint
  have hmono : (∫ r in (0:ℝ)..b, (-(2 * gradSq (u r)) * Real.exp (8 * π ^ 2 * r)
      + E r * (Real.exp (8 * π ^ 2 * r) * (8 * π ^ 2)))) ≤ ∫ _r in (0:ℝ)..b, (0:ℝ) := by
    refine intervalIntegral.integral_mono_on hb0 hint intervalIntegrable_const (fun r hr' => ?_)
    have hrI := hsub hr'
    rw [hEe r hrI]
    have hg := gap_any (field_facts hs hu hd hr hrI).1
    have hx := (Real.exp_pos (8 * π ^ 2 * r)).le
    nlinarith [mul_le_mul_of_nonneg_right hg hx]
  rw [key, intervalIntegral.integral_const, smul_zero] at hmono
  simp only [Pi.mul_apply] at hmono
  have h0 : E 0 = eng u₀ := by rw [hE]; simp
  rw [h0, hEe b (hsub ⟨hb0, le_rfl⟩), mul_zero, Real.exp_zero, mul_one] at hmono
  have h1 : eng (u b) * Real.exp (8 * π ^ 2 * b) ≤ eng u₀ := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(8 * π ^ 2) * b)).le
  have e : Real.exp (8 * π ^ 2 * b) * Real.exp (-(8 * π ^ 2) * b) = 1 := by
    rw [← Real.exp_add]
    have : 8 * π ^ 2 * b + -(8 * π ^ 2) * b = 0 := by ring
    rw [this, Real.exp_zero]
  rwa [mul_assoc, e, mul_one] at h2

theorem lifespan_le {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) :
    Tstar.toReal ≤ eng u₀ ^ 2 / (576 * π ^ 2) := by
  by_contra hc
  obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hc)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1.le
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 ht2)
  have h := sq_drop hu hd hr ht0 (a := 0) (b := t) le_rfl ht0 le_rfl
    (fun r hr' => product_ge_of_finite hs hd hr hmax htop hr'.1 (lt_of_le_of_lt hr'.2 ht2))
  rw [hu.initial] at h
  rw [div_lt_iff₀ (by positivity)] at ht1
  linarith [sq_nonneg (eng (u t))]

theorem lifespan_le_log {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {Tstar : ENNReal} {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    (h6 : 6 ≤ eng u₀) :
    Tstar.toReal ≤ (2 * Real.log (eng u₀ / 6) + 1) / (16 * π ^ 2) := by
  by_contra hc
  obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hc)
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlog : 0 ≤ Real.log (eng u₀ / 6) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  obtain ⟨t1, ht1def⟩ : ∃ t1 : ℝ, t1 = Real.log (eng u₀ / 6) / (8 * π ^ 2) := ⟨_, rfl⟩
  have ht10 : 0 ≤ t1 := ht1def ▸ div_nonneg hlog (by positivity)
  have hsum : (2 * Real.log (eng u₀ / 6) + 1) / (16 * π ^ 2) = t1 + 1 / (16 * π ^ 2) := by
    rw [ht1def]
    field_simp
    ring
  rw [hsum] at ht1
  have h16 : (0:ℝ) < 1 / (16 * π ^ 2) := by positivity
  have ht1t : t1 ≤ t := by linarith
  have ht0 : 0 ≤ t := ht10.trans ht1t
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 ht2)
  have he := exp_drop hs hu hd hr ht0 ht10 ht1t
  have hexp : eng u₀ * Real.exp (-(8 * π ^ 2) * t1) = 6 := by
    have : -(8 * π ^ 2) * t1 = -Real.log (eng u₀ / 6) := by
      rw [ht1def]
      field_simp
    have hpos : 0 < eng u₀ := by linarith
    rw [this, Real.exp_neg, Real.exp_log (div_pos hpos (by norm_num))]
    field_simp
  rw [hexp] at he
  have h := sq_drop hu hd hr ht0 (a := t1) (b := t) ht10 ht1t le_rfl
    (fun r hr' => product_ge_of_finite hs hd hr hmax htop (ht10.trans hr'.1) (lt_of_le_of_lt hr'.2 ht2))
  have h36 : eng (u t1) ^ 2 ≤ 36 := by
    have := pow_le_pow_left₀ (eng_nonneg _) he 2
    norm_num at this
    exact this
  have hgt : 36 < 576 * π ^ 2 * (t - t1) := by
    have h1 : 1 / (16 * π ^ 2) < t - t1 := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show (0:ℝ) < 576 * π ^ 2 by positivity)
    have e : 576 * π ^ 2 * (1 / (16 * π ^ 2)) = 36 := by
      field_simp
      ring
    rwa [e] at h2
  linarith [sq_nonneg (eng (u t))]

theorem global_of_survival {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    {T0 : ℝ} {w : ℝ → Field} (hw : MildSolution 2 1 T0 u₀ w)
    (h : eng u₀ ^ 2 / (576 * π ^ 2) ≤ T0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  have hlt : T0 < Tstar.toReal := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (gradSq_cont hw)
    refine grad_unbounded hs hd hr hmax htop C (fun t ht0 htlt => ?_)
    have htT : t ≤ T0 := htlt.le.trans hc
    have hu : MildSolution 2 1 t u₀ u :=
      hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
    have heq := OpenObligations.Torus.Restart.K5_uniqueness 2 1 t (by norm_num) one_pos u₀ u w hu
      (OpenObligations.Torus.Restart.mild_mono hw htT) t ⟨ht0, le_rfl⟩
    rw [heq]
    exact (le_abs_self _).trans (hC t ⟨ht0, htT⟩)
  have := lifespan_le hs hd hr hmax htop
  linarith

end E37P20

#print axioms E37P20.product_ge_of_finite
#print axioms E37P20.lifespan_le
#print axioms E37P20.lifespan_le_log
#print axioms E37P20.global_of_survival
