import E37P12_Quad_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P12

theorem quad_comparison_ae {G D : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc a b)), D t ≤ C * G t ^ 2) :
    ∀ t ∈ Icc a b, G t ≤ G a * Real.exp (2 * C * ∫ s in a..t, G s) := by
  have hc : ContinuousOn (fun s => 2 * C * G s) (Icc a b) := continuousOn_const.mul hGc
  have key := gronwall_int (f := G) (c := fun s => 2 * C * G s) (A := G a) hab hGc hc
    (fun t ht => mul_nonneg (mul_nonneg (by norm_num) hC) (hG0 t ht)) ?_
  · intro t ht
    have h1 := key t ht
    rwa [intervalIntegral.integral_const_mul] at h1
  · intro t ht
    have hat : a ≤ t := ht.1
    have hDt : IntervalIntegrable D volume a t :=
      hD.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab]; exact ht))
    have hG2 : IntervalIntegrable (fun s => C * G s ^ 2) volume a t :=
      ((continuousOn_const.mul (hGc.pow 2)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc hat
    have hae : ∀ᵐ s ∂(volume.restrict (Icc a t)), D s ≤ C * G s ^ 2 :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hsev
    have hmono : (∫ s in a..t, D s) ≤ ∫ s in a..t, C * G s ^ 2 :=
      intervalIntegral.integral_mono_ae_restrict hat hDt hG2 hae
    have e : (∫ s in a..t, 2 * C * G s * G s) = 2 * ∫ s in a..t, C * G s ^ 2 := by
      have : ∀ s, 2 * C * G s * G s = 2 * (C * G s ^ 2) := fun s => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul]
    beta_reduce
    rw [e]
    have := hinc t ht
    linarith

end E37P12

namespace OpenObligations.Torus.Energy

noncomputable section

theorem gradSq_hasDerivAt_ae {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u)
    (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) T →
      HasDerivAt (fun s => gradSq (u s)) (2 * (stretching (u t) - lapSq (u t))) t := by
  have hD := E37P11.D_intervalIntegrable hu hd hr hT
  filter_upwards [hD.ae_hasDerivAt_integral] with x hx hxI
  have hxu : x ∈ Set.uIcc (0 : ℝ) T := by rw [Set.uIcc_of_le hT]; exact Ioo_subset_Icc_self hxI
  have h1 := ((hx hxu 0 Set.left_mem_uIcc).const_mul 2).const_add (gradSq (u 0))
  refine h1.congr_of_eventuallyEq ?_
  refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxI.1 hxI.2) (fun y hy => ?_)
  have := E37P11.gradSq_increment hu hd hr (le_refl 0) hy.1.le hy.2.le
  show gradSq (u y) = gradSq (u 0) + 2 * ∫ s in (0 : ℝ)..y, (stretching (u s) - lapSq (u s))
  linarith

def QuadraticSeverityAE : Prop :=
  ∃ c : ℝ → ℝ, Monotone c ∧ (∀ a, 0 ≤ c a) ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        stretching (u t) - lapSq (u t) ≤ c (hsNorm 1 u₀) * gradSq (u t) ^ 2

theorem severity_imp_severityAE : QuadraticSeverity → QuadraticSeverityAE := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨c, hcm, hc0, fun u₀ hs hd hr T hT hT1 u hu => ?_⟩
  exact (ae_restrict_iff' measurableSet_Icc).2
    (Filter.Eventually.of_forall (hq u₀ hs hd hr T hT hT1 u hu))

theorem quadraticGrowth_imp_severityAE : QuadraticGrowth → QuadraticSeverityAE := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => c a / 2, fun a b hab => ?_, fun a => div_nonneg (hc0 a) (by norm_num), ?_⟩
  · have := hcm hab
    linarith
  · intro u₀ hs hd hr T hT hT1 u hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hder := gradSq_hasDerivAt_ae hu hd hr hT.le
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
    have hTn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ T := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hder, h0, hTn] with t ht h0t hTt htI
    have htIoo : t ∈ Ioo (0 : ℝ) T := ⟨lt_of_le_of_ne htI.1 (Ne.symm h0t), lt_of_le_of_ne htI.2 hTt⟩
    have hd1 := ht htIoo
    have hle := (hq' t htIoo).2
    rw [hd1.deriv] at hle
    show stretching (u t) - lapSq (u t) ≤ c (hsNorm 1 u₀) / 2 * gradSq (u t) ^ 2
    linarith

theorem gradSq_quadratic_comparison_ae {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      gradSq (u t) ≤ gradSq (u 0) * Real.exp (2 * C * ∫ s in (0 : ℝ)..t, gradSq (u s)) :=
  E37P12.quad_comparison_ae (G := fun t => gradSq (u t)) (D := fun s => stretching (u s) - lapSq (u s))
    hT hC (gradSq_cont hu) (fun t _ => gradSq_nn _) (E37P11.D_intervalIntegrable hu hd hr hT)
    (fun t ht => E37P11.gradSq_increment hu hd hr (le_refl 0) ht.1 ht.2) hsev

theorem shortBound_of_severityAE : QuadraticSeverityAE → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)), ?_, ?_⟩
  · intro a b hab
    apply Real.sqrt_le_sqrt
    have h1 : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
    have h2 : c a * max a 0 ^ 2 ≤ c b * max b 0 ^ 2 := mul_le_mul (hcm hab) h1 (by positivity) (hc0 b)
    have h3 : Real.exp (c a * max a 0 ^ 2) ≤ Real.exp (c b * max b 0 ^ 2) := Real.exp_le_exp.2 h2
    have h4 := mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
    linarith
  · intro u₀ hs hd hr T hT hT1 u hu
    obtain ⟨hL, hR, hE, hET, -, hIle⟩ := shortBound_data hs hd hr hT.le hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hmain := gradSq_quadratic_comparison_ae hu hd hr hT.le (hc0 (hsNorm 1 u₀)) hq' T ⟨hT.le, le_rfl⟩
    rw [hu.initial] at hmain
    have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
    have hnn : 0 ≤ hsNorm 1 u₀ := by rw [hR]; exact Real.sqrt_nonneg _
    have hA2 : hsNorm 1 u₀ ^ 2 = hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2) := by
      rw [hR, Real.sq_sqrt (add_nonneg (hsNormSq_nn 0 u₀) (div_nonneg (gradSq_nn u₀) hp.le))]
    have hG0nn : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn u₀) hp.le
    have hE0le : hsNormSq 0 u₀ ≤ hsNorm 1 u₀ ^ 2 := by linarith
    have hG0le : gradSq u₀ / (4 * π ^ 2) ≤ hsNorm 1 u₀ ^ 2 := by
      have := hsNormSq_nn 0 u₀
      linarith
    have hexp : Real.exp (2 * c (hsNorm 1 u₀) * ∫ s in (0 : ℝ)..T, gradSq (u s)) ≤
        Real.exp (c (hsNorm 1 u₀) * hsNorm 1 u₀ ^ 2) := by
      apply Real.exp_le_exp.2
      have h1 := mul_le_mul_of_nonneg_left hE0le (hc0 (hsNorm 1 u₀))
      have h2 := mul_le_mul_of_nonneg_left hIle (hc0 (hsNorm 1 u₀))
      linarith
    have h1 : gradSq (u T) / (4 * π ^ 2) ≤
        (gradSq u₀ / (4 * π ^ 2)) * Real.exp (2 * c (hsNorm 1 u₀) * ∫ s in (0 : ℝ)..T, gradSq (u s)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmain hp.le
    have h2 := mul_le_mul hG0le hexp (Real.exp_pos _).le (sq_nonneg _)
    show hsNorm 1 (u T) ≤ Real.sqrt (max (hsNorm 1 u₀) 0 ^ 2 + max (hsNorm 1 u₀) 0 ^ 2 *
      Real.exp (c (hsNorm 1 u₀) * max (hsNorm 1 u₀) 0 ^ 2))
    rw [max_eq_left hnn, hL]
    apply Real.sqrt_le_sqrt
    linarith

theorem shortBound_of_quadratic' : QuadraticGrowth → OpenObligations.Torus.Tao.ShortBound :=
  fun h => shortBound_of_severityAE (quadraticGrowth_imp_severityAE h)

end

end OpenObligations.Torus.Energy

#print axioms E37P12.quad_comparison_ae
#print axioms OpenObligations.Torus.Energy.gradSq_hasDerivAt_ae
#print axioms OpenObligations.Torus.Energy.severity_imp_severityAE
#print axioms OpenObligations.Torus.Energy.quadraticGrowth_imp_severityAE
#print axioms OpenObligations.Torus.Energy.gradSq_quadratic_comparison_ae
#print axioms OpenObligations.Torus.Energy.shortBound_of_severityAE
#print axioms OpenObligations.Torus.Energy.shortBound_of_quadratic'
