import E37P14_Closed_v1
import E37P14_Dec_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

theorem four_pi_sq_gradSq_le_lapSq {f : Field} (hf2 : InHs 2 f) :
    4 * π ^ 2 * gradSq f ≤ lapSq f := by
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hf0 : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf1
  have hs := (h1_split hf1 hf0).1
  have hg := hs.hasSum.mul_left (4 * π ^ 2)
  have hLap : HasSum (fun k => waveSq k ^ 2 * modeE f k) (lapSq f) := (lap_split hf2).summable.hasSum
  have hle : ∀ k, 4 * π ^ 2 * (waveSq k * modeE f k) ≤ waveSq k ^ 2 * modeE f k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [waveSq, modeSq]
    · have h1 := p13_four_pi_sq_le_waveSq hk
      have hw := waveSq_nn k
      have hm := modeE_nn f k
      nlinarith [mul_nonneg (mul_nonneg hw hm) (sub_nonneg.2 h1)]
  have h := hasSum_le hle hg hLap
  unfold gradSq
  exact h

theorem gradSq_decay_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (hsmall : (smallK - 1) * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      gradSq u₀ * Real.exp (-(8 * π ^ 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)) * t)) := by
  have hf3 := inHs3_along hs hu
  have hres := gradSq_reserve_small hs hu hd hr hT hsmall
  obtain ⟨hl, -, -⟩ := gradient_balance hT one_pos hu hd hr
  have hx0 : Real.sqrt ((smallK - 1) * gradSq u₀) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hsmall
    rwa [Real.sqrt_one] at h
  have hk : 0 ≤ 1 - Real.sqrt ((smallK - 1) * gradSq u₀) := sub_nonneg.2 hx0
  have hGc : ContinuousOn (fun t => gradSq (u t)) (Icc (0 : ℝ) T) := gradSq_cont hu
  have h2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, r ≤ t →
      gradSq (u t) + 8 * π ^ 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)) * ∫ x in r..t, gradSq (u x)
        ≤ gradSq (u r) := by
    intro r hr' t ht hrt
    have hsub : Set.uIcc r t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hr') (by rw [Set.uIcc_of_le hT]; exact ht)
    have hGi : IntervalIntegrable (fun x => gradSq (u x)) volume r t :=
      (hGc.mono (Icc_subset_Icc hr'.1 ht.2)).intervalIntegrable_of_Icc hrt
    have hHi : IntervalIntegrable (fun x => lapSq (u x)) volume r t := hl.mono_set hsub
    have hmono : (∫ x in r..t, 4 * π ^ 2 * gradSq (u x)) ≤ ∫ x in r..t, lapSq (u x) :=
      intervalIntegral.integral_mono_on hrt (hGi.const_mul _) hHi (fun x hx =>
        four_pi_sq_gradSq_le_lapSq (OpenObligations.Torus.Smooth.inHs_mono (by norm_num)
          (hf3 x ⟨hr'.1.trans hx.1, hx.2.trans ht.2⟩)))
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := hres r hr' t ht hrt
    have h3 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
    nlinarith [h1, h3]
  have hc : 0 ≤ 8 * π ^ 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)) :=
    mul_nonneg (by positivity) hk
  have key := E37P14.decay_of_two_time (f := fun t => gradSq (u t))
    (c := 8 * π ^ 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀))) hT hc hGc h2
  intro t ht
  have h5 : gradSq (u t) ≤
      gradSq (u 0) * Real.exp (-(8 * π ^ 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)) * t)) := key t ht
  rw [hu.initial] at h5
  exact h5

theorem energy_antitone {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → hsNormSq 0 (u t) ≤ hsNormSq 0 (u s) := by
  intro s hs' t ht hst
  obtain ⟨-, hes⟩ := energy_identity hs'.1 one_pos (E37P11.mild_restrict' hs'.2 hu) hd hr
  obtain ⟨-, het⟩ := energy_identity ht.1 one_pos (E37P11.mild_restrict' ht.2 hu) hd hr
  have hGc : ContinuousOn (fun t => gradSq (u t)) (Icc (0 : ℝ) T) := gradSq_cont hu
  have hI : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun z => gradSq (u z)) volume x y :=
    fun x hx y hy => (hGc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hI 0 ⟨le_rfl, hT⟩ s hs') (hI s hs' t ht)
  have hnn : 0 ≤ ∫ x in s..t, gradSq (u x) :=
    intervalIntegral.integral_nonneg hst (fun x _ => gradSq_nn _)
  linarith

theorem energy_decay_to_mean {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T,
      hsNormSq 0 (u t) - modeE u₀ 0 ≤ (hsNormSq 0 u₀ - modeE u₀ 0) * Real.exp (-(8 * π ^ 2 * t)) := by
  have hf3 := inHs3_along hs hu
  have hGc : ContinuousOn (fun t => gradSq (u t)) (Icc (0 : ℝ) T) := gradSq_cont hu
  have hGi : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun z => gradSq (u z)) volume x y :=
    fun x hx y hy => (hGc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hG0T : IntervalIntegrable (fun z => gradSq (u z)) volume 0 T := hGi 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩
  have hprim : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, gradSq (u x)) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hG0T
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rwa [Set.uIcc_of_le hT] at h1
  set f : ℝ → ℝ := fun t => hsNormSq 0 u₀ - modeE u₀ 0 - 2 * ∫ x in (0 : ℝ)..t, gradSq (u x) with hf
  have hfc : ContinuousOn f (Icc 0 T) := continuousOn_const.sub (continuousOn_const.mul hprim)
  have hEq : ∀ t ∈ Icc (0 : ℝ) T, hsNormSq 0 (u t) - modeE u₀ 0 = f t := by
    intro t ht
    obtain ⟨-, hen⟩ := energy_identity ht.1 one_pos (E37P11.mild_restrict' ht.2 hu) hd hr
    show hsNormSq 0 (u t) - modeE u₀ 0 =
      hsNormSq 0 u₀ - modeE u₀ 0 - 2 * ∫ x in (0 : ℝ)..t, gradSq (u x)
    linarith
  have hgap : ∀ t ∈ Icc (0 : ℝ) T, 4 * π ^ 2 * f t ≤ gradSq (u t) := by
    intro t ht
    have h1 : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hf3 t ht)
    have h0 : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h1
    have hg := gradSq_gap h1 h0
    have hb : modeE (u t) 0 = modeE u₀ 0 := by
      unfold modeE
      rw [zero_mode_const hu ht]
    rw [hb] at hg
    rw [← hEq t ht]
    exact hg
  have h2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, r ≤ t →
      f t + 8 * π ^ 2 * ∫ x in r..t, f x ≤ f r := by
    intro r hr' t ht hrt
    have hfi : IntervalIntegrable f volume r t :=
      (hfc.mono (Icc_subset_Icc hr'.1 ht.2)).intervalIntegrable_of_Icc hrt
    have hmono : (∫ x in r..t, 4 * π ^ 2 * f x) ≤ ∫ x in r..t, gradSq (u x) :=
      intervalIntegral.integral_mono_on hrt (hfi.const_mul _) (hGi r hr' t ht)
        (fun x hx => hgap x ⟨hr'.1.trans hx.1, hx.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hGi 0 ⟨le_rfl, hT⟩ r hr') (hGi r hr' t ht)
    have e1 : f t - f r = -(2 * ∫ x in r..t, gradSq (u x)) := by
      simp only [hf]
      linarith
    linarith [e1, hmono]
  have key := E37P14.decay_of_two_time (f := f) (c := 8 * π ^ 2) hT (by positivity) hfc h2
  intro t ht
  have h5 := key t ht
  have e0 : f 0 = hsNormSq 0 u₀ - modeE u₀ 0 := by
    simp only [hf]
    simp
  rw [← hEq t ht, e0] at h5
  exact h5

theorem hsNormSq1_antitone_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (hsmall : (smallK - 1) * gradSq u₀ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → hsNormSq 1 (u t) ≤ hsNormSq 1 (u s) := by
  intro s hs' t ht hst
  have hf3 := inHs3_along hs hu
  have hE := energy_antitone hu hd hr hT s hs' t ht hst
  have hG := gradSq_antitone_small hs hu hd hr hT hsmall s hs' t ht hst
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have e : ∀ τ ∈ Icc (0 : ℝ) T,
      hsNormSq 1 (u τ) = hsNormSq 0 (u τ) + gradSq (u τ) / (4 * π ^ 2) := by
    intro τ hτ
    have h1 : InHs 1 (u τ) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hf3 τ hτ)
    have h0 : InHs 0 (u τ) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h1
    exact (h1_split h1 h0).2
  rw [e t ht, e s hs']
  have h := div_le_div_of_nonneg_right hG hp.le
  linarith

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.four_pi_sq_gradSq_le_lapSq
#print axioms OpenObligations.Torus.Energy.gradSq_decay_small
#print axioms OpenObligations.Torus.Energy.energy_antitone
#print axioms OpenObligations.Torus.Energy.energy_decay_to_mean
#print axioms OpenObligations.Torus.Energy.hsNormSq1_antitone_small
