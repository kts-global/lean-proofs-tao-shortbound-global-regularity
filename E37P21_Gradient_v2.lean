import E37P29_Preserve_v2
import E37P21_Energy_v3
import E37P21_Spectral_v2

set_option autoImplicit false

open MeasureTheory Set Metric
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.Scaling
open Clay.NavierStokes (dx NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open scoped BigOperators Real

namespace E37P21

lemma summable_coeff_norm {f : Field} (hf : InHs 2 f) (a : Fin 3) : Summable (fun k : Mode => ‖f k a‖) := by
  have hA : Summable (fun k : Mode => weight 2 k ^ 2 * ‖f k a‖ ^ 2) := hf a
  have hB : Summable (fun k : Mode => ∏ j : Fin 3, (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ)) :=
    E34P6K10.summable_pi_prod 3 (fun z : ℤ => (1 + (z:ℝ) ^ 2) ^ (-(2/3) : ℝ))
      (fun z => Real.rpow_nonneg (by positivity) _) summable_int_two_thirds
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hB.add hA)
  set m : ℝ := 1 + modeSq k with hm
  have hm1 : 1 ≤ m := by have := modeSq_nonneg' k; linarith
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
  have hw : weight 2 k ^ 2 = m ^ 2 := by
    rw [weight_sq_one_add, ← hm]; exact Real.rpow_natCast _ 2
  have hkj : ∀ j : Fin 3, 1 + (((k j : ℤ) : ℝ)) ^ 2 ≤ m := fun j => by
    rw [hm]
    unfold modeSq
    have := Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
    linarith
  have hprod : (m ^ 2)⁻¹ ≤ ∏ j : Fin 3, (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ) := by
    have h1 : ∀ j : Fin 3, m ^ (-(2/3) : ℝ) ≤ (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ) := fun j =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (hkj j) (by norm_num)
    have h0 : 0 ≤ m ^ (-(2/3) : ℝ) := Real.rpow_nonneg hm0.le _
    have h2 : (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ))
        ≤ ∏ j : Fin 3, (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ) := by
      rw [Fin.prod_univ_three]
      exact mul_le_mul (mul_le_mul (h1 0) (h1 1) h0 (h0.trans (h1 0))) (h1 2) h0
        (mul_nonneg (h0.trans (h1 0)) (h0.trans (h1 1)))
    have e : (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ)) = (m ^ 2)⁻¹ := by
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0, ← Real.rpow_natCast m 2, ← Real.rpow_neg hm0.le]
      norm_num
    rwa [e] at h2
  have h3 : ‖f k a‖ ≤ (m ^ 2)⁻¹ + m ^ 2 * ‖f k a‖ ^ 2 := by
    have hm2 : (0:ℝ) < m ^ 2 := pow_pos hm0 2
    have key : ‖f k a‖ * m ^ 2 ≤ 1 + (m ^ 2 * ‖f k a‖) ^ 2 := by
      nlinarith [sq_nonneg (m ^ 2 * ‖f k a‖ - 1), norm_nonneg (f k a), hm2]
    have e : (m ^ 2)⁻¹ + m ^ 2 * ‖f k a‖ ^ 2 = (1 + (m ^ 2 * ‖f k a‖) ^ 2) / m ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ hm2]
    exact key
  rw [hw]
  linarith

lemma coeff_synth_shift {f : Field} (hr : IsRealField f) (hs : ∀ a, Summable (fun k : Mode => ‖f k a‖))
    (b m : E3) (k : Mode) (hk : k ≠ 0) (a : Fin 3) :
    coeff (fun x => synth f (x - b) + m) k a = E34P4.ch k b * f k a := by
  have hfin := cube_finite
  have hch : ∀ (j : Mode) (x : E3), Complex.exp (2 * π * Complex.I * ∑ i, (j i : ℂ) * (x i : ℂ))
      = E34P4.ch (-j) x := by
    intro j x
    unfold E34P4.ch
    congr 1
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  have hsplit : ∀ (j : Mode) (x : E3), E34P4.ch (-j) (x - b) * E34P4.ch k x
      = E34P4.ch j b * E34P4.ch (k - j) x := by
    intro j x
    unfold E34P4.ch
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_neg, Int.cast_sub, PiLp.sub_apply,
      Complex.ofReal_sub, Fin.sum_univ_three]
    ring
  have hstar : ∀ (j : Mode) (y : E3), star (E34P4.ch (-j) y) = E34P4.ch j y := by
    intro j y
    unfold E34P4.ch
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [Pi.neg_apply, Int.cast_neg, map_neg, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
      map_intCast, map_ofNat, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  have hsum : ∀ y : E3, Summable (fun j : Mode => f j a * E34P4.ch (-j) y) := by
    intro y
    refine Summable.of_norm ?_
    refine (hs a).congr fun j => ?_
    rw [norm_mul, E34P4.norm_ch, mul_one]
  have hreal : ∀ y : E3, ((synth f y a : ℝ) : ℂ) = ∑' j : Mode, f j a * E34P4.ch (-j) y := by
    intro y
    set S := ∑' j : Mode, f j a * E34P4.ch (-j) y with hS
    have h1 : synth f y a = S.re := by
      show (∑' j : Mode, f j a * Complex.exp (2 * π * Complex.I * ∑ i, (j i : ℂ) * (y i : ℂ))).re = S.re
      simp_rw [hch]
      rw [hS]
    have h2 : star S = S := by
      rw [hS, tsum_star]
      have e : (fun j : Mode => star (f j a * E34P4.ch (-j) y))
          = (fun j : Mode => f j a * E34P4.ch (-j) y) ∘ (Equiv.neg Mode) := by
        funext j
        show star (f j a * E34P4.ch (-j) y) = f (-j) a * E34P4.ch (-(-j)) y
        rw [star_mul', hstar, neg_neg, hr j a]
      rw [e]
      exact (Equiv.neg Mode).tsum_eq (fun j : Mode => f j a * E34P4.ch (-j) y)
    rw [h1]
    exact Complex.conj_eq_iff_re.1 h2
  have hint : ∀ n : Mode, n ≠ 0 → ∫ x in E34P4.cube, E34P4.ch n x = 0 := fun n hn =>
    E34P4.integral_char_cube n hn
  have hci : ∀ n : Mode, Integrable (E34P4.ch n) (volume.restrict E34P4.cube) := fun n =>
    Integrable.of_bound (E34P4.continuous_ch n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (E34P4.norm_ch n x).le)
  have hmain : ∫ x in E34P4.cube, ((synth f (x - b) a : ℝ) : ℂ) * E34P4.ch k x = E34P4.ch k b * f k a := by
    have e : ∀ x, ((synth f (x - b) a : ℝ) : ℂ) * E34P4.ch k x
        = ∑' j : Mode, (f j a * E34P4.ch j b) * E34P4.ch (k - j) x := by
      intro x
      rw [hreal, ← tsum_mul_right]
      refine tsum_congr fun j => ?_
      rw [mul_assoc, hsplit, mul_assoc]
    simp_rw [e]
    rw [← integral_tsum_of_summable_integral_norm]
    · rw [tsum_eq_single k]
      · rw [integral_const_mul, sub_self]
        have h0 : ∀ x : E3, E34P4.ch 0 x = 1 := fun x => by simp [E34P4.ch]
        simp_rw [h0]
        rw [setIntegral_const, measureReal_def, E34P4.cube_vol]
        simp [mul_comm]
      · intro j hj
        rw [integral_const_mul, hint _ (sub_ne_zero.2 (Ne.symm hj)), mul_zero]
    · intro j
      exact (hci _).const_mul _
    · refine (hs a).congr fun j => ?_
      have h1 : ∀ x, ‖(f j a * E34P4.ch j b) * E34P4.ch (k - j) x‖ = ‖f j a‖ := fun x => by
        rw [norm_mul, norm_mul, E34P4.norm_ch, E34P4.norm_ch, mul_one, mul_one]
      simp_rw [h1]
      rw [setIntegral_const, measureReal_def, E34P4.cube_vol]
      simp
  unfold coeff
  change ∫ x in E34P4.cube, (((synth f (x - b) + m) a : ℝ) : ℂ) * E34P4.ch k x = E34P4.ch k b * f k a
  have e2 : ∀ x, (((synth f (x - b) + m) a : ℝ) : ℂ) * E34P4.ch k x
      = ((synth f (x - b) a : ℝ) : ℂ) * E34P4.ch k x + ((m a : ℝ) : ℂ) * E34P4.ch k x := by
    intro x
    rw [PiLp.add_apply, Complex.ofReal_add, add_mul]
  have hI1 : Integrable (fun x => ((synth f (x - b) a : ℝ) : ℂ) * E34P4.ch k x)
      (volume.restrict E34P4.cube) := by
    have hcont : Continuous (fun x => ((synth f (x - b) a : ℝ) : ℂ)) := by
      have h1 : Continuous (fun y : E3 => ∑' j : Mode, f j a * E34P4.ch (-j) y) :=
        continuous_tsum (fun j => continuous_const.mul (E34P4.continuous_ch (-j))) (hs a)
          (fun j y => by rw [norm_mul, E34P4.norm_ch, mul_one])
      have h2 := h1.comp (continuous_id.sub (continuous_const (y := b)))
      refine h2.congr fun x => ?_
      exact (hreal (x - b)).symm
    exact cube_integrable _ (hcont.mul (E34P4.continuous_ch k))
  simp_rw [e2]
  rw [integral_add hI1 ((hci k).const_mul _), integral_const_mul, hint k hk, mul_zero, add_zero]
  exact hmain

theorem torus_gradient {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (c : E3 → E3)
    (h1 : SmoothDivFree c) (h2 : Clay.NavierStokes.PeriodicDatum c)
    (hsmall : physE c * physG c ≤ θ ^ 4 * (144 * π ^ 2) * ν ^ 4) :
    ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
      NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u c ∧
      Clay.NavierStokes.PeriodicField u ∧ Clay.NavierStokes.PeriodicField p ∧ SmoothHalf u ∧ SmoothHalf p ∧
      ∀ t : ℝ, 0 ≤ t → physG (u t) ≤ physG c * Real.exp (3 * (physE c * physG c) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) := by
  have e1 := E34P6.child_1_of_K10 E34P6.K10_proved c h1 h2
  have e2 := E34P6.child_2_of_K10 E34P6.K10_proved c h1 h2
  have e4 := E34P6.child_4_of_K10 E34P6.K10_proved c h1 h2
  obtain ⟨s1, s2, _, s4⟩ := (E34P4.shifted_hypotheses_iff c).mpr ⟨e1, e2, e4⟩
  set u₀ := coeff (E34P4.shiftMean c) with hu0
  have hE : E37P20.eng u₀ = physE c := eng_coeff h1 h2
  have hG : gradSq u₀ = physG c := gradSq_coeff h1 h2
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hd0 : DivFree (fscale ν⁻¹ u₀) := fun k => by
    have : (∑ i, (k i : ℂ) * (fscale ν⁻¹ u₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u₀ k i := by
      unfold fscale
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, s2 k, mul_zero]
  have hr0 : IsRealField (fscale ν⁻¹ u₀) := fun k i => by
    show (ν⁻¹ : ℝ) * u₀ (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u₀ k i)
    rw [s4 k i]
    simp [star_mul']
  have hprod : E37P20.eng (fscale ν⁻¹ u₀) * gradSq (fscale ν⁻¹ u₀) = (physE c * physG c) / ν ^ 4 := by
    rw [E37P20.eng_fscale, E37P20.gradSq_fscale, hE, hG]
    have hne : ν ≠ 0 := hν.ne'
    field_simp
  have h0 : E37P20.eng (fscale ν⁻¹ u₀) * gradSq (fscale ν⁻¹ u₀) ≤ θ ^ 4 * (144 * π ^ 2) := by
    rw [hprod, div_le_iff₀ (pow_pos hν 4)]
    exact hsmall
  have h0' : E37P20.eng (fscale ν⁻¹ u₀) * gradSq (fscale ν⁻¹ u₀) ≤ 144 * π ^ 2 := by
    refine h0.trans ?_
    have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ hθ1.le
    nlinarith [sq_nonneg π]
  have hsz : ∀ r, InHs r (fscale ν⁻¹ u₀) := fun r => inHs_fscale r _ _ (s1 r)
  obtain ⟨w1, hw1⟩ := E37P20.global_of_closed_region hsz hd0 hr0 h0'
  set w : ℝ → Field := fun t => fscale ν (w1 (ν * t)) with hwdef
  have back : fscale ν (fscale ν⁻¹ u₀) = u₀ := by
    funext k a
    simp only [fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  have hw : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ w := by
    intro T hT
    have := mild_scale_up 2 ν T hν hT (fscale ν⁻¹ u₀) w1 (hw1 (ν * T) (mul_nonneg hν.le hT))
    rwa [back] at this
  have hgrad : ∀ t : ℝ, 0 ≤ t → gradSq (w t)
      ≤ physG c * Real.exp (3 * (physE c * physG c) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) := by
    intro t ht
    have hT : 0 ≤ ν * t := mul_nonneg hν.le ht
    have h := E37P20.gradSq_bound_strict hsz (hw1 (ν * t) hT) hd0 hr0 hT hθ hθ1 h0 (ν * t) ⟨hT, le_rfl⟩
    have e1' : gradSq (w t) = ν ^ 2 * gradSq (w1 (ν * t)) := E37P20.gradSq_fscale _ _
    have e2' : gradSq (fscale ν⁻¹ u₀) = (ν⁻¹) ^ 2 * physG c := by rw [E37P20.gradSq_fscale, hG]
    have e3' : 3 * (E37P20.eng (fscale ν⁻¹ u₀) * gradSq (fscale ν⁻¹ u₀)) / (512 * π ^ 2 * (1 - θ))
        = 3 * (physE c * physG c) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)) := by
      rw [hprod]
      have hne : ν ≠ 0 := hν.ne'
      have hne1 : (1 - θ) ≠ 0 := by linarith
      field_simp
    rw [e3', e2'] at h
    rw [e1']
    refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg ν)) (le_of_eq ?_)
    have hne : ν ≠ 0 := hν.ne'
    field_simp
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  obtain ⟨hall, hdf, hreal, hsyn⟩ := E34P6.K10_proved _ hcmp
  obtain ⟨p, hp⟩ := E35P4H.K12_proved ν hν _ hall hdf hreal w hw
  rw [hsyn] at hp
  have hk := E34P5K11.K11 ν c (E34P4.meanOf c) (fun x t => synth (w t) x) p hp
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := E34P5C0.cmp_to_clay ν c _ _ hk
  set m := E34P4.meanOf c with hm
  set u : ℝ → E3 → E3 := fun t x => synth (w t) (x - t • m) + m with hu
  have hdivu : Clay.NavierStokes.DivFree u := hdiv
  have hsu : SmoothHalf u := hsv
  have hpu : Clay.NavierStokes.PeriodicField u := hpv
  refine ⟨u, _, hns, hdivu, hinit, hpu, hpp, hsu, hsp, fun t ht => ?_⟩
  have ht1 : SmoothDivFree (u t) := ⟨slice_x hsu ht, hdivu t ht⟩
  have ht2 : Clay.NavierStokes.PeriodicDatum (u t) := fun j x => hpu t ht j x
  rw [← gradSq_coeff ht1 ht2]
  refine le_trans (le_of_eq ?_) (hgrad t ht)
  unfold gradSq
  refine tsum_congr fun k => ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp [waveSq, modeSq]
  have hmild := hw t ht
  have hwr : IsRealField (w t) :=
    Jacobs.Geometry.Preserve.real_preserved 2 ν t u₀ w (by norm_num) hν hmild s4 t ⟨ht, le_rfl⟩
  have hws : ∀ a, Summable (fun n : Mode => ‖w t n a‖) := fun a =>
    summable_coeff_norm (hmild.inHs t ⟨ht, le_rfl⟩) a
  congr 1
  unfold modeE
  refine Finset.sum_congr rfl fun a _ => ?_
  have e3 : coeff (E34P4.shiftMean (u t)) k a = E34P4.ch k (t • m) * w t k a := by
    rw [E34P4.coeff_shiftMean_ne (u t) k hk0 a]
    exact coeff_synth_shift hwr hws (t • m) m k hk0 a
  rw [e3, norm_mul, E34P4.norm_ch, one_mul]

lemma scaled_solution {L ν : ℝ} (hL : 0 < L) (c : E3 → E3) (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ)
    (hns : NSEq ν u p zeroForce) (hdiv : Clay.NavierStokes.DivFree u)
    (hinit : Initial u (fun x => L • c (L • x))) (hpu : Clay.NavierStokes.PeriodicField u)
    (hpp : Clay.NavierStokes.PeriodicField p) (hsu : SmoothHalf u) (hsp : SmoothHalf p) :
    let v : ℝ → E3 → E3 := fun t x => L⁻¹ • u (L⁻¹ ^ 2 * t) (L⁻¹ • x)
    let q : ℝ → E3 → ℝ := fun t x => (L⁻¹ ^ 2) • p (L⁻¹ ^ 2 * t) (L⁻¹ • x)
    NSEq ν v q zeroForce ∧ Clay.NavierStokes.DivFree v ∧ Initial v c ∧
      (∀ t : ℝ, 0 ≤ t → PerL L (v t)) ∧ (∀ t : ℝ, 0 ≤ t → PerL L (q t)) ∧ SmoothHalf v ∧ SmoothHalf q := by
  intro v q
  set a : ℝ := L⁻¹ with ha
  have haL : a * L = 1 := inv_mul_cancel₀ hL.ne'
  have hLa : L * a = 1 := mul_inv_cancel₀ hL.ne'
  have ha2 : (0:ℝ) ≤ a ^ 2 := sq_nonneg a
  have hmaps : MapsTo (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) Clay.NavierStokes.halfSpace
      Clay.NavierStokes.halfSpace := fun z hz => mul_nonneg ha2 hz
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have hT : 0 ≤ a ^ 2 * t := mul_nonneg ha2 ht
    have hus := slice_x hsu hT
    have hps := slice_x hsp hT
    have hm : HasDerivWithinAt (fun s : ℝ => a ^ 2 * s) (a ^ 2) (Ici 0) t := by
      simpa using ((hasDerivWithinAt_id t (Ici (0:ℝ))).const_mul (a ^ 2))
    have hmp : MapsTo (fun s : ℝ => a ^ 2 * s) (Ici 0) (Ici 0) := fun s hs => mul_nonneg ha2 hs
    have h1 := (slice_t hsu (a • x) hT).scomp t hm hmp
    have h2 := (h1.const_smul a).derivWithin ((uniqueDiffOn_Ici (0:ℝ)) t ht)
    have h3 : derivWithin (fun s => a • u (a ^ 2 * s) (a • x)) (Ici 0) t
        = (a ^ 3) • derivWithin (fun s => u s (a • x)) (Ici 0) (a ^ 2 * t) := by
      refine h2.trans ?_
      rw [smul_smul]
      congr 1
      ring
    have e1 := advect_scale (u (a ^ 2 * t)) (smooth_diff hus) a x
    have e2 := lap_scale (u (a ^ 2 * t)) hus a x
    have e3 := grad_scale (p (a ^ 2 * t)) (smooth_diff hps) a x
    have h0 := hns (a ^ 2 * t) hT (a • x)
    simp only [Clay.NavierStokes.zeroForce, add_zero] at h0 ⊢
    show derivWithin (fun s => a • u (a ^ 2 * s) (a • x)) (Ici 0) t
        + Clay.NavierStokes.advect (fun y => a • u (a ^ 2 * t) (a • y)) x
      = ν • Clay.NavierStokes.lap (fun y => a • u (a ^ 2 * t) (a • y)) x
        - Clay.NavierStokes.grad (fun y => (a ^ 2) • p (a ^ 2 * t) (a • y)) x
    rw [h3, e1, e2, e3, ← smul_add, h0, smul_sub, smul_comm]
  · intro t ht x
    have hT : 0 ≤ a ^ 2 * t := mul_nonneg ha2 ht
    show Clay.NavierStokes.div (fun y => a • u (a ^ 2 * t) (a • y)) x = 0
    rw [div_scale _ (smooth_diff (slice_x hsu hT)), hdiv _ hT, mul_zero]
  · intro x
    show a • u (a ^ 2 * 0) (a • x) = c x
    rw [mul_zero, hinit (a • x), smul_smul, haL, one_smul, smul_smul, hLa, one_smul]
  · intro t ht j x
    show a • u (a ^ 2 * t) (a • (x + L • Clay.NavierStokes.e j)) = a • u (a ^ 2 * t) (a • x)
    rw [smul_add, smul_smul, haL, one_smul, hpu _ (mul_nonneg ha2 ht)]
  · intro t ht j x
    show (a ^ 2) • p (a ^ 2 * t) (a • (x + L • Clay.NavierStokes.e j)) = (a ^ 2) • p (a ^ 2 * t) (a • x)
    rw [smul_add, smul_smul, haL, one_smul, hpp _ (mul_nonneg ha2 ht)]
  · exact (ContDiffOn.comp (g := fun z : ℝ × E3 => u z.1 z.2) hsu hlin.contDiffOn hmaps).const_smul a
  · exact (ContDiffOn.comp (g := fun z : ℝ × E3 => p z.1 z.2) hsp hlin.contDiffOn hmaps).const_smul (a ^ 2)

lemma unit_quantities {L : ℝ} (hL : 0 < L) (c : E3 → E3) (h1 : SmoothDivFree c) (h2 : PerL L c) :
    SmoothDivFree (fun x => L • c (L • x)) ∧ Clay.NavierStokes.PeriodicDatum (fun x => L • c (L • x)) ∧
    physE (fun x => L • c (L • x)) = L⁻¹ * physEL L c ∧ physG (fun x => L • c (L • x)) = L * physGL L c := by
  set c1 : E3 → E3 := fun x => L • c (L • x) with hc1
  have hsm : ContDiff ℝ (⊤ : ℕ∞) c := h1.1
  have h1' : SmoothDivFree c1 := by
    refine ⟨(hsm.comp (contDiff_id.const_smul L)).const_smul L, fun x => ?_⟩
    rw [hc1, div_scale c (smooth_diff hsm), h1.2, mul_zero]
  have h2' : Clay.NavierStokes.PeriodicDatum c1 := by
    intro j x
    show L • c (L • (x + Clay.NavierStokes.e j)) = L • c (L • x)
    rw [smul_add, h2 j]
  have hmean : E34P4.meanOf c1 = L • meanL L c := by
    rw [meanOf_eq h1'.1.continuous]
    unfold meanL
    rw [hc1, integral_smul, cube_scale_integral hL c]
  refine ⟨h1', h2', ?_, ?_⟩
  · unfold physE physEL
    rw [hmean]
    have e : ∀ x, ‖c1 x - L • meanL L c‖ ^ 2 = L ^ 2 * (fun y => ‖c y - meanL L c‖ ^ 2) (L • x) := by
      intro x
      show ‖L • c (L • x) - L • meanL L c‖ ^ 2 = L ^ 2 * ‖c (L • x) - meanL L c‖ ^ 2
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    rw [integral_const_mul, cube_scale_integral hL (fun y => ‖c y - meanL L c‖ ^ 2), smul_eq_mul]
    have hne := hL.ne'
    field_simp
  · unfold physG physGL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ x, ‖dx c1 j x‖ ^ 2 = L ^ 4 * (fun y => ‖dx c j y‖ ^ 2) (L • x) := by
      intro x
      rw [hc1, dx_scale c (smooth_diff hsm), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      show (L * L) ^ 2 * ‖dx c j (L • x)‖ ^ 2 = L ^ 4 * ‖dx c j (L • x)‖ ^ 2
      ring
    simp_rw [e]
    rw [integral_const_mul, cube_scale_integral hL (fun y => ‖dx c j y‖ ^ 2), smul_eq_mul]
    have hne := hL.ne'
    field_simp

theorem uniform_gradient {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E3 → E3)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : energyR3 c0 * gradR3 c0 ≤ θ ^ 4 * (144 * π ^ 2) * ν ^ 4) {L : ℝ} (hL : 2 * R < L) :
    ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
      NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧
      (∀ t : ℝ, 0 ≤ t → PerL L (u t)) ∧ (∀ t : ℝ, 0 ≤ t → PerL L (p t)) ∧ SmoothHalf u ∧ SmoothHalf p ∧
      (∀ x ∈ cubeL L, u 0 x = c0 (x - centre L)) ∧
      ∀ t : ℝ, 0 ≤ t →
        eL L (u t) + 2 * ν * (∫ s in (0:ℝ)..t, dL L (u s)) ≤ energyR3 c0 ∧
        dL L (u t) ≤ gradR3 c0 * Real.exp (3 * (energyR3 c0 * gradR3 c0) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hsm, hper, hE, hG⟩ := centred_facts hL hR hsupp h
  set c := periodise L (fun z => c0 (z - centre L)) with hc
  obtain ⟨u1, u2, uE, uG⟩ := unit_quantities hL0 c hsm hper
  have hG0 : 0 ≤ gradR3 c0 := Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have hE0 : 0 ≤ energyR3 c0 := integral_nonneg fun x => sq_nonneg _
  have hEle : physEL L c ≤ energyR3 c0 := le_trans (var_le hL0 c hsm.1.continuous) (le_of_eq hE)
  have hprod : physE (fun x => L • c (L • x)) * physG (fun x => L • c (L • x))
      ≤ energyR3 c0 * gradR3 c0 := by
    rw [uE, uG]
    have e : L⁻¹ * physEL L c * (L * physGL L c) = physEL L c * physGL L c := by
      have hne := hL0.ne'
      field_simp
    rw [e, hG]
    exact mul_le_mul_of_nonneg_right hEle hG0
  obtain ⟨w, q, hns, hdiv, hinit, hpv, hpp, hsv, hsp, hgr⟩ :=
    torus_gradient hν hθ hθ1 _ u1 u2 (hprod.trans hsmall)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := scaled_solution hL0 c w q hns hdiv hinit hpv hpp hsv hsp
  refine ⟨_, _, n1, n2, n4, n5, n6, n7, fun x hx => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine (n3 x).trans ?_
    exact (periodise_eq_near hL hR hsupp hx).self_of_nhds
  · rw [energy_equality hL0 _ _ n1 n2 n4 n5 n6 n7 ht]
    unfold eL
    rw [show (fun x => ‖L⁻¹ • w (L⁻¹ ^ 2 * 0) (L⁻¹ • x)‖ ^ 2) = fun x => ‖c x‖ ^ 2 from
      funext fun x => by rw [show L⁻¹ • w (L⁻¹ ^ 2 * 0) (L⁻¹ • x) = c x from n3 x], hE]
  · set s := L⁻¹ ^ 2 * t with hs
    have hs0 : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
    have hws : ContDiff ℝ (⊤ : ℕ∞) (w s) := slice_x hsv hs0
    have hd : dL L (fun x => L⁻¹ • w s (L⁻¹ • x)) = L⁻¹ * physG (w s) := by
      unfold dL physG
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : ∀ x, ‖dx (fun y => L⁻¹ • w s (L⁻¹ • y)) j x‖ ^ 2
          = (L⁻¹) ^ 4 * (fun y => ‖dx (w s) j (L⁻¹ • y)‖ ^ 2) x := by
        intro x
        rw [dx_scale (w s) (smooth_diff hws), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        show (L⁻¹ * L⁻¹) ^ 2 * ‖dx (w s) j (L⁻¹ • x)‖ ^ 2 = (L⁻¹) ^ 4 * ‖dx (w s) j (L⁻¹ • x)‖ ^ 2
        ring
      simp_rw [e]
      have hcs := cube_scale_integral hL0 (fun y => ‖dx (w s) j (L⁻¹ • y)‖ ^ 2)
      simp only [smul_smul, inv_mul_cancel₀ hL0.ne', one_smul, smul_eq_mul] at hcs
      have hback : ∫ y in cubeL L, ‖dx (w s) j (L⁻¹ • y)‖ ^ 2 = L ^ 3 * ∫ x in E34P4.cube, ‖dx (w s) j x‖ ^ 2 := by
        rw [hcs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hL0.ne'), one_mul]
      rw [integral_const_mul, hback]
      have hne := hL0.ne'
      field_simp
    show dL L (fun x => L⁻¹ • w s (L⁻¹ • x)) ≤ _
    rw [hd]
    have h1 := hgr s hs0
    rw [uG, hG] at h1
    have h2 : Real.exp (3 * (physE (fun x => L • c (L • x)) * (L * gradR3 c0))
          / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))
        ≤ Real.exp (3 * (energyR3 c0 * gradR3 c0) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) := by
      have h1θ : 0 < 1 - θ := by linarith
      have hp := hprod
      rw [uG, hG] at hp
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hL0.le hG0))
    refine le_trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hL0.le)) (le_of_eq ?_)
    have hne := hL0.ne'
    field_simp

end E37P21

#print axioms E37P21.coeff_synth_shift
#print axioms E37P21.torus_gradient
#print axioms E37P21.uniform_gradient
