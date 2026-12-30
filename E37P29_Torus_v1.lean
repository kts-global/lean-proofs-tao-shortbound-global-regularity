import E37P29_Region_v1

set_option autoImplicit false

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.Scaling
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Centred

open E37P20

theorem global_meanzero {u0 : Field} (hD : Data u0) (h : total u0 * gradSq u0 ≤ P1 1) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u0 u := by
  have tn : 0 ≤ total u0 := total_nn u0
  rcases eq_or_lt_of_le tn with hz | h0
  · refine E37P20.global_of_closed_region hD.smooth hD.div hD.real ?_
    rw [Jacobs.Geometry.Agmon.eng_total hD.mean, ← hz, zero_mul]
    positivity
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u0 (hD.smooth 2) hD.div
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  have hL : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have mild : ∀ s : ℝ, 0 ≤ s → s < Tstar.toReal → MildSolution 2 1 s u0 u := fun s hs hlt =>
    hmax.mild s hs ((ENNReal.ofReal_lt_iff_lt_toReal hs htop).2 hlt)
  obtain ⟨t1, ht10, ht1L⟩ := exists_between hL
  have hu1 := mild t1 ht10.le ht1L
  have zI : (0:ℝ) ∈ Icc (0:ℝ) t1 := left_mem_Icc.2 ht10.le
  have oI : t1 ∈ Icc (0:ℝ) t1 := right_mem_Icc.2 ht10.le
  have dec := product_strictAnti one_pos hu1 hD h0 ht10.le h zI oI ht10
  simp only at dec
  rw [hu1.initial] at dec
  have p1 := pos_along one_pos hu1 hD h0 oI
  have P0 := P1_pos one_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = total (u t1) * gradSq (u t1) / P1 1 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact div_pos (mul_pos p1.1 p1.2) P0
  have x1 : x < 1 := by rw [hx, div_lt_one P0]; exact lt_of_lt_of_le dec h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 x0)
  have θ4 : θ ^ 4 = x := by
    have a : θ ^ 2 = Real.sqrt x := by rw [hθ, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, a, Real.sq_sqrt x0.le]
  have θ1 : θ < 1 := by
    by_contra hc
    have : (1:ℝ) ≤ θ ^ 4 := one_le_pow₀ (not_lt.1 hc)
    linarith
  have start : total (u t1) * gradSq (u t1) ≤ θ ^ 4 * P1 1 := by
    rw [θ4, hx, div_mul_cancel₀ _ P0.ne']
  obtain ⟨t0, t00, t0L, top⟩ :=
    Jacobs.Geometry.Agmon.lifespan_grad_top hD h0 hmax htop (gradSq (u t1) * Gb θ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max t0 t1 := ⟨_, rfl⟩
  have tL : t < Tstar.toReal := by rw [ht]; exact max_lt t0L ht1L
  have t1t : t1 ≤ t := by rw [ht]; exact le_max_right _ _
  have t0t : t0 ≤ t := by rw [ht]; exact le_max_left _ _
  have T0 : 0 ≤ t := ht10.le.trans t1t
  have huT := mild t T0 tL
  have b := grad_bound one_pos huT hD h0 T0 (a := t1) ⟨ht10.le, t1t⟩ θ0 θ1 start t ⟨t1t, le_rfl⟩
  exact absurd (top t t0t tL) (not_lt.2 b)

theorem global_any_mean {u0 : Field} (hs : ∀ r, InHs r u0) (hd : DivFree u0) (hr : IsRealField u0)
    (h : eng u0 * gradSq u0 ≤ P1 1) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u0 u := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, b = E37P8.meanB u0 := ⟨_, rfl⟩
  obtain ⟨v0, hv⟩ : ∃ v0 : Field, v0 = E37P8.galF b 0 u0 := ⟨_, rfl⟩
  have vm : v0 0 = 0 := by
    funext a
    rw [hv, hb]
    exact E37P8.galF_meanB_zero hr 0 a
  have vd : DivFree v0 := by rw [hv]; exact E37P8.divFree_galF hd b 0
  have hD : Data v0 := by
    refine ⟨fun r => ?_, vd, ?_, vm⟩
    · rw [hv]; exact E37P8.inHs_galF (hs r) b 0
    · rw [hv]; exact E37P8.real_galF hr b 0
  have off : ∀ k : Mode, k ≠ 0 → ∀ a, v0 k a = u0 k a := by
    intro k hk a
    rw [hv, E37P8.galF_time_zero]
    simp [hk]
  have eE : total v0 = eng u0 := by
    rw [← Jacobs.Geometry.Agmon.eng_total vm]
    unfold eng
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp [modeE, noMean]
    · unfold modeE noMean
      exact Finset.sum_congr rfl fun a _ => by simp [hk, off k hk a]
  have eG : gradSq v0 = gradSq u0 := by rw [hv]; exact E37P8.gradSq_galF b 0 u0
  obtain ⟨w, hw⟩ := global_meanzero hD (by rw [eE, eG]; exact h)
  refine ⟨fun t => E37P8.galF (fun a => -(b a)) t (w t), fun T hT => ?_⟩
  have g := E37P8.galilean_mild_of_continuous hT (hw T hT) hD.div (fun a => -(b a))
    (E37P8.hs_cont_galF (hw T hT) (fun a => -(b a)))
  have back : E37P8.galF (fun a => -(b a)) 0 v0 = u0 := by
    funext k a
    rw [hv, E37P8.galF_time_zero, E37P8.galF_time_zero]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
      push_cast
      ring
    · simp [hk]
  rwa [back] at g

theorem global_sharp {ν : ℝ} (hν : 0 < ν) {u0 : Field} (hs : ∀ r, InHs r u0)
    (hd : DivFree u0) (hr : IsRealField u0) (h : eng u0 * gradSq u0 ≤ P1 ν) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u0 u := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hd0 : DivFree (fscale ν⁻¹ u0) := fun k => by
    have : (∑ i, (k i : ℂ) * (fscale ν⁻¹ u0 k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u0 k i := by
      unfold fscale
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hd k, mul_zero]
  have hr0 : IsRealField (fscale ν⁻¹ u0) := fun k i => by
    show (ν⁻¹ : ℝ) * u0 (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u0 k i)
    rw [hr k i]
    simp [star_mul']
  have h0 : eng (fscale ν⁻¹ u0) * gradSq (fscale ν⁻¹ u0) ≤ P1 1 := by
    rw [eng_fscale, gradSq_fscale]
    have e : (ν⁻¹) ^ 2 * eng u0 * ((ν⁻¹) ^ 2 * gradSq u0) = (eng u0 * gradSq u0) / ν ^ 4 := by
      have hne : ν ≠ 0 := hν.ne'
      field_simp
    rw [e, div_le_iff₀ (pow_pos hν 4)]
    refine h.trans (le_of_eq ?_)
    unfold P1; ring
  obtain ⟨w, hw⟩ := global_any_mean (fun r => inHs_fscale r _ _ (hs r)) hd0 hr0 h0
  refine ⟨fun t => fscale ν (w (ν * t)), fun T hT => ?_⟩
  have := mild_scale_up 2 ν T hν hT (fscale ν⁻¹ u0) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : fscale ν (fscale ν⁻¹ u0) = u0 := by
    funext k a
    simp only [fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  rwa [e] at this

theorem solTorus_sharp {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (hsmall : eng (coeff (E34P4.shiftMean c3)) * gradSq (coeff (E34P4.shiftMean c3))
      ≤ 512 / 3 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce := by
  have e1 := E34P6.child_1_of_K10 E34P6.K10_proved c3 h1 h2
  have e2 := E34P6.child_2_of_K10 E34P6.K10_proved c3 h1 h2
  have e4 := E34P6.child_4_of_K10 E34P6.K10_proved c3 h1 h2
  obtain ⟨s1, s2, _, s4⟩ := (E34P4.shifted_hypotheses_iff c3).mpr ⟨e1, e2, e4⟩
  obtain ⟨w, hw⟩ := global_sharp hν s1 s2 s4 hsmall
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c3) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  obtain ⟨hall, hdf, hreal, hsyn⟩ := E34P6.K10_proved _ hcmp
  obtain ⟨p, hp⟩ := E35P4H.K12_proved ν hν _ hall hdf hreal w hw
  rw [hsyn] at hp
  have hk := E34P5K11.K11 ν c3 (E34P4.meanOf c3) (fun x t => synth (w t) x) p hp
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := E34P5C0.cmp_to_clay ν c3 _ _ hk
  exact ⟨_, _, hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩

end Jacobs.Geometry.Centred

#print axioms Jacobs.Geometry.Centred.global_meanzero
#print axioms Jacobs.Geometry.Centred.global_any_mean
#print axioms Jacobs.Geometry.Centred.global_sharp
#print axioms Jacobs.Geometry.Centred.solTorus_sharp
