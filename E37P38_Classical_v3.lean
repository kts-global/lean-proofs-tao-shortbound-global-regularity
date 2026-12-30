import E37P37_Converse_v2
import E37P26_Rate_v3
import E36D_BlowupShape
import NavierStokes.PeriodicViscosityUniqueness
import NavierStokes.ComparatorBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Clay.NavierStokes (E3)
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Transfer (total)
open scoped BigOperators Real ContDiff Laplacian

namespace Jacobs.Geometry.Classical

lemma advect_eq (g : E3 → E3) (x : E3) : Clay.NavierStokes.advect g x = fderiv ℝ g x (g x) := by
  have hb : ∑ i : Fin 3, (g x) i • EuclideanSpace.single i (1:ℝ) = g x := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (g x)
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  conv_rhs => rw [← hb]
  rw [map_sum]
  unfold Clay.NavierStokes.advect
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  simp [Clay.NavierStokes.comp, Clay.NavierStokes.e, Clay.NavierStokes.dx, EuclideanSpace.inner_single_right]

lemma clayDiv_eq (w : ℝ × E3 → E3) (t : ℝ) (x : E3) :
    NavierStokes.ProblemStatement.spatialDivergence w t x = Clay.NavierStokes.div (fun y => w (t, y)) x := by
  simp [NavierStokes.ProblemStatement.spatialDivergence, NavierStokes.ProblemStatement.spatialDerivative,
    NavierStokes.ProblemStatement.coordinateVector, Clay.NavierStokes.div, Clay.NavierStokes.comp,
    Clay.NavierStokes.dx, Clay.NavierStokes.e, EuclideanSpace.inner_single_right]

lemma classical_agrees {ν t : ℝ} (hν : 0 < ν) {c : E3 → E3} {S : Set ℝ} {vv : E3 → ℝ → E3} {pp : E3 → ℝ → ℝ}
    (hcl : E36C.ClassicalOn ν S c vv pp) (hS : Icc 0 t ⊆ S) {v : ℝ → E3 → E3} {q : ℝ → E3 → ℝ}
    (hNS : Clay.NavierStokes.NSEq ν v q Clay.NavierStokes.zeroForce) (hDF : Clay.NavierStokes.DivFree v)
    (hI : Clay.NavierStokes.Initial v c) (hPv : Clay.NavierStokes.PeriodicField v)
    (hPq : Clay.NavierStokes.PeriodicField q) (hSv : Clay.NavierStokes.SmoothHalf v)
    (hSq : Clay.NavierStokes.SmoothHalf q) : ∀ s ∈ Icc 0 t, ∀ x, vv x s = v s x := by
  have hUs : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => vv z.2 z.1) (NavierStokes.PeriodicUniqueness.slab 0 t) :=
    hcl.velocity_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun z hz => ⟨mem_univ _, hS hz.1⟩)
  have hPs : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => pp z.2 z.1) (NavierStokes.PeriodicUniqueness.slab 0 t) :=
    hcl.pressure_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun z hz => ⟨mem_univ _, hS hz.1⟩)
  have hVs : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => v z.1 z.2) (NavierStokes.PeriodicUniqueness.slab 0 t) :=
    hSv.mono (fun z hz => hz.1.1)
  have hQs : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => q z.1 z.2) (NavierStokes.PeriodicUniqueness.slab 0 t) :=
    hSq.mono (fun z hz => hz.1.1)
  have hU2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun y : E3 => vv y s) := fun s hs' =>
    (hUs.comp_contDiff (f := fun y : E3 => (s, y)) (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨hs', mem_univ y⟩)).of_le (WithTop.coe_le_coe.2 le_top)
  refine NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc (ν := ν) (a := 0) (b := t) hν
    (u := fun z : ℝ × E3 => vv z.2 z.1) (v := fun z : ℝ × E3 => v z.1 z.2)
    (p := fun z : ℝ × E3 => pp z.2 z.1) (q := fun z : ℝ × E3 => q z.1 z.2) (f := fun _ => 0)
    hUs hVs hPs hQs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun s hs' x i => hcl.velocity_periodic s (hS hs') x i
  · exact fun s hs' x i => hPv s hs'.1 i x
  · exact fun s hs' x i => hcl.pressure_periodic s (hS hs') x i
  · exact fun s hs' x i => hPq s hs'.1 i x
  · intro s hs' x
    exact (NavierStokes.ComparatorBridge.divergence_eq (fun z : ℝ × E3 => vv z.2 z.1) s x).trans
      (hcl.div_free x s (hS (Ioo_subset_Icc_self hs')))
  · intro s hs' x
    rw [clayDiv_eq]
    exact hDF s hs'.1.le x
  · intro s hs' x
    have hsI := Ioo_subset_Icc_self hs'
    unfold NavierStokesR3.ProblemStatement.navierStokesResidual
    rw [NavierStokes.ComparatorBridge.temporalDerivative_eq (fun z : ℝ × E3 => vv z.2 z.1) hs'.1,
      NavierStokes.ComparatorBridge.laplacian_eq (fun z : ℝ × E3 => vv z.2 z.1) s x (hU2 s hsI),
      NavierStokes.ComparatorBridge.gradient_eq (fun z : ℝ × E3 => pp z.2 z.1) s x]
    have e := hcl.navier_stokes x s (hS hsI)
    change derivWithin (fun r => vv x r) (Ici 0) s + fderiv ℝ (fun y => vv y s) x (vv x s)
        - ν • Δ (fun y => vv y s) x + gradient (fun y => pp y s) x = 0
    rw [e]
    simp only [Pi.zero_apply, add_zero]
    abel
  · intro s hs' x
    unfold NavierStokesR3.ProblemStatement.navierStokesResidual
    rw [NavierStokes.ComparatorBridge.temporalDerivative_eq (fun z : ℝ × E3 => v z.1 z.2) hs'.1]
    have e := hNS s hs'.1.le x
    rw [advect_eq] at e
    change derivWithin (fun r => v r x) (Ici 0) s + fderiv ℝ (v s) x (v s x)
        - ν • Clay.NavierStokes.lap (v s) x + Clay.NavierStokes.grad (q s) x = 0
    rw [e]
    simp only [Clay.NavierStokes.zeroForce, add_zero]
    abel
  · intro x
    exact (hcl.initial_condition x).trans (hI x).symm

lemma cube_sub_ball : E34P4.cube ⊆ Metric.closedBall (0:E3) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  have h : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    have hi := hx i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hi.1, hi.2]
  have := h 0
  have := h 1
  have := h 2
  rw [Fin.sum_univ_three]
  linarith

lemma slice_bound {v : ℝ → E3 → E3} (hv : Clay.NavierStokes.SmoothHalf v) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ E34P4.cube, ‖fderiv ℝ (v t) x‖ ≤ C := by
  have hv' : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => v z.1 z.2) (Ici (0:ℝ) ×ˢ (univ : Set E3)) :=
    hv.mono (fun z hz => hz.1)
  have huniq : UniqueDiffOn ℝ (Ici (0:ℝ) ×ˢ (univ : Set E3)) := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hc := hv'.continuousOn_fderivWithin huniq (by exact_mod_cast (le_top : (1:ℕ∞) ≤ ⊤))
  have hslice : ∀ t : ℝ, 0 ≤ t → ∀ x : E3, fderiv ℝ (v t) x
      = (fderivWithin ℝ (fun z : ℝ × E3 => v z.1 z.2) (Ici (0:ℝ) ×ˢ (univ : Set E3)) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E3) := by
    intro t ht x
    have hmem : (t, x) ∈ Ici (0:ℝ) ×ˢ (univ : Set E3) := ⟨ht, mem_univ _⟩
    have hd := (hv'.differentiableOn (by simp) (t, x) hmem).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : E3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E3) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have h := hd.comp x hg (fun y _ => ⟨ht, mem_univ y⟩)
    exact (hasFDerivWithinAt_univ.1 h).fderiv
  have hKc : IsCompact (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:E3) 2) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcomp : ContinuousOn (fun z : ℝ × E3 =>
      (fderivWithin ℝ (fun z : ℝ × E3 => v z.1 z.2) (Ici (0:ℝ) ×ˢ (univ : Set E3)) z).comp
        (ContinuousLinearMap.inr ℝ ℝ E3)) (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:E3) 2) :=
    (hc.mono (fun z hz => ⟨hz.1.1, mem_univ _⟩)).clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcomp
  refine ⟨C, fun t ht x hx => ?_⟩
  rw [hslice t ht.1 x]
  exact hC (t, x) ⟨ht, cube_sub_ball hx⟩

lemma gradSq_smP (v : E3 → E3) (hsm : E34P6K10.SmP v) :
    gradSq (coeff v) = ∑ j, ∫ x in E34P4.cube, ‖E34P6K10.Dj j v x‖ ^ 2 := by
  have hD : ∀ j, HasSum (fun n : Mode => ∑ a, ‖coeff (E34P6K10.Dj j v) n a‖ ^ 2)
      (∫ x in E34P4.cube, ‖E34P6K10.Dj j v x‖ ^ 2) :=
    fun j => E37P21.parseval_vec _ (E34P6K10.SmP_Dj j v hsm)
  have hS := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => hD j
  have hpt : ∀ n : Mode, ∑ j, ∑ a, ‖coeff (E34P6K10.Dj j v) n a‖ ^ 2 = waveSq n * modeE (coeff v) n := by
    intro n
    have h4 : ∀ j a, ‖coeff (E34P6K10.Dj j v) n a‖ ^ 2
        = (4 * π ^ 2 * ((n j : ℤ) : ℝ) ^ 2) * ‖coeff v n a‖ ^ 2 := by
      intro j a
      rw [E34P6K10.coeff_Dj v hsm j n a, norm_mul, mul_pow, E34P6K10.norm_twopiIk, mul_pow, sq_abs]
      ring
    unfold waveSq modeSq modeE
    simp_rw [h4, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hpt] at hS
  exact hS.tsum_eq

lemma grad_bound {v : ℝ → E3 → E3} (hv : Clay.NavierStokes.SmoothHalf v) (hp : Clay.NavierStokes.PeriodicField v)
    (T : ℝ) : ∃ K : ℝ, ∀ t ∈ Icc 0 T, gradSq (coeff (v t)) ≤ K := by
  obtain ⟨C, hC⟩ := slice_bound hv T
  have := E37P21.cube_finite
  have hcube : MeasurableSet E34P4.cube := by
    unfold E34P4.cube
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  refine ⟨∑ _j : Fin 3, ∫ _x in E34P4.cube, C ^ 2, fun t ht => ?_⟩
  have hsmooth : ContDiff ℝ ∞ (v t) :=
    hv.comp_contDiff (f := fun x : E3 => (t, x)) (contDiff_const.prodMk contDiff_id) (fun _ => ht.1)
  have hsm : E34P6K10.SmP (v t) := ⟨hsmooth, fun x i => hp t ht.1 i x⟩
  rw [gradSq_smP (v t) hsm]
  refine Finset.sum_le_sum fun j _ => ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (integrable_const _) ?_
  refine (ae_restrict_mem hcube).mono fun x hx => ?_
  have h1 : ‖E34P6K10.Dj j (v t) x‖ ≤ C := by
    unfold E34P6K10.Dj
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have e1 : ‖(EuclideanSpace.single j (1:ℝ) : E3)‖ = 1 := by simp
    rw [e1, mul_one]
    exact hC t ht x hx
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem globalRegularity_of_statementB (hB : Clay.NavierStokes.StatementB) : GlobalRegularityTorus := by
  intro ν hν u₀ hs hd hz hr
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν u₀ (hs 2) hd
  by_cases htop : Tstar = ⊤
  · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  exfalso
  obtain ⟨p, hcl⟩ := E36C.K12_maximal ν hν u₀ hs hd hr Tstar u hmax
  have h0L : (0:ℝ) ∈ E36C.Life Tstar := ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact hmax.pos⟩
  have e0 : (fun y : E3 => synth (u 0) y) = synth u₀ := funext fun x => hcl.initial_condition x
  have hsm0 : ContDiff ℝ ∞ (synth u₀) := by
    have h := hcl.velocity_smooth.comp_contDiff (f := fun x : E3 => (x, (0:ℝ)))
      (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _, h0L⟩)
    rw [← e0]
    exact h
  have hdiv0 : ∀ x, Clay.NavierStokes.div (synth u₀) x = 0 := fun x => by
    have h := hcl.div_free x 0 h0L
    rw [e0] at h
    have h2 : NavierStokes.ProblemStatement.spatialDivergence (fun z : ℝ × E3 => synth u₀ z.2) 0 x = 0 :=
      (NavierStokes.ComparatorBridge.divergence_eq (fun z : ℝ × E3 => synth u₀ z.2) 0 x).trans h
    rw [clayDiv_eq] at h2
    exact h2
  have hper0 : NavierStokes.Comparator.IsOnePeriodic (synth u₀) := by
    have h := hcl.velocity_periodic 0 h0L
    rw [e0] at h
    exact h
  obtain ⟨v, q, hNS, hDF, hI, hPv, hPq, hSv, hSq⟩ :=
    hB ν hν (synth u₀) ⟨hsm0, hdiv0⟩ (fun j x => hper0 x j)
  obtain ⟨K, hK⟩ := grad_bound hSv hPv Tstar.toReal
  refine Jacobs.Geometry.Continuation.grad_unbounded hν hs hd hr hmax htop K (fun t h0 ht => ?_)
  have hlt : ENNReal.ofReal t < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal h0 htop).2 ht
  have hsub : Icc 0 t ⊆ E36C.Life Tstar := fun s hs' =>
    ⟨hs'.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs'.2) hlt⟩
  have heq : ∀ x, synth (u t) x = v t x := fun x =>
    classical_agrees hν hcl hsub hNS hDF hI hPv hPq hSv hSq t ⟨h0, le_rfl⟩ x
  have hmild := hmax.mild t h0 hlt
  have hwr : IsRealField (u t) :=
    OpenObligations.Torus.Tao.realPreserved_holds 2 ν t u₀ u (by norm_num) hν hmild hr t ⟨h0, le_rfl⟩
  have hws : ∀ a, Summable (fun n : Mode => ‖u t n a‖) := fun a =>
    E37P21.summable_coeff_norm (hmild.inHs t ⟨h0, le_rfl⟩) a
  have e : v t = fun x => synth (u t) (x - 0) + 0 := funext fun x => by
    rw [sub_zero, add_zero]
    exact (heq x).symm
  have hgr : gradSq (u t) = gradSq (coeff (v t)) := by
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, waveSq, modeSq]
    · have hc : ∀ a, coeff (v t) k a = u t k a := fun a => by
        rw [e, E37P21.coeff_synth_shift hwr hws 0 0 k hk a]
        simp [E34P4.ch]
      simp only [modeE, hc]
  rw [hgr]
  exact hK t ⟨h0, ht.le⟩

theorem statementB_iff_globalRegularity : Clay.NavierStokes.StatementB ↔ GlobalRegularityTorus :=
  ⟨globalRegularity_of_statementB, E35P4H.bind_discharged⟩

theorem statementB_iff_shortBound : Clay.NavierStokes.StatementB ↔ OpenObligations.Torus.Tao.ShortBound :=
  statementB_iff_globalRegularity.trans Jacobs.Geometry.Converse.shortBound_iff_globalRegularity.symm

theorem statementB_iff_periodicGradientControl :
    Clay.NavierStokes.StatementB ↔ Jacobs.Geometry.Continuation.PeriodicGradientControl :=
  statementB_iff_globalRegularity.trans Jacobs.Geometry.Continuation.periodicGradientControl_iff.symm

theorem statementB_iff_windowBoundLog : Clay.NavierStokes.StatementB ↔ ReviewP23.WindowBoundLog :=
  statementB_iff_globalRegularity.trans Jacobs.Geometry.Converse.windowBoundLog_iff_globalRegularity.symm

theorem one_solution_of_not_statementB (h : ¬ Clay.NavierStokes.StatementB) :
    ∃ u₀ : Field, Data u₀ ∧ 0 < total u₀ ∧ ∃ (Tstar : ENNReal) (u : ℝ → Field), Tstar ≠ ⊤ ∧
      IsMaximalMild 2 1 u₀ Tstar u ∧
      (∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → 64 * π ^ 2 / 3 ≤ gradSq (u t) ^ 2 * (Tstar.toReal - t)) ∧
      (∀ θ : ℝ, 0 < θ → ∀ K : ℝ, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < Tstar.toReal ∧ ∀ t : ℝ, t₀ ≤ t → t < Tstar.toReal →
        (1 - θ) * gradSq (u t) ≤ ∑' k, if K ≤ waveSq k then waveSq k * modeE (u t) k else 0) := by
  obtain ⟨u₀, hs, hd, hz, hr, Tstar, u, htop, hmax, -, -⟩ := E36D.classical_blowup_of_not_statementB h
  have hD : Data u₀ := ⟨hs, hd, hr, hz⟩
  have nn : ∀ f : Field, 0 ≤ total f := fun f =>
    tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 0 < total u₀ := by
    refine lt_of_le_of_ne (nn u₀) (fun hzero => ?_)
    refine Jacobs.Geometry.Continuation.grad_unbounded one_pos hs hd hr hmax htop 0 (fun t ht0 htlt => ?_)
    have hlt : ENNReal.ofReal t < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt
    have hmild := hmax.mild t ht0 hlt
    have hle := Jacobs.Geometry.Dissipation.total_le one_pos hmild hD (t := t) ⟨ht0, le_rfl⟩
    have hz' : total (u t) = 0 := le_antisymm (hle.trans hzero.symm.le) (nn _)
    exact (Jacobs.Geometry.Agmon.zero_of_total (hmild.inHs t ⟨ht0, le_rfl⟩) hz').1.le
  exact ⟨u₀, hD, h0, Tstar, u, htop, hmax,
    fun t ht htT => Jacobs.Geometry.Agmon.lifespan_rate hD h0 hmax htop ht htT,
    fun θ hθ K => Jacobs.Geometry.Agmon.moving_population hD h0 hmax htop hθ K⟩

end Jacobs.Geometry.Classical

#print axioms Jacobs.Geometry.Classical.classical_agrees
#print axioms Jacobs.Geometry.Classical.globalRegularity_of_statementB
#print axioms Jacobs.Geometry.Classical.statementB_iff_shortBound
#print axioms Jacobs.Geometry.Classical.statementB_iff_globalRegularity
#print axioms Jacobs.Geometry.Classical.statementB_iff_periodicGradientControl
#print axioms Jacobs.Geometry.Classical.statementB_iff_windowBoundLog
#print axioms Jacobs.Geometry.Classical.one_solution_of_not_statementB
