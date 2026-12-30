import E37P21_Scale_v2

set_option autoImplicit false

open MeasureTheory Set Metric
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open scoped BigOperators Real Topology

namespace E37P21

def lv (L : ℝ) (m : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => L * (m i : ℝ)

noncomputable def periodise (L : ℝ) (f : E3 → E3) (x : E3) : E3 := ∑ᶠ m : Fin 3 → ℤ, f (x + lv L m)

noncomputable def centre (L : ℝ) : E3 := WithLp.toLp 2 fun _ => L / 2

lemma lv_apply (L : ℝ) (m : Fin 3 → ℤ) (i : Fin 3) : lv L m i = L * (m i : ℝ) := rfl
lemma centre_apply (L : ℝ) (i : Fin 3) : centre L i = L / 2 := rfl

lemma coord_le (z : E3) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  have h := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at h

lemma lv_zero (L : ℝ) : lv L 0 = 0 := by
  ext i; simp [lv_apply]

lemma periodise_per (L : ℝ) (f : E3 → E3) : PerL L (periodise L f) := by
  intro j x
  unfold periodise
  have e : ∀ m : Fin 3 → ℤ, x + L • Clay.NavierStokes.e j + lv L m = x + lv L (m + Pi.single j 1) := by
    intro m
    ext i
    have : (Clay.NavierStokes.e j) i = if i = j then (1:ℝ) else 0 := by
      simp [Clay.NavierStokes.e, PiLp.single_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, lv_apply, Pi.add_apply, Pi.single_apply, this, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  simp_rw [e]
  exact finsum_comp_equiv (Equiv.addRight (Pi.single j (1:ℤ))) (f := fun m => f (x + lv L m))

section Sum
variable {L R : ℝ} {c0 : E3 → E3}

lemma local_sum (hL : 0 < L) (hR : 0 ≤ R) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (x0 : E3) :
    ∃ s : Finset (Fin 3 → ℤ), ∀ y ∈ ball x0 1, periodise L c0 y = ∑ m ∈ s, c0 (y + lv L m) := by
  set M := ‖x0‖ + 1 + R with hM
  have hM0 : 0 ≤ M := by positivity
  have hfin : {m : Fin 3 → ℤ | ‖lv L m‖ ≤ M}.Finite := by
    refine (Set.Finite.pi fun _ : Fin 3 => Set.finite_Icc (-⌈M / L⌉) ⌈M / L⌉).subset fun m hm => ?_
    intro i _
    have h1 : |L * (m i : ℝ)| ≤ M := le_trans (by simpa [lv_apply] using coord_le (lv L m) i) hm
    rw [abs_mul, abs_of_pos hL, ← le_div_iff₀' hL] at h1
    have h2 := abs_le.1 (h1.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  refine ⟨hfin.toFinset, fun y hy => ?_⟩
  unfold periodise
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  rw [Set.Finite.coe_toFinset]
  by_contra hc
  have hc' : M < ‖lv L m‖ := not_le.1 hc
  apply hm
  apply hsupp
  have hy' : ‖y‖ ≤ ‖x0‖ + 1 := by
    have : ‖y - x0‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hy
    have := norm_le_insert' y x0
    linarith
  have h3 : ‖lv L m‖ ≤ ‖y + lv L m‖ + ‖y‖ := by
    have := norm_sub_le (y + lv L m) y
    simpa using this
  linarith

lemma smooth_periodise (hL : 0 < L) (hR : 0 ≤ R) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) c0) : ContDiff ℝ (⊤ : ℕ∞) (periodise L c0) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  obtain ⟨s, hs⟩ := local_sum hL hR hsupp x0
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ m ∈ s, c0 (y + lv L m)) :=
    ContDiff.sum fun m _ => hsm.comp (contDiff_id.add contDiff_const)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x0 one_pos] with y hy using hs y hy

lemma div_periodise (hL : 0 < L) (hR : 0 ≤ R) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (h : SmoothDivFree c0) (x0 : E3) : div (periodise L c0) x0 = 0 := by
  obtain ⟨s, hs⟩ := local_sum hL hR hsupp x0
  have hd : Differentiable ℝ c0 := smooth_diff h.1
  have hev : periodise L c0 =ᶠ[𝓝 x0] fun y => ∑ m ∈ s, c0 (y + lv L m) := by
    filter_upwards [ball_mem_nhds x0 one_pos] with y hy using hs y hy
  have hf : fderiv ℝ (periodise L c0) x0 = ∑ m ∈ s, fderiv ℝ c0 (x0 + lv L m) := by
    rw [hev.fderiv_eq]
    rw [fderiv_fun_sum]
    · exact Finset.sum_congr rfl fun m _ => fderiv_comp_add_right _
    · intro m _
      exact (hd _).comp x0 (differentiableAt_id.add_const _)
  have hsum : div (periodise L c0) x0 = ∑ m ∈ s, div c0 (x0 + lv L m) := by
    unfold Clay.NavierStokes.div Clay.NavierStokes.dx Clay.NavierStokes.comp
    rw [hf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.sum_apply, sum_inner]
  rw [hsum]
  exact Finset.sum_eq_zero fun m _ => h.2 _

lemma periodise_eq_near (hL : 2 * R < L) (hR : 0 ≤ R) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) {x : E3} (hx : x ∈ cubeL L) :
    ∀ᶠ y in 𝓝 x, periodise L (fun z => c0 (z - centre L)) y = c0 (y - centre L) := by
  have hη : 0 < L / 2 - R := by linarith
  filter_upwards [ball_mem_nhds x hη] with y hy
  unfold periodise
  rw [finsum_eq_single _ (0 : Fin 3 → ℤ)]
  · rw [lv_zero, add_zero]
  intro m hm
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm (funext hc)
  apply hsupp
  refine le_trans ?_ (coord_le _ i)
  have hyx : |y i - x i| < L / 2 - R := by
    have h1 : ‖y - x‖ < L / 2 - R := by simpa [dist_eq_norm] using mem_ball.1 hy
    exact lt_of_le_of_lt (by simpa using coord_le (y - x) i) h1
  obtain ⟨h1, h2⟩ := abs_lt.1 hyx
  obtain ⟨x0, x1⟩ := hx i
  have hcoord : (y + lv L m - centre L) i = y i + L * (m i : ℝ) - L / 2 := by
    simp only [PiLp.sub_apply, PiLp.add_apply, lv_apply, centre_apply]
  rw [hcoord]
  have hL0 : 0 ≤ L := by
    have := x0.trans_lt x1
    exact this.le
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hm1 : (m i : ℝ) ≤ -1 := by
      exact_mod_cast (show m i ≤ -1 by omega)
    have : L * (m i : ℝ) ≤ L * (-1) := mul_le_mul_of_nonneg_left hm1 hL0
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hm1 : (1:ℝ) ≤ (m i : ℝ) := by
      exact_mod_cast (show 1 ≤ m i by omega)
    have : L * 1 ≤ L * (m i : ℝ) := mul_le_mul_of_nonneg_left hm1 hL0
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma outside_cube (hL : 2 * R < L) {x : E3} (hx : x ∉ cubeL L) : R < ‖x - centre L‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ∉ Set.Ico (0:ℝ) L := by
    by_contra hc
    push Not at hc
    exact hx hc
  refine lt_of_lt_of_le ?_ (coord_le _ i)
  have e : (x - centre L) i = x i - L / 2 := by simp only [PiLp.sub_apply, centre_apply]
  rw [e]
  rcases lt_or_ge (x i) 0 with h | h
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith
  · have : L ≤ x i := le_of_not_gt fun hlt => hi ⟨h, hlt⟩
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith

end Sum

lemma cubeL_measurable (L : ℝ) : MeasurableSet (cubeL L) := by
  have : cubeL L = ⋂ i : Fin 3, (fun x : E3 => x i) ⁻¹' Set.Ico (0:ℝ) L := by
    ext x; simp [cubeL]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable measurableSet_Ico

lemma cubeL_integrable {F : Type*} [NormedAddCommGroup F] {L : ℝ} (f : E3 → F) (hf : Continuous f) :
    IntegrableOn f (cubeL L) := by
  have hc : IsCompact (closedBall (0 : E3) (Real.sqrt 3 * |L|)) := isCompact_closedBall _ _
  refine (hf.continuousOn.integrableOn_compact hc).mono_set fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ 3 * L ^ 2 := by
    have : ∀ i, ‖x i‖ ^ 2 ≤ L ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (hx i).1 (hx i).2.le 2
    refine le_trans (Finset.sum_le_sum fun i _ => this i) ?_
    simp
  refine le_trans (Real.sqrt_le_sqrt h1) ?_
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

lemma cubeL_volume {L : ℝ} (hL : 0 < L) : (volume : Measure E3).real (cubeL L) = L ^ 3 := by
  have h := cube_scale_integral (F := ℝ) hL (fun _ => (1:ℝ))
  rw [setIntegral_const, setIntegral_const] at h
  have h1 : (volume : Measure E3).real E34P4.cube = 1 := by
    rw [measureReal_def, E34P4.cube_vol]; simp
  rw [h1] at h
  simp only [smul_eq_mul, mul_one] at h
  have hne : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  field_simp at h
  linarith

lemma var_le {L : ℝ} (hL : 0 < L) (c : E3 → E3) (hc : Continuous c) :
    physEL L c ≤ ∫ x in cubeL L, ‖c x‖ ^ 2 := by
  set m := meanL L c with hm
  have hfin : IsFiniteMeasure (volume.restrict (cubeL L)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall (0:E3) (Real.sqrt 3 * |L|)).measure_lt_top
    intro x hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have h1 : ∑ i, ‖x i‖ ^ 2 ≤ 3 * L ^ 2 := by
      have : ∀ i, ‖x i‖ ^ 2 ≤ L ^ 2 := fun i => by
        rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (hx i).1 (hx i).2.le 2
      refine le_trans (Finset.sum_le_sum fun i _ => this i) ?_
      simp
    refine le_trans (Real.sqrt_le_sqrt h1) ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have hI : ∫ x in cubeL L, c x = (L ^ 3) • m := by
    rw [hm]; unfold meanL
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hL.ne'), one_smul]
  have i1 : IntegrableOn (fun x => ‖c x‖ ^ 2) (cubeL L) := cubeL_integrable _ (hc.norm.pow 2)
  have i2 : IntegrableOn c (cubeL L) := cubeL_integrable _ hc
  have i3 : IntegrableOn (fun x => 2 * inner ℝ m (c x)) (cubeL L) := (i2.const_inner m).const_mul 2
  have e : ∀ x, ‖c x - m‖ ^ 2 = ‖c x‖ ^ 2 - 2 * inner ℝ m (c x) + ‖m‖ ^ 2 := fun x => by
    rw [norm_sub_sq_real, real_inner_comm]
  unfold physEL
  rw [← hm]
  simp_rw [e]
  have i4 : IntegrableOn (fun x => ‖c x‖ ^ 2 - 2 * inner ℝ m (c x)) (cubeL L) := i1.sub i3
  rw [integral_add i4 (integrable_const _), integral_sub i1 i3, integral_const_mul,
    integral_inner i2, hI, setIntegral_const, cubeL_volume hL, real_inner_smul_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  have : 0 ≤ L ^ 3 * ‖m‖ ^ 2 := by positivity
  linarith

lemma sol_translate {L ν : ℝ} (a : E3) (c : E3 → E3) (h : SolPer L ν c) :
    SolPer L ν (fun x => c (x + a)) := by
  obtain ⟨u, p, hns, hdiv, hinit, hpu, hpp, hsu, hsp⟩ := h
  have hdx : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E3 → F) (j : Fin 3) (x : E3),
      dx (fun y => g (y + a)) j x = dx g j (x + a) := by
    intro F _ _ g j x
    unfold Clay.NavierStokes.dx
    rw [fderiv_comp_add_right]
  have hmaps : MapsTo (fun z : ℝ × E3 => (z.1, z.2 + a)) Clay.NavierStokes.halfSpace
      Clay.NavierStokes.halfSpace := fun z hz => hz
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => (z.1, z.2 + a)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  refine ⟨fun t x => u t (x + a), fun t x => p t (x + a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have e1 : advect (fun y => u t (y + a)) x = advect (u t) (x + a) := by
      unfold Clay.NavierStokes.advect
      exact Finset.sum_congr rfl fun j _ => by rw [hdx]
    have e2 : lap (fun y => u t (y + a)) x = lap (u t) (x + a) := by
      unfold Clay.NavierStokes.lap
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun y => dx (fun z => u t (z + a)) j y) = fun y => (fun w => dx (u t) j w) (y + a) := by
        funext y; exact hdx _ _ _
      rw [this, hdx (fun w => dx (u t) j w)]
    have e3 : grad (fun y => p t (y + a)) x = grad (p t) (x + a) := by
      unfold Clay.NavierStokes.grad
      exact Finset.sum_congr rfl fun j _ => by rw [hdx]
    rw [e1, e2, e3]
    exact hns t ht (x + a)
  · intro t ht x
    have : div (fun y => u t (y + a)) x = div (u t) (x + a) := by
      unfold Clay.NavierStokes.div
      exact Finset.sum_congr rfl fun j _ => by rw [hdx]
    rw [this]; exact hdiv t ht _
  · exact fun x => hinit (x + a)
  · intro t ht j x
    show u t (x + L • Clay.NavierStokes.e j + a) = u t (x + a)
    rw [add_right_comm]; exact hpu t ht j _
  · intro t ht j x
    show p t (x + L • Clay.NavierStokes.e j + a) = p t (x + a)
    rw [add_right_comm]; exact hpp t ht j _
  · exact ContDiffOn.comp (g := fun z : ℝ × E3 => u z.1 z.2) hsu hlin.contDiffOn hmaps
  · exact ContDiffOn.comp (g := fun z : ℝ × E3 => p z.1 z.2) hsp hlin.contDiffOn hmaps

noncomputable def energyR3 (c0 : E3 → E3) : ℝ := ∫ x, ‖c0 x‖ ^ 2
noncomputable def gradR3 (c0 : E3 → E3) : ℝ := ∑ j, ∫ x, ‖dx c0 j x‖ ^ 2

lemma centred_facts {L R : ℝ} {c0 : E3 → E3} (hL : 2 * R < L) (hR : 0 ≤ R)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (h : SmoothDivFree c0) :
    let c := periodise L (fun z => c0 (z - centre L))
    SmoothDivFree c ∧ PerL L c ∧ (∫ x in cubeL L, ‖c x‖ ^ 2) = energyR3 c0 ∧ physGL L c = gradR3 c0 := by
  intro c
  have hL0 : 0 < L := by linarith
  set c1 : E3 → E3 := fun z => c0 (z - centre L) with hc1
  set R1 : ℝ := R + ‖centre L‖ with hR1
  have hR10 : 0 ≤ R1 := by positivity
  have hsupp1 : ∀ x, R1 ≤ ‖x‖ → c1 x = 0 := by
    intro x hx
    apply hsupp
    have := norm_le_norm_sub_add x (centre L)
    linarith
  have h1 : SmoothDivFree c1 := by
    refine ⟨h.1.comp (contDiff_id.sub contDiff_const), fun x => ?_⟩
    have : div c1 x = div c0 (x - centre L) := by
      unfold Clay.NavierStokes.div Clay.NavierStokes.dx
      rw [hc1]
      simp_rw [fderiv_comp_sub]
    rw [this]; exact h.2 _
  refine ⟨⟨smooth_periodise hL0 hR10 hsupp1 h1.1, div_periodise hL0 hR10 hsupp1 h1⟩,
    periodise_per L c1, ?_, ?_⟩
  · have e : ∫ x in cubeL L, ‖c x‖ ^ 2 = ∫ x in cubeL L, ‖c0 (x - centre L)‖ ^ 2 := by
      refine setIntegral_congr_fun (cubeL_measurable L) fun x hx => ?_
      have := (periodise_eq_near hL hR hsupp hx).self_of_nhds
      show ‖c x‖ ^ 2 = _
      rw [show c x = c0 (x - centre L) from this]
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_sub_right_eq_self (fun x => ‖c0 x‖ ^ 2) (centre L)
    · intro x hx
      rw [hsupp _ (outside_cube hL hx).le, norm_zero, zero_pow two_ne_zero]
  · unfold physGL gradR3
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∫ x in cubeL L, ‖dx c j x‖ ^ 2 = ∫ x in cubeL L, ‖dx c0 j (x - centre L)‖ ^ 2 := by
      refine setIntegral_congr_fun (cubeL_measurable L) fun x hx => ?_
      have hev : c =ᶠ[𝓝 x] fun y => c0 (y - centre L) := periodise_eq_near hL hR hsupp hx
      have : dx c j x = dx c0 j (x - centre L) := by
        unfold Clay.NavierStokes.dx
        rw [hev.fderiv_eq, fderiv_comp_sub]
      show ‖dx c j x‖ ^ 2 = _
      rw [this]
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_sub_right_eq_self (fun x => ‖dx c0 j x‖ ^ 2) (centre L)
    · intro x hx
      have hz : c0 =ᶠ[𝓝 (x - centre L)] fun _ => 0 := by
        have hopen : IsOpen {z : E3 | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (outside_cube hL hx)] with z hz using hsupp z (le_of_lt hz)
      have : dx c0 j (x - centre L) = 0 := by
        unfold Clay.NavierStokes.dx
        rw [hz.fderiv_eq]
        simp
      rw [this, norm_zero, zero_pow two_ne_zero]

theorem expanding_tori {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (c0 : E3 → E3) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (hsmall : energyR3 c0 * gradR3 c0 ≤ 144 * π ^ 2 * ν ^ 4)
    {L : ℝ} (hL : 2 * R < L) :
    SolPer L ν (periodise L c0) ∧ ∀ x : E3, (∀ i, -(L/2) ≤ x i ∧ x i < L/2) → periodise L c0 x = c0 x := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hsm, hper, hE, hG⟩ := centred_facts hL hR hsupp h
  set c := periodise L (fun z => c0 (z - centre L)) with hc
  have hsol : SolPer L ν c := by
    refine region_any_period hL0 hν c hsm hper (le_trans ?_ hsmall)
    rw [hG]
    refine mul_le_mul_of_nonneg_right (le_trans (var_le hL0 c hsm.1.continuous) (le_of_eq hE)) ?_
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have hshift : ∀ x, c (x + centre L) = periodise L c0 x := by
    intro x
    rw [hc]
    unfold periodise
    refine finsum_congr fun m => ?_
    show c0 (x + centre L + lv L m - centre L) = c0 (x + lv L m)
    congr 1
    abel
  refine ⟨?_, fun x hx => ?_⟩
  · have := sol_translate (centre L) c hsol
    rwa [show (fun x => c (x + centre L)) = periodise L c0 from funext hshift] at this
  · have hmem : x + centre L ∈ cubeL L := by
      intro i
      obtain ⟨a, b⟩ := hx i
      simp only [PiLp.add_apply, centre_apply, Set.mem_Ico]
      constructor <;> linarith
    have := (periodise_eq_near hL hR hsupp hmem).self_of_nhds
    rw [← hshift x, show c (x + centre L) = c0 (x + centre L - centre L) from this, add_sub_cancel_right]

end E37P21

#print axioms E37P21.periodise_per
#print axioms E37P21.expanding_tori
