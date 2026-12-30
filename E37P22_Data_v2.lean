import E37P22_Whole_v3

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open E34P6K10 (Diter Dj)
open scoped BigOperators Real Topology

namespace E37P22

noncomputable def Ln (R : ℝ) (n : ℕ) : ℝ := 2 * R + 1 + n

lemma Ln_gt {R : ℝ} (n : ℕ) : 2 * R < Ln R n := by
  unfold Ln
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma Ln_one {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 1 ≤ Ln R n := by
  unfold Ln
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma Ln_tendsto (R : ℝ) : Tendsto (Ln R) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

lemma compact_of {R : ℝ} {c0 : E → E} (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) : HasCompactSupport c0 :=
  HasCompactSupport.intro (isCompact_closedBall (0:E) R) fun x hx => hsupp x (by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hx.le)

lemma Diter_far {R : ℝ} {c0 : E → E} (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (j : Fin 3) (m : ℕ) {x : E} (hx : R < ‖x‖) :
    Diter j m c0 x = 0 := by
  have hz : c0 =ᶠ[𝓝 x] fun _ => 0 := by
    have hopen : IsOpen {z : E | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with z hz using hsupp z (le_of_lt hz)
  have h := (Diter_congr j hz m).self_of_nhds
  rwa [Diter_const_zero] at h

lemma int_Diter {R : ℝ} {c0 : E → E} (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (j : Fin 3) (m : ℕ) :
    Integrable (fun x => ‖Diter j m c0 x‖^2) := by
  have hc : Continuous (fun x => ‖Diter j m c0 x‖^2) := ((smooth_Diter j c0 h.1 m).continuous.norm).pow 2
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:E) R) fun x hx => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [Diter_far hsupp j m hx, norm_zero, zero_pow two_ne_zero]

noncomputable def approxCompact {ν θ R : ℝ} {c0 : E → E} (hR : 0 ≤ R) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (144 * π^2) * ν^4) : Approx ν θ c0 where
  L := Ln R
  c := fun n => E37P21.periodise (Ln R n) (fun z => c0 (z - E37P21.centre (Ln R n)))
  one_le := Ln_one hR
  tends := Ln_tendsto R
  sdf := fun n => (E37P21.centred_facts (Ln_gt n) hR hsupp h).1
  per := fun n => (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.1
  E1 := E37P21.energyR3 c0
  G1 := E37P21.gradR3 c0
  I1 := ∫ x, ‖c0 x‖
  Q := fun j m => ∫ x, ‖Diter j m c0 x‖^2
  energy := fun n => le_of_eq (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.2.1
  gradb := fun n => le_of_eq (E37P21.centred_facts (Ln_gt n) hR hsupp h).2.2.2
  l1 := fun n => by
    set ce := E37P21.centre (Ln R n) with hce
    have e : ∫ x in E37P21.cubeL (Ln R n), ‖E37P21.periodise (Ln R n) (fun z => c0 (z - ce)) x‖
        = ∫ x in E37P21.cubeL (Ln R n), ‖c0 (x - ce)‖ := by
      refine setIntegral_congr_fun (E37P21.cubeL_measurable _) fun x hx => ?_
      have := (E37P21.periodise_eq_near (Ln_gt n) hR hsupp hx).self_of_nhds
      show ‖_‖ = ‖_‖
      rw [hce, this]
    rw [e]
    have hi : Integrable (fun x => ‖c0 x‖) :=
      (h.1.continuous.norm).integrable_of_hasCompactSupport (compact_of hsupp).norm
    refine (setIntegral_le_integral (hi.comp_sub_right ce)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans (le_of_eq ?_)
    exact integral_sub_right_eq_self (fun x => ‖c0 x‖) ce
  high := fun n j m => by
    set ce := E37P21.centre (Ln R n) with hce
    have e : ∫ x in E37P21.cubeL (Ln R n), ‖Diter j m (E37P21.periodise (Ln R n) (fun z => c0 (z - ce))) x‖^2
        = ∫ x in E37P21.cubeL (Ln R n), ‖Diter j m c0 (x - ce)‖^2 := by
      refine setIntegral_congr_fun (E37P21.cubeL_measurable _) fun x hx => ?_
      have hev : E37P21.periodise (Ln R n) (fun z => c0 (z - ce)) =ᶠ[𝓝 x] fun y => c0 (y - ce) := by
        rw [hce]
        exact E37P21.periodise_eq_near (Ln_gt n) hR hsupp hx
      have h1 := (Diter_congr j hev m).self_of_nhds
      rw [Diter_shift] at h1
      show ‖_‖^2 = ‖_‖^2
      rw [h1]
    rw [e]
    have hi := int_Diter h hsupp j m
    refine (setIntegral_le_integral (hi.comp_sub_right ce)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans (le_of_eq ?_)
    exact integral_sub_right_eq_self (fun x => ‖Diter j m c0 x‖^2) ce
  small := hsmall
  lim := fun x => by
    refine (tendsto_const_nhds (x := c0 x)).congr' ?_
    filter_upwards [(Ln_tendsto R).eventually_gt_atTop (2 * ‖x‖)] with n hn
    have hmem : x + E37P21.centre (Ln R n) ∈ E37P21.cubeL (Ln R n) := by
      intro i
      have h1 := abs_le.1 (E37P21.coord_le x i)
      simp only [PiLp.add_apply, E37P21.centre_apply, Set.mem_Ico]
      constructor <;> linarith [h1.1, h1.2]
    have := (E37P21.periodise_eq_near (Ln_gt n) hR hsupp hmem).self_of_nhds
    rw [this, add_sub_cancel_right]

theorem solution_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (144 * π^2) * ν^4) :
    ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
      NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u c0 ∧ SmoothHalf u ∧ SmoothHalf p ∧
      Clay.NavierStokes.FiniteEnergy u ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖u t x‖^2) ∧ ∫ x, ‖u t x‖^2 ≤ E37P21.energyR3 c0) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖dx (u t) j x‖^2) ∧
        ∫ x, ∑ j, ‖dx (u t) j x‖^2
          ≤ E37P21.gradR3 c0 * Real.exp (3 * (E37P21.energyR3 c0 * E37P21.gradR3 c0) / (512 * π^2 * ν^4 * (1-θ)))) :=
  (approxCompact hR h hsupp hsmall).solution hν hθ hθ1

theorem solR3_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (144 * π^2) * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  obtain ⟨u, p, h1, h2, h3, h4, h5, h6, _⟩ := solution_compact hν hθ hθ1 hR c0 h hsupp hsmall
  exact ⟨u, p, h1, h2, h3, h4, h5, h6⟩

lemma margin_of_strict {P ν : ℝ} (hν : 0 < ν) (hP : 0 ≤ P) (h : P < 144 * π^2 * ν^4) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ P ≤ θ^4 * (144 * π^2) * ν^4 := by
  have hB : 0 < 144 * π^2 * ν^4 := by positivity
  set r := P / (144 * π^2 * ν^4) with hr
  have r0 : 0 ≤ r := div_nonneg hP hB.le
  have r1 : r < 1 := (div_lt_one hB).2 h
  set q := (r + 1) / 2 with hq
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have q1 : q < 1 := by rw [hq]; linarith
  refine ⟨√(√q), Real.sqrt_nonneg _, ?_, ?_⟩
  · have h1 : √q < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]; exact q1
    rw [Real.sqrt_lt' one_pos, one_pow]; exact h1
  · have e : (√(√q))^4 = q := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt q0]
    rw [e, mul_assoc]
    have h2 : P = r * (144 * π^2 * ν^4) := by rw [hr, div_mul_cancel₀ _ hB.ne']
    have h3 : r ≤ q := by rw [hq]; linarith
    calc P = r * (144 * π^2 * ν^4) := h2
      _ ≤ q * (144 * π^2 * ν^4) := mul_le_mul_of_nonneg_right h3 hB.le

theorem solR3_strict {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (c0 : E → E) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 144 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  have hP : 0 ≤ E37P21.energyR3 c0 * E37P21.gradR3 c0 :=
    mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨θ, t0, t1, t2⟩ := margin_of_strict hν hP hsmall
  exact solR3_compact hν t0 t1 hR c0 h hsupp t2

lemma decay_compact {R : ℝ} (hR : 0 ≤ R) {c0 : E → E} (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) :
    Clay.NavierStokes.Decay c0 := by
  intro n K
  have hcd : Continuous (iteratedFDeriv ℝ n c0) := h.1.continuous_iteratedFDeriv (mod_cast le_top)
  have hcs : HasCompactSupport (iteratedFDeriv ℝ n c0) := (compact_of hsupp).iteratedFDeriv n
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcd
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M * (1+R) ^ |K|, fun x => ?_⟩
  have h1 : (0:ℝ) < 1 + ‖x‖ := by positivity
  rw [le_div_iff₀ (Real.rpow_pos_of_pos h1 K)]
  by_cases hx : ‖x‖ ≤ R
  · have h2 : (1+‖x‖) ^ K ≤ (1+R) ^ |K| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (le_abs_self K)).trans
        (Real.rpow_le_rpow h1.le (by linarith) (abs_nonneg K))
    exact mul_le_mul (hM x) h2 (Real.rpow_nonneg h1.le _) hM0
  · have hz : c0 =ᶠ[𝓝 x] fun _ => 0 := by
      have hopen : IsOpen {z : E | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (not_le.1 hx)] with z hz using hsupp z (le_of_lt hz)
    have h3 := (hz.iteratedFDeriv ℝ n).self_of_nhds
    have h4 : iteratedFDeriv ℝ n (fun _ : E => (0:E)) x = 0 := by
      have := congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := E) (F := E) (n := n)) x
      simpa using this
    rw [h3, h4, norm_zero, zero_mul]
    exact mul_nonneg hM0 (Real.rpow_nonneg (by linarith) _)

theorem nonzero_instance {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    ∃ c0 : E → E, SmoothDivFree c0 ∧ (∀ x, 3 ≤ ‖x‖ → c0 x = 0) ∧ (∃ x, c0 x ≠ 0) ∧
      E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (144 * π^2) * ν^4 := by
  let φ : ContDiffBump (0:E) := ⟨1, 2, one_pos, one_lt_two⟩
  set f : E → ℝ := fun x => φ x with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := φ.contDiff
  have hfar : ∀ x : E, 3 ≤ ‖x‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
      have hopen : IsOpen {z : E | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show 2 < ‖x‖ by linarith)] with z hz
      exact φ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
    rw [hz.fderiv_eq]
    simp
  set g : Fin 3 → E → ℝ := fun j x => dx f j x with hg
  have hgs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j) := fun j => E37P21.smooth_dx hfs j
  set v : E → E := fun x => g 1 x • Clay.NavierStokes.e 0 - g 0 x • Clay.NavierStokes.e 1 with hv
  have hvs : ContDiff ℝ (⊤ : ℕ∞) v := ((hgs 1).smul contDiff_const).sub ((hgs 0).smul contDiff_const)
  have hvfar : ∀ x : E, 3 ≤ ‖x‖ → v x = 0 := by
    intro x hx
    have : ∀ j, g j x = 0 := fun j => by
      show fderiv ℝ f x (Clay.NavierStokes.e j) = 0
      rw [hfar x hx]; rfl
    simp [hv, this]
  have hsym : ∀ x, dx (g 1) 0 x = dx (g 0) 1 x := by
    intro x
    have h2 : ContDiffAt ℝ 2 f x := (contDiff_infty.1 hfs 2).contDiffAt
    have hs := h2.isSymmSndFDerivAt (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (((contDiff_infty.1 hfs 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
    have e : ∀ a b : Fin 3, dx (g a) b x
        = fderiv ℝ (fderiv ℝ f) x (Clay.NavierStokes.e b) (Clay.NavierStokes.e a) := by
      intro a b
      show fderiv ℝ (fun y => fderiv ℝ f y (Clay.NavierStokes.e a)) x (Clay.NavierStokes.e b) = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [e, e]
    exact hs _ _
  have hdiv : ∀ x, div v x = 0 := by
    intro x
    have hd : ∀ j, DifferentiableAt ℝ (g j) x := fun j => (E37P21.smooth_diff (hgs j)).differentiableAt
    have e : ∀ j, dx v j x = dx (g 1) j x • Clay.NavierStokes.e 0 - dx (g 0) j x • Clay.NavierStokes.e 1 := by
      intro j
      show fderiv ℝ v x (Clay.NavierStokes.e j) = _
      rw [hv, fderiv_fun_sub ((hd 1).smul_const _) ((hd 0).smul_const _), fderiv_smul_const (hd 1),
        fderiv_smul_const (hd 0)]
      rfl
    unfold Clay.NavierStokes.div
    simp only [comp_eq, e, Fin.sum_univ_three]
    simp [Clay.NavierStokes.e, PiLp.single_apply]
    rw [hsym x]
    ring
  have hvne : ∃ x, v x ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : ∀ x, g 0 x = 0 := by
      intro x
      have h1 := congrArg (fun w : E => w 1) (hc x)
      simp [hv, Clay.NavierStokes.e, PiLp.single_apply] at h1
      exact h1
    set γ : ℝ → ℝ := fun s => f (s • Clay.NavierStokes.e 0) with hγ
    have hγd : ∀ s, HasDerivAt γ 0 s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => s • Clay.NavierStokes.e 0) (Clay.NavierStokes.e 0) s := by
        simpa using (hasDerivAt_id s).smul_const (Clay.NavierStokes.e 0)
      have h2 := ((E37P21.smooth_diff hfs) (s • Clay.NavierStokes.e 0)).hasFDerivAt.comp_hasDerivAt s h1
      refine h2.congr_deriv ?_
      exact h0 (s • Clay.NavierStokes.e 0)
    have hconst := is_const_of_deriv_eq_zero (fun s => (hγd s).differentiableAt) (fun s => (hγd s).deriv) 0 3
    have a0 : γ 0 = 1 := by
      show φ ((0:ℝ) • Clay.NavierStokes.e 0) = 1
      rw [zero_smul]
      exact φ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    have a3 : γ 3 = 0 := by
      show φ ((3:ℝ) • Clay.NavierStokes.e 0) = 0
      refine φ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul]
      simp [Clay.NavierStokes.e, φ]
      norm_num
    rw [a0, a3] at hconst
    exact one_ne_zero hconst
  set P := E37P21.energyR3 v * E37P21.gradR3 v with hP
  have hP0 : 0 ≤ P := mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  set δ := θ * ν / (1 + P) with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos hθ hν) (by linarith)
  have hdx : ∀ j x, dx (fun y => δ • v y) j x = δ • dx v j x := by
    intro j x
    unfold Clay.NavierStokes.dx
    rw [fderiv_fun_const_smul ((E37P21.smooth_diff hvs) x)]
    rfl
  have eE : E37P21.energyR3 (fun y => δ • v y) = δ^2 * E37P21.energyR3 v := by
    unfold E37P21.energyR3
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have eG : E37P21.gradR3 (fun y => δ • v y) = δ^2 * E37P21.gradR3 v := by
    unfold E37P21.gradR3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hdx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨fun y => δ • v y, ⟨hvs.const_smul δ, fun x => ?_⟩, fun x hx => ?_, ?_, ?_⟩
  · have : div (fun y => δ • v y) x = δ * div v x := by
      unfold Clay.NavierStokes.div
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdx, comp_eq, comp_eq, PiLp.smul_apply, smul_eq_mul]
    rw [this, hdiv, mul_zero]
  · simp only [hvfar x hx, smul_zero]
  · obtain ⟨x, hx⟩ := hvne
    exact ⟨x, smul_ne_zero hδ0.ne' hx⟩
  · rw [eE, eG]
    have h1 : δ^2 * E37P21.energyR3 v * (δ^2 * E37P21.gradR3 v) = δ^4 * P := by rw [hP]; ring
    rw [h1]
    have h2 : δ^4 * P = (θ^4 * ν^4) * (P / (1+P)^4) := by
      rw [hδ, div_pow, mul_pow]
      ring
    have h3 : P / (1+P)^4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine le_trans ?_ (le_self_pow₀ (by linarith) (by norm_num : (4:ℕ) ≠ 0))
      linarith
    have h4 : (1:ℝ) ≤ 144 * π^2 := by
      have := Real.pi_gt_three
      nlinarith
    rw [h2]
    calc (θ^4 * ν^4) * (P / (1+P)^4) ≤ (θ^4 * ν^4) * (144 * π^2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
      _ = θ^4 * (144 * π^2) * ν^4 := by ring

theorem nonzero_solution {ν : ℝ} (hν : 0 < ν) : ∃ c0 : E → E, (∃ x, c0 x ≠ 0) ∧ SmoothDivFree c0 ∧
    Clay.NavierStokes.Decay c0 ∧ Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  obtain ⟨c0, h, hsupp, hne, hs⟩ := nonzero_instance (θ := 1/2) hν (by norm_num)
  exact ⟨c0, hne, h, decay_compact (by norm_num) h hsupp,
    solR3_compact hν (by norm_num) (by norm_num) (by norm_num) c0 h hsupp hs⟩

end E37P22

#print axioms E37P22.solution_compact
#print axioms E37P22.solR3_strict
#print axioms E37P22.decay_compact
#print axioms E37P22.nonzero_solution
