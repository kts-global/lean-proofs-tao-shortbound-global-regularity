import E37P21_Expand_v2

set_option autoImplicit false

open MeasureTheory Set Metric
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open scoped BigOperators Real Topology

namespace E37P21

lemma integral_dx_zero_unit (G : E3 → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hp : PerL 1 G) (j : Fin 3) :
    ∫ x in E34P4.cube, dx G j x = 0 := by
  set v : E3 → E3 := fun x => G x • Clay.NavierStokes.e 0 with hv
  have hsm : E34P6K10.SmP v := by
    refine ⟨hG.smul contDiff_const, fun x i => ?_⟩
    have h := hp i x
    rw [one_smul] at h
    show G (x + Clay.NavierStokes.e i) • Clay.NavierStokes.e 0 = G x • Clay.NavierStokes.e 0
    rw [h]
  have h0 := E34P6K10.coeff_Dj v hsm j 0 0
  have h1 : (2 * (π:ℂ) * Complex.I * (((0 : OpenObligations.Torus.Mode) j : ℤ) : ℂ)) = 0 := by simp
  rw [h1, zero_mul] at h0
  have h2 : OpenObligations.Torus.coeff (E34P6K10.Dj j v) 0 0
      = ∫ x in E34P4.cube, ((E34P6K10.Dj j v x 0 : ℝ) : ℂ) := by
    unfold OpenObligations.Torus.coeff
    show ∫ x in E34P4.cube, _ = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp
  rw [h2, integral_complex_ofReal] at h0
  have h3 : ∀ x, E34P6K10.Dj j v x 0 = dx G j x := by
    intro x
    have hd : HasFDerivAt v ((fderiv ℝ G x).smulRight (Clay.NavierStokes.e 0)) x :=
      ((smooth_diff hG) x).hasFDerivAt.smul_const _
    show fderiv ℝ v x (EuclideanSpace.single j 1) 0 = fderiv ℝ G x (Clay.NavierStokes.e j)
    rw [hd.fderiv]
    simp [Clay.NavierStokes.e, PiLp.single_apply]
  simp_rw [h3] at h0
  exact_mod_cast h0

lemma integral_dx_zero {L : ℝ} (hL : 0 < L) (F : E3 → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hp : PerL L F)
    (j : Fin 3) : ∫ x in cubeL L, dx F j x = 0 := by
  set G : E3 → ℝ := fun y => (1:ℝ) • F (L • y) with hG
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := (hF.comp (contDiff_id.const_smul L)).const_smul (1:ℝ)
  have hGp : PerL 1 G := by
    intro i x
    show (1:ℝ) • F (L • (x + (1:ℝ) • Clay.NavierStokes.e i)) = (1:ℝ) • F (L • x)
    rw [one_smul (M := ℝ) (Clay.NavierStokes.e i), smul_add, hp i]
  have h := integral_dx_zero_unit G hGs hGp j
  have e : ∀ x, dx G j x = (fun y => L • dx F j y) (L • x) := by
    intro x
    rw [hG, dx_scale F (smooth_diff hF), one_mul]
  simp_rw [e] at h
  rw [cube_scale_integral hL (fun y => L • dx F j y), integral_smul, smul_smul, smul_eq_mul] at h
  have hne : (L ^ 3)⁻¹ * L ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 3 hL.ne')) hL.ne'
  exact (mul_eq_zero.1 h).resolve_left hne

lemma cubeL_bounded (L : ℝ) : cubeL L ⊆ closedBall (0 : E3) (Real.sqrt 3 * |L|) := by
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

lemma cubeL_finite (L : ℝ) : IsFiniteMeasure (volume.restrict (cubeL L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (cubeL_bounded L))
    (isCompact_closedBall (0:E3) (Real.sqrt 3 * |L|)).measure_lt_top

lemma inner_dx {f g : E3 → E3} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin 3) (x : E3) :
    dx (fun y => inner ℝ (f y) (g y)) j x = inner ℝ (f x) (dx g j x) + inner ℝ (dx f j x) (g x) := by
  unfold Clay.NavierStokes.dx
  exact fderiv_inner_apply ℝ (hf x) (hg x) _

lemma mul_dx {f g : E3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin 3) (x : E3) :
    dx (fun y => f y * g y) j x = f x * dx g j x + g x * dx f j x := by
  unfold Clay.NavierStokes.dx
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp

lemma smooth_comp {g : E3 → E3} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => comp (g y) i) := by
  unfold Clay.NavierStokes.comp
  exact hg.inner ℝ contDiff_const

lemma dx_comp {g : E3 → E3} (hg : Differentiable ℝ g) (i j : Fin 3) (x : E3) :
    dx (fun y => comp (g y) i) j x = comp (dx g j x) i := by
  unfold Clay.NavierStokes.comp
  rw [inner_dx hg (differentiable_const _)]
  have : dx (fun _ : E3 => Clay.NavierStokes.e i) j x = 0 := by
    unfold Clay.NavierStokes.dx
    simp
  rw [this, inner_zero_right, zero_add]

lemma dx_perL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} {g : E3 → F} (hp : PerL L g)
    (j : Fin 3) : PerL L (fun y => dx g j y) := by
  intro i x
  have h : (fun y => g (y + L • Clay.NavierStokes.e i)) = g := funext (hp i)
  show dx g j (x + L • Clay.NavierStokes.e i) = dx g j x
  unfold Clay.NavierStokes.dx
  rw [← fderiv_comp_add_right, h]

lemma spatial_identity {L ν : ℝ} (hL : 0 < L) (w : E3 → E3) (q : E3 → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hpw : PerL L w) (hpq : PerL L q)
    (hdiv : ∀ x, div w x = 0) :
    ∫ x in cubeL L, inner ℝ (w x) (ν • lap w x - grad q x - advect w x)
      = -ν * ∑ j, ∫ x in cubeL L, ‖dx w j x‖ ^ 2 := by
  have hwd := smooth_diff hw
  have hqd := smooth_diff hq
  set F1 : Fin 3 → E3 → ℝ := fun j y => inner ℝ (w y) (dx w j y) with hF1
  set F2 : Fin 3 → E3 → ℝ := fun j y => q y * comp (w y) j with hF2
  set F3 : Fin 3 → E3 → ℝ := fun j y => inner ℝ (w y) (w y) * comp (w y) j with hF3
  have s1 : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F1 j) := fun j => hw.inner ℝ (smooth_dx hw j)
  have s2 : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F2 j) := fun j => hq.mul (smooth_comp hw j)
  have s3 : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F3 j) := fun j => (hw.inner ℝ hw).mul (smooth_comp hw j)
  have p1 : ∀ j, PerL L (F1 j) := fun j i x => by
    have a := hpw i x
    have b := dx_perL hpw j i x
    simp only [hF1, a, b]
  have p2 : ∀ j, PerL L (F2 j) := fun j i x => by simp only [hF2, hpq i x, hpw i x]
  have p3 : ∀ j, PerL L (F3 j) := fun j i x => by simp only [hF3, hpw i x]
  have hpt : ∀ x, inner ℝ (w x) (ν • lap w x - grad q x - advect w x)
      = ν * (∑ j, dx (F1 j) j x) - ν * (∑ j, ‖dx w j x‖ ^ 2)
        - (∑ j, dx (F2 j) j x) - (1/2) * (∑ j, dx (F3 j) j x) := by
    intro x
    have hd0 : ∑ j, comp (dx w j x) j = 0 := hdiv x
    have a1 : ∑ j, dx (F1 j) j x = inner ℝ (w x) (lap w x) + ∑ j, ‖dx w j x‖ ^ 2 := by
      unfold Clay.NavierStokes.lap
      rw [inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hF1, inner_dx hwd (smooth_diff (smooth_dx hw j)), real_inner_self_eq_norm_sq]
    have a2 : ∑ j, dx (F2 j) j x = inner ℝ (w x) (grad q x) := by
      have e : ∀ j, dx (F2 j) j x = q x * comp (dx w j x) j + comp (w x) j * dx q j x := by
        intro j
        rw [hF2, mul_dx hqd (smooth_diff (smooth_comp hw j)), dx_comp hwd]
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd0, mul_zero, zero_add]
      unfold Clay.NavierStokes.grad
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_comm]
      rfl
    have a3 : ∑ j, dx (F3 j) j x = 2 * inner ℝ (w x) (advect w x) := by
      have e : ∀ j, dx (F3 j) j x = inner ℝ (w x) (w x) * comp (dx w j x) j
          + 2 * (comp (w x) j * inner ℝ (w x) (dx w j x)) := by
        intro j
        rw [hF3, mul_dx (smooth_diff (hw.inner ℝ hw)) (smooth_diff (smooth_comp hw j)), dx_comp hwd,
          inner_dx hwd hwd, real_inner_comm (w x) (dx w j x)]
        ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd0, mul_zero, zero_add]
      unfold Clay.NavierStokes.advect
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
    rw [a1, a2, a3, inner_sub_right, inner_sub_right, real_inner_smul_right]
    ring
  have hfin := cubeL_finite L
  have i1 : ∀ j, IntegrableOn (fun x => dx (F1 j) j x) (cubeL L) := fun j =>
    cubeL_integrable _ (smooth_dx (s1 j) j).continuous
  have i2 : ∀ j, IntegrableOn (fun x => dx (F2 j) j x) (cubeL L) := fun j =>
    cubeL_integrable _ (smooth_dx (s2 j) j).continuous
  have i3 : ∀ j, IntegrableOn (fun x => dx (F3 j) j x) (cubeL L) := fun j =>
    cubeL_integrable _ (smooth_dx (s3 j) j).continuous
  have i4 : ∀ j, IntegrableOn (fun x => ‖dx w j x‖ ^ 2) (cubeL L) := fun j =>
    cubeL_integrable _ ((smooth_dx hw j).continuous.norm.pow 2)
  have z1 : ∫ x in cubeL L, ∑ j, dx (F1 j) j x = 0 := by
    rw [integral_finsetSum _ fun j _ => i1 j]
    exact Finset.sum_eq_zero fun j _ => integral_dx_zero hL _ (s1 j) (p1 j) j
  have z2 : ∫ x in cubeL L, ∑ j, dx (F2 j) j x = 0 := by
    rw [integral_finsetSum _ fun j _ => i2 j]
    exact Finset.sum_eq_zero fun j _ => integral_dx_zero hL _ (s2 j) (p2 j) j
  have z3 : ∫ x in cubeL L, ∑ j, dx (F3 j) j x = 0 := by
    rw [integral_finsetSum _ fun j _ => i3 j]
    exact Finset.sum_eq_zero fun j _ => integral_dx_zero hL _ (s3 j) (p3 j) j
  have j1 : IntegrableOn (fun x => ν * ∑ j, dx (F1 j) j x) (cubeL L) :=
    (integrable_finsetSum _ fun j _ => i1 j).const_mul ν
  have j4 : IntegrableOn (fun x => ν * ∑ j, ‖dx w j x‖ ^ 2) (cubeL L) :=
    (integrable_finsetSum _ fun j _ => i4 j).const_mul ν
  have j2 : IntegrableOn (fun x => ∑ j, dx (F2 j) j x) (cubeL L) := integrable_finsetSum _ fun j _ => i2 j
  have j3 : IntegrableOn (fun x => (1/2 : ℝ) * ∑ j, dx (F3 j) j x) (cubeL L) :=
    (integrable_finsetSum _ fun j _ => i3 j).const_mul (1/2)
  have k1 : IntegrableOn (fun x => ν * ∑ j, dx (F1 j) j x - ν * ∑ j, ‖dx w j x‖ ^ 2) (cubeL L) := j1.sub j4
  have k2 : IntegrableOn (fun x => ν * ∑ j, dx (F1 j) j x - ν * ∑ j, ‖dx w j x‖ ^ 2
      - ∑ j, dx (F2 j) j x) (cubeL L) := k1.sub j2
  simp_rw [hpt]
  rw [integral_sub k2 j3, integral_sub k1 j2, integral_sub j1 j4, integral_const_mul,
    integral_const_mul, integral_const_mul, z1, z2, z3, integral_finsetSum _ fun j _ => i4 j]
  ring

noncomputable def eL (L : ℝ) (w : E3 → E3) : ℝ := ∫ x in cubeL L, ‖w x‖ ^ 2
noncomputable def dL (L : ℝ) (w : E3 → E3) : ℝ := ∑ j, ∫ x in cubeL L, ‖dx w j x‖ ^ 2

lemma halfSpace_eq : (Clay.NavierStokes.halfSpace : Set (ℝ × E3)) = Ici (0:ℝ) ×ˢ univ := by
  ext z; simp [Clay.NavierStokes.halfSpace]

lemma halfSpace_unique : UniqueDiffOn ℝ (Clay.NavierStokes.halfSpace : Set (ℝ × E3)) := by
  rw [halfSpace_eq]
  exact (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ

lemma dx_slice {u : ℝ → E3 → E3} (hu : SmoothHalf u) {s : ℝ} (hs : 0 ≤ s) (j : Fin 3) (x : E3) :
    dx (u s) j x = fderivWithin ℝ (fun z : ℝ × E3 => u z.1 z.2) Clay.NavierStokes.halfSpace (s, x)
      (0, Clay.NavierStokes.e j) := by
  have hmem : (s, x) ∈ (Clay.NavierStokes.halfSpace : Set (ℝ × E3)) := hs
  have hd := ((hu.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
  have hf : HasFDerivAt (fun y : E3 => (s, y))
      ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have h := hd.comp x (hf.hasFDerivWithinAt (s := univ)) (fun y _ => hs)
  have h' := hasFDerivWithinAt_univ.mp h
  unfold Clay.NavierStokes.dx
  have e : u s = (fun z : ℝ × E3 => u z.1 z.2) ∘ fun y => (s, y) := rfl
  rw [e, h'.fderiv]
  simp

theorem energy_equality {L ν : ℝ} (hL : 0 < L) (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ)
    (hns : NSEq ν u p zeroForce) (hdiv : Clay.NavierStokes.DivFree u)
    (hpu : ∀ t : ℝ, 0 ≤ t → PerL L (u t)) (hpp : ∀ t : ℝ, 0 ≤ t → PerL L (p t))
    (hsu : SmoothHalf u) (hsp : SmoothHalf p) {T : ℝ} (hT : 0 ≤ T) :
    eL L (u T) + 2 * ν * ∫ s in (0:ℝ)..T, dL L (u s) = eL L (u 0) := by
  set U : ℝ × E3 → E3 := fun z => u z.1 z.2 with hU
  set K : Set E3 := closedBall (0 : E3) (Real.sqrt 3 * |L|) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hsub : cubeL L ⊆ K := cubeL_bounded L
  have hfin := cubeL_finite L
  have haeK : ∀ᵐ x ∂(volume.restrict (cubeL L)), x ∈ K := by
    filter_upwards [ae_restrict_mem (cubeL_measurable L)] with x hx using hsub hx
  have hUc : ContinuousOn U Clay.NavierStokes.halfSpace := hsu.continuousOn
  have hDc : ContinuousOn (fun z => fderivWithin ℝ U Clay.NavierStokes.halfSpace z)
      Clay.NavierStokes.halfSpace :=
    hsu.continuousOn_fderivWithin halfSpace_unique (by simp)
  have hslice : ∀ s, 0 ≤ s → Continuous (u s) := fun s hs => (slice_x hsu hs).continuous

  have hEc : ContinuousOn (fun s => eL L (u s)) (Icc 0 T) := by
    have hc : IsCompact (Icc (0:ℝ) T ×ˢ K) := isCompact_Icc.prod hKc
    have hm : Icc (0:ℝ) T ×ˢ K ⊆ Clay.NavierStokes.halfSpace := fun z hz => hz.1.1
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hUc.mono hm)
    intro s hs
    refine continuousWithinAt_of_dominated (bound := fun _ => C ^ 2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((hslice r hr.1).norm.pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [haeK] with x hx
      have h := hC (r, x) ⟨hr, hx⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 : ContinuousOn (fun r => U (r, x)) (Icc 0 T) :=
        hUc.comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr.1)
      exact ((h1.norm.pow 2) s hs)

  have hdx : ∀ j, ContinuousOn (fun s => ∫ x in cubeL L, ‖dx (u s) j x‖ ^ 2) (Icc 0 T) := by
    intro j
    have hc : IsCompact (Icc (0:ℝ) T ×ˢ K) := isCompact_Icc.prod hKc
    have hm : Icc (0:ℝ) T ×ˢ K ⊆ Clay.NavierStokes.halfSpace := fun z hz => hz.1.1
    have hg : ContinuousOn (fun z => fderivWithin ℝ U Clay.NavierStokes.halfSpace z (0, Clay.NavierStokes.e j))
        Clay.NavierStokes.halfSpace := hDc.clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hg.mono hm)
    intro s hs
    refine continuousWithinAt_of_dominated (bound := fun _ => C ^ 2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (((smooth_dx (slice_x hsu hr.1) j).continuous.norm.pow 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [haeK] with x hx
      have h := hC (r, x) ⟨hr, hx⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), dx_slice hsu hr.1]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 : ContinuousOn (fun r => fderivWithin ℝ U Clay.NavierStokes.halfSpace (r, x)
          (0, Clay.NavierStokes.e j)) (Icc 0 T) :=
        hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hr.1)
      have h2 : ContinuousOn (fun r => ‖dx (u r) j x‖ ^ 2) (Icc 0 T) :=
        (h1.norm.pow 2).congr fun r hr => by rw [dx_slice hsu hr.1]; rfl
      exact h2 s hs
  have hDisc : ContinuousOn (fun s => dL L (u s)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => hdx j

  have hder : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (fun r => eL L (u r)) (-(2 * ν * dL L (u s))) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    set I : Set ℝ := Ioo (s/2) (2*s) with hI
    have hIn : I ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    set D : ℝ → E3 → E3 := fun r x => fderivWithin ℝ U Clay.NavierStokes.halfSpace (r, x) (1, 0) with hD
    have hDt : ∀ r, 0 < r → ∀ x, HasDerivAt (fun τ => u τ x) (D r x) r := by
      intro r hr x
      have hmem : (r, x) ∈ (Clay.NavierStokes.halfSpace : Set (ℝ × E3)) := hr.le
      have hd := ((hsu.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
      have hf : HasDerivAt (fun τ : ℝ => (τ, x)) ((1:ℝ), (0:E3)) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
      have h := hd.comp_hasDerivWithinAt (f := fun τ : ℝ => (τ, x)) r
        (hf.hasDerivWithinAt (s := Ici 0)) (fun τ hτ => hτ)
      exact h.hasDerivAt (Ici_mem_nhds hr)
    have hgD : ContinuousOn (fun z => fderivWithin ℝ U Clay.NavierStokes.halfSpace z (1, 0))
        Clay.NavierStokes.halfSpace := hDc.clm_apply continuousOn_const
    have hc : IsCompact (Icc (s/2) (2*s) ×ˢ K) := isCompact_Icc.prod hKc
    have hm : Icc (s/2) (2*s) ×ˢ K ⊆ Clay.NavierStokes.halfSpace := fun z hz =>
      le_trans (by linarith) hz.1.1
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hgD.mono hm)
    obtain ⟨C0, hC0⟩ := hc.exists_bound_of_continuousOn (hUc.mono hm)
    have hDcont : ∀ r, 0 ≤ r → Continuous (D r) := fun r hr =>
      hgD.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hr)
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (cubeL L))
      (F := fun r x => ‖u r x‖ ^ 2) (F' := fun r x => 2 * inner ℝ (u r x) (D r x)) (x₀ := s)
      (s := I) (bound := fun _ => 2 * (C0 * C)) hIn
      (by
        filter_upwards [hIn] with r hr
        have hr0 : 0 ≤ r := le_trans (by linarith) hr.1.le
        exact ((hslice r hr0).norm.pow 2).aestronglyMeasurable)
      (cubeL_integrable _ ((hslice s hs0.le).norm.pow 2))
      (((continuous_const.mul ((hslice s hs0.le).inner (hDcont s hs0.le)))).aestronglyMeasurable)
      (by
        filter_upwards [haeK] with x hx r hr
        have hr' : (r, x) ∈ Icc (s/2) (2*s) ×ˢ K := ⟨⟨hr.1.le, hr.2.le⟩, hx⟩
        have h1 : ‖u r x‖ ≤ C0 := hC0 (r, x) hr'
        have h2 : ‖D r x‖ ≤ C := hC (r, x) hr'
        have h3 := norm_inner_le_norm (𝕜 := ℝ) (u r x) (D r x)
        rw [norm_mul, Real.norm_two]
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) zero_le_two
        exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
      (integrable_const _)
      (by
        refine Filter.Eventually.of_forall fun x r hr => ?_
        have hr0 : 0 < r := lt_trans (by linarith) hr.1
        exact (hDt r hr0 x).norm_sq)
    have hval : ∫ x in cubeL L, 2 * inner ℝ (u s x) (D s x) = -(2 * ν * dL L (u s)) := by
      have e : ∀ x, D s x = ν • lap (u s) x - grad (p s) x - advect (u s) x := by
        intro x
        have h1 := hns s hs0.le x
        have h2 : derivWithin (fun τ => u τ x) (Ici 0) s = D s x :=
          (hDt s hs0 x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici (0:ℝ)) s hs0.le)
        simp only [Clay.NavierStokes.zeroForce, add_zero] at h1
        rw [h2] at h1
        exact eq_sub_of_add_eq h1
      simp_rw [e]
      rw [integral_const_mul, spatial_identity hL (u s) (p s) (slice_x hsu hs0.le) (slice_x hsp hs0.le)
        (hpu s hs0.le) (hpp s hs0.le) (hdiv s hs0.le)]
      unfold dL
      ring
    have := hmain.2
    rw [hval] at this
    exact this
  have hint : IntervalIntegrable (fun s => -(2 * ν * dL L (u s))) volume 0 T :=
    ((continuousOn_const.mul hDisc).neg).intervalIntegrable_of_Icc hT
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hEc hder hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  linarith

theorem uniform_bounds {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (c0 : E3 → E3) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (hsmall : energyR3 c0 * gradR3 c0 ≤ 144 * π ^ 2 * ν ^ 4)
    {L : ℝ} (hL : 2 * R < L) :
    ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
      NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧
      Initial u (periodise L (fun z => c0 (z - centre L))) ∧
      (∀ t : ℝ, 0 ≤ t → PerL L (u t)) ∧ (∀ t : ℝ, 0 ≤ t → PerL L (p t)) ∧ SmoothHalf u ∧ SmoothHalf p ∧
      (∀ x ∈ cubeL L, u 0 x = c0 (x - centre L)) ∧
      ∀ t : ℝ, 0 ≤ t → eL L (u t) + 2 * ν * ∫ s in (0:ℝ)..t, dL L (u s) ≤ energyR3 c0 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hsm, hper, hE, hG⟩ := centred_facts hL hR hsupp h
  set c := periodise L (fun z => c0 (z - centre L)) with hc
  have hsol : SolPer L ν c := by
    refine region_any_period hL0 hν c hsm hper (le_trans ?_ hsmall)
    rw [hG]
    refine mul_le_mul_of_nonneg_right (le_trans (var_le hL0 c hsm.1.continuous) (le_of_eq hE)) ?_
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  obtain ⟨u, p, hns, hdiv, hinit, hpu, hpp, hsu, hsp⟩ := hsol
  have h0 : ∀ x ∈ cubeL L, u 0 x = c0 (x - centre L) := fun x hx => by
    rw [hinit x]
    exact (periodise_eq_near hL hR hsupp hx).self_of_nhds
  refine ⟨u, p, hns, hdiv, hinit, hpu, hpp, hsu, hsp, h0, fun t ht => ?_⟩
  rw [energy_equality hL0 u p hns hdiv hpu hpp hsu hsp ht]
  unfold eL
  rw [show (fun x => ‖u 0 x‖ ^ 2) = fun x => ‖c x‖ ^ 2 from funext fun x => by rw [hinit x], hE]

end E37P21

#print axioms E37P21.integral_dx_zero
#print axioms E37P21.energy_equality
#print axioms E37P21.uniform_bounds
