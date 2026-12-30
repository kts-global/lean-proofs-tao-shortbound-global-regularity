import E37P21_Physical_v3

set_option autoImplicit false

open MeasureTheory Set
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open scoped BigOperators Real Pointwise

namespace E37P21

lemma dx_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E3 → F) (hg : Differentiable ℝ g)
    (a b : ℝ) (j : Fin 3) (x : E3) :
    dx (fun y => b • g (a • y)) j x = (b * a) • dx g j (a • x) := by
  have h1 : HasFDerivAt (fun y : E3 => a • y) (a • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul a
  have h2 := ((hg (a • x)).hasFDerivAt.comp x h1).const_smul b
  have h3 : HasFDerivAt (fun y => b • g (a • y))
      (b • (fderiv ℝ g (a • x)).comp (a • ContinuousLinearMap.id ℝ E3)) x := h2
  unfold Clay.NavierStokes.dx
  rw [h3.fderiv]
  simp [smul_smul]

lemma smooth_dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E3 → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y => dx g j y) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

lemma smooth_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E3 → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Differentiable ℝ g :=
  hg.differentiable (by simp)

lemma comp_smul (c : ℝ) (v : E3) (j : Fin 3) : comp (c • v) j = c * comp v j := by
  unfold Clay.NavierStokes.comp
  exact real_inner_smul_left _ _ _

lemma div_scale (g : E3 → E3) (hg : Differentiable ℝ g) (a b : ℝ) (x : E3) :
    div (fun y => b • g (a • y)) x = (b * a) * div g (a • x) := by
  unfold Clay.NavierStokes.div
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dx_scale g hg, comp_smul]

lemma advect_scale (g : E3 → E3) (hg : Differentiable ℝ g) (a : ℝ) (x : E3) :
    advect (fun y => a • g (a • y)) x = (a ^ 3) • advect g (a • x) := by
  unfold Clay.NavierStokes.advect
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dx_scale g hg, comp_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma lap_scale (g : E3 → E3) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a : ℝ) (x : E3) :
    lap (fun y => a • g (a • y)) x = (a ^ 3) • lap g (a • x) := by
  unfold Clay.NavierStokes.lap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun y => dx (fun z => a • g (a • z)) j y) = fun y => (a * a) • (fun w => dx g j w) (a • y) := by
    funext y
    exact dx_scale g (smooth_diff hg) a a j y
  rw [e, dx_scale (fun w => dx g j w) (smooth_diff (smooth_dx hg j))]
  congr 1
  ring

lemma grad_scale (q : E3 → ℝ) (hq : Differentiable ℝ q) (a : ℝ) (x : E3) :
    grad (fun y => (a ^ 2) • q (a • y)) x = (a ^ 3) • grad q (a • x) := by
  unfold Clay.NavierStokes.grad
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_scale q hq, smul_eq_mul, smul_smul]
  congr 1

def cubeL (L : ℝ) : Set E3 := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) L}

def PerL (L : ℝ) {α : Type*} (g : E3 → α) : Prop := ∀ (j : Fin 3) (x : E3), g (x + L • Clay.NavierStokes.e j) = g x

def SolPer (L ν : ℝ) (u0 : E3 → E3) : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
    NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u u0 ∧
    (∀ t : ℝ, 0 ≤ t → PerL L (u t)) ∧ (∀ t : ℝ, 0 ≤ t → PerL L (p t)) ∧ SmoothHalf u ∧ SmoothHalf p

lemma cubeL_eq {L : ℝ} (hL : 0 < L) : cubeL L = L • E34P4.cube := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  unfold cubeL E34P4.cube
  simp only [Set.mem_setOf_eq, Set.mem_Ico, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [le_inv_mul_iff₀ hL, inv_mul_lt_iff₀ hL, mul_zero, mul_one]

lemma cube_scale_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} (hL : 0 < L)
    (f : E3 → F) : ∫ x in E34P4.cube, f (L • x) = (L ^ 3)⁻¹ • ∫ x in cubeL L, f x := by
  rw [Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) f E34P4.cube hL, ← cubeL_eq hL,
    finrank_euclideanSpace_fin]

section Slices
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E3 → F}

lemma slice_x (hu : SmoothHalf u) {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ (⊤ : ℕ∞) (u t) := by
  have h := ContDiffOn.comp_contDiff (f := fun x : E3 => (t, x)) hu
    (contDiff_const.prodMk contDiff_id) (fun _ => ht)
  exact h

lemma slice_t (hu : SmoothHalf u) (y : E3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s y) (derivWithin (fun s => u s y) (Ici 0) t) (Ici 0) t := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => u s y) (Ici 0) := by
    have := ContDiffOn.comp (g := fun z : ℝ × E3 => u z.1 z.2) (f := fun s : ℝ => (s, y)) (s := Ici (0:ℝ)) hu
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => hs)
    exact this
  exact (h.differentiableOn (by simp) t ht).hasDerivWithinAt

end Slices

theorem sol_of_unit {L ν : ℝ} (hL : 0 < L) (c : E3 → E3)
    (h : Clay.NavierStokes.SolTorus ν (fun x => L • c (L • x)) zeroForce) : SolPer L ν c := by
  obtain ⟨u, p, hns, hdiv, hinit, hpu, hpp, hsu, hsp⟩ := h
  set a : ℝ := L⁻¹ with ha
  have haL : a * L = 1 := inv_mul_cancel₀ hL.ne'
  have hLa : L * a = 1 := mul_inv_cancel₀ hL.ne'
  have ha2 : (0:ℝ) ≤ a ^ 2 := sq_nonneg a
  refine ⟨fun t x => a • u (a ^ 2 * t) (a • x), fun t x => (a ^ 2) • p (a ^ 2 * t) (a • x),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have hT : 0 ≤ a ^ 2 * t := mul_nonneg ha2 ht
    have hus := slice_x hsu hT
    have hps := slice_x hsp hT
    have hm : HasDerivWithinAt (fun s : ℝ => a ^ 2 * s) (a ^ 2) (Ici 0) t := by
      simpa using ((hasDerivWithinAt_id t (Ici (0:ℝ))).const_mul (a ^ 2))
    have hmaps : MapsTo (fun s : ℝ => a ^ 2 * s) (Ici 0) (Ici 0) := fun s hs => mul_nonneg ha2 hs
    have h1 := (slice_t hsu (a • x) hT).scomp t hm hmaps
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
    rw [h3, e1, e2, e3, ← smul_add, h0, smul_sub, smul_comm]
  · intro t ht x
    have hT : 0 ≤ a ^ 2 * t := mul_nonneg ha2 ht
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
  · have hmaps : MapsTo (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) Clay.NavierStokes.halfSpace
        Clay.NavierStokes.halfSpace := fun z hz => mul_nonneg ha2 hz
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul a)
    exact (ContDiffOn.comp (g := fun z : ℝ × E3 => u z.1 z.2) hsu hlin.contDiffOn hmaps).const_smul a
  · have hmaps : MapsTo (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) Clay.NavierStokes.halfSpace
        Clay.NavierStokes.halfSpace := fun z hz => mul_nonneg ha2 hz
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => (a ^ 2 * z.1, a • z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul a)
    exact (ContDiffOn.comp (g := fun z : ℝ × E3 => p z.1 z.2) hsp hlin.contDiffOn hmaps).const_smul (a ^ 2)

noncomputable def meanL (L : ℝ) (c : E3 → E3) : E3 := (L ^ 3)⁻¹ • ∫ x in cubeL L, c x
noncomputable def physEL (L : ℝ) (c : E3 → E3) : ℝ := ∫ x in cubeL L, ‖c x - meanL L c‖ ^ 2
noncomputable def physGL (L : ℝ) (c : E3 → E3) : ℝ := ∑ j, ∫ x in cubeL L, ‖dx c j x‖ ^ 2

lemma meanOf_eq {f : E3 → E3} (hf : Continuous f) : E34P4.meanOf f = ∫ x in E34P4.cube, f x := by
  ext a
  have h := (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).integral_comp_comm (cube_integrable f hf)
  show ∫ x in E34P4.cube, f x a = (∫ x in E34P4.cube, f x) a
  exact h

theorem region_any_period {L ν : ℝ} (hL : 0 < L) (hν : 0 < ν) (c : E3 → E3) (h1 : SmoothDivFree c)
    (h2 : PerL L c) (hsmall : physEL L c * physGL L c ≤ 144 * π ^ 2 * ν ^ 4) : SolPer L ν c := by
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
  have hE : physE c1 = L⁻¹ * physEL L c := by
    unfold physE physEL
    rw [hmean]
    have e : ∀ x, ‖c1 x - L • meanL L c‖ ^ 2 = L ^ 2 * (fun y => ‖c y - meanL L c‖ ^ 2) (L • x) := by
      intro x
      show ‖L • c (L • x) - L • meanL L c‖ ^ 2 = L ^ 2 * ‖c (L • x) - meanL L c‖ ^ 2
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    rw [integral_const_mul, cube_scale_integral hL (fun y => ‖c y - meanL L c‖ ^ 2), smul_eq_mul]
    have hne := hL.ne'
    field_simp
  have hG : physG c1 = L * physGL L c := by
    unfold physG physGL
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
  refine sol_of_unit hL c (region_physical hν c1 h1' h2' ?_)
  have e : physE c1 * physG c1 = physEL L c * physGL L c := by
    rw [hE, hG]
    have hne := hL.ne'
    field_simp
  rw [e]
  exact hsmall

end E37P21

#print axioms E37P21.sol_of_unit
#print axioms E37P21.region_any_period
