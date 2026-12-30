import E37P20_Physical_v1

set_option autoImplicit false

open OpenObligations.Torus OpenObligations.Torus.Energy MeasureTheory
open scoped BigOperators Real

namespace E37P21

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev R3 := Fin 3 → ℝ

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma cube_to_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) :
    ∫ x in E34P4.cube, f x = ∫ y in Set.Icc (0 : R3) 1, f (WithLp.toLp 2 y) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : E3 → R3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have hset : E34P4.cube = (WithLp.ofLp : E3 → R3) ⁻¹' (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x; simp [E34P4.cube, Set.mem_pi]
  have h2 := hmp.setIntegral_preimage_emb hemb (fun y : R3 => f (WithLp.toLp 2 y))
    (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1)
  have hae : (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) =ᵐ[volume] Set.Icc (0 : R3) 1 := by
    rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
  rw [hset]
  simp only [WithLp.toLp_ofLp] at h2
  rw [h2]
  exact setIntegral_congr_set hae

theorem parseval_comp (v : E3 → E3) (hv : E34P6K10.SmP v) (a : Fin 3) :
    HasSum (fun n : Mode => ‖coeff v n a‖ ^ 2) (∫ x in E34P4.cube, (v x a) ^ 2) := by
  set F := E34P6K10.Fc v hv a with hF
  set g := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin 3))) ℂ F with hg
  have hae : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume] F := ContinuousMap.coeFn_toLp _ _
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff g
  have hc : ∀ n, UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin 3) → ℂ) n = coeff v n a := by
    intro n
    rw [← E34P6K10.mFourierCoeff_Fc v hv a n, ← hF]
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  have hi : ∫ t, ‖(g : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 = ∫ x in E34P4.cube, (v x a) ^ 2 := by
    have h1 : ∫ t, ‖(g : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [ht]
    set h : UnitAddTorus (Fin 3) → ℂ := fun t => ((‖F t‖ ^ 2 : ℝ) : ℂ) with hh
    have h2 : UnitAddTorus.mFourierCoeff h (0 : Mode) = ∫ t, h t := by
      unfold UnitAddTorus.mFourierCoeff
      simp [UnitAddTorus.mFourier_zero]
    have h3 := UnitAddTorus.mFourierCoeff_eq_integral h (0 : Mode) (0 : R3)
    rw [h1]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    show ∫ t, h t = _
    rw [← h2, h3, cube_to_box]
    have hset : {x : R3 | ∀ i, x i ∈ Set.Ioc ((0 : R3) i) ((0 : R3) i + 1)}
        = Set.pi Set.univ (fun i => Set.Ioc ((0 : R3) i) ((1 : R3) i)) := by
      ext x; simp [Set.mem_pi]
    have hae' : (Set.pi Set.univ fun i => Set.Ioc ((0 : R3) i) ((1 : R3) i)) =ᵐ[volume] Set.Icc (0 : R3) 1 := by
      rw [volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
    rw [hset, setIntegral_congr_set hae']
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    have e2 : F (fun i => ((y i : ℝ) : UnitAddCircle)) = ((E34P6K10.gF v a y : ℝ) : ℂ) :=
      E34P6K10.Fc_pr v hv a y
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul, hh, e2]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hi] at hP
  simpa only [hc] using hP

lemma cube_finite : IsFiniteMeasure (volume.restrict E34P4.cube) :=
  ⟨by simp [E34P4.cube_vol]⟩

lemma cube_sub_box : E34P4.cube ⊆ (fun y : R3 => WithLp.toLp 2 y) '' Set.Icc (0 : R3) 1 := by
  intro x hx
  refine ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩, by simp⟩

lemma cube_integrable {F : Type*} [NormedAddCommGroup F] (f : E3 → F) (hf : Continuous f) :
    IntegrableOn f E34P4.cube := by
  have hc : IsCompact ((fun y : R3 => WithLp.toLp 2 y) '' Set.Icc (0 : R3) 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  exact (hf.continuousOn.integrableOn_compact hc).mono_set cube_sub_box

lemma normSq_comp (w : E3) : ‖w‖ ^ 2 = ∑ a, (w a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma parseval_vec (v : E3 → E3) (hv : E34P6K10.SmP v) :
    HasSum (fun n : Mode => ∑ a, ‖coeff v n a‖ ^ 2) (∫ x in E34P4.cube, ‖v x‖ ^ 2) := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun a _ => parseval_comp v hv a
  have hc : Continuous v := hv.1.continuous
  have e : ∫ x in E34P4.cube, ‖v x‖ ^ 2 = ∑ a, ∫ x in E34P4.cube, (v x a) ^ 2 := by
    rw [← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x => normSq_comp (v x))
    · intro a _
      exact cube_integrable _ (((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp hc).pow 2)
  rw [e]
  exact h

noncomputable def physE (c : E3 → E3) : ℝ := ∫ x in E34P4.cube, ‖c x - E34P4.meanOf c‖ ^ 2

noncomputable def physG (c : E3 → E3) : ℝ := ∑ j, ∫ x in E34P4.cube, ‖Clay.NavierStokes.dx c j x‖ ^ 2

lemma shift_smP {c : E3 → E3} (h1 : Clay.NavierStokes.SmoothDivFree c)
    (h2 : Clay.NavierStokes.PeriodicDatum c) : E34P6K10.SmP (E34P4.shiftMean c) := by
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  exact ⟨hcmp.smooth, hcmp.isOnePeriodic⟩

lemma eng_coeff {c : E3 → E3} (h1 : Clay.NavierStokes.SmoothDivFree c)
    (h2 : Clay.NavierStokes.PeriodicDatum c) :
    E37P20.eng (coeff (E34P4.shiftMean c)) = physE c := by
  have hsm := shift_smP h1 h2
  have h0 : coeff (E34P4.shiftMean c) 0 = 0 := E34P4.coeff_shiftMean_zero c
  have e : noMean (coeff (E34P4.shiftMean c)) = coeff (E34P4.shiftMean c) := by
    funext k a
    unfold noMean
    split_ifs with hk
    · subst hk; rw [h0]; rfl
    · rfl
  unfold E37P20.eng
  rw [e]
  have h := (parseval_vec _ hsm).tsum_eq
  unfold physE
  exact h

lemma gradSq_coeff {c : E3 → E3} (h1 : Clay.NavierStokes.SmoothDivFree c)
    (h2 : Clay.NavierStokes.PeriodicDatum c) :
    gradSq (coeff (E34P4.shiftMean c)) = physG c := by
  have hsm := shift_smP h1 h2
  set v := E34P4.shiftMean c with hv
  have hD : ∀ j, HasSum (fun n : Mode => ∑ a, ‖coeff (E34P6K10.Dj j v) n a‖ ^ 2)
      (∫ x in E34P4.cube, ‖E34P6K10.Dj j v x‖ ^ 2) :=
    fun j => parseval_vec _ (E34P6K10.SmP_Dj j v hsm)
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
  unfold gradSq physG
  rw [hS.tsum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : E34P6K10.Dj j v x = Clay.NavierStokes.dx c j x := by
    show fderiv ℝ v x (EuclideanSpace.single j 1) = fderiv ℝ c x (Clay.NavierStokes.e j)
    rw [hv, E34P4.shiftMean_fderiv]
    rfl
  show ‖E34P6K10.Dj j v x‖ ^ 2 = ‖Clay.NavierStokes.dx c j x‖ ^ 2
  rw [e]

theorem region_physical {ν : ℝ} (hν : 0 < ν) (c : E3 → E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c) (h2 : Clay.NavierStokes.PeriodicDatum c)
    (hsmall : physE c * physG c ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c Clay.NavierStokes.zeroForce :=
  E37P20.physical_of_region hν c h1 h2 (by rw [eng_coeff h1 h2, gradSq_coeff h1 h2]; exact hsmall)

end E37P21

#print axioms E37P21.parseval_comp
#print axioms E37P21.eng_coeff
#print axioms E37P21.gradSq_coeff
#print axioms E37P21.region_physical
