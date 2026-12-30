import ClayStatement.Fefferman
import OpenObligations.Torus.Core
import TaoShortBound.Tao_S547_filled

section Sec_E34P4Child3

set_option autoImplicit false
open scoped BigOperators Real
open MeasureTheory

namespace E34P4

noncomputable section

open OpenObligations.Torus

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

def cube : Set E3 := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

theorem cube_vol : volume cube = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hset : cube
      = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) ⁻¹' (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [cube, Set.mem_pi]
  rw [hset, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi]

def meanOf (f : E3 → E3) : E3 := WithLp.toLp 2 fun a => ∫ x in cube, f x a

def shiftMean (f : E3 → E3) : E3 → E3 := fun x => f x - meanOf f

theorem coeff_zero_eq_mean (f : E3 → E3) (a : Fin 3) :
    coeff f 0 a = ((∫ x in cube, f x a : ℝ) : ℂ) := by
  unfold coeff
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one]
  first
    | exact integral_ofReal
    | exact integral_ofReal (𝕜 := ℂ)

theorem integral_shiftMean (f : E3 → E3) (a : Fin 3) : ∫ x in cube, shiftMean f x a = 0 := by
  have hvol : volume.real cube = 1 := by simp [Measure.real, cube_vol]
  have hfin : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube_vol]⟩
  by_cases hint : IntegrableOn (fun x => f x a) cube
  · have hfun : (fun x => shiftMean f x a) = fun x => f x a - ∫ y in cube, f y a := by
      funext x; simp [shiftMean, meanOf]
    rw [hfun, integral_sub hint (integrable_const _), setIntegral_const]
    simp [hvol]
  · have hnot : ¬ Integrable (fun x => shiftMean f x a) (volume.restrict cube) := by
      intro h
      apply hint
      have h2 := h.add (integrable_const (∫ y in cube, f y a))
      refine h2.congr ?_
      filter_upwards with x
      simp [shiftMean, meanOf]
    exact integral_undef hnot

theorem coeff_shiftMean_zero (f : E3 → E3) : coeff (shiftMean f) 0 = 0 := by
  funext a
  rw [coeff_zero_eq_mean, integral_shiftMean]
  simp

theorem child3_original_iff_meanZero (c3 : E3 → E3) :
    coeff c3 0 = 0 ↔ ∀ a : Fin 3, ∫ x in cube, c3 x a = 0 := by
  constructor
  · intro h a
    have h1 := congrFun h a
    rw [coeff_zero_eq_mean] at h1
    simpa using h1
  · intro h
    funext a
    rw [coeff_zero_eq_mean, h a]
    simp

theorem shiftMean_of_meanZero (f : E3 → E3) (h : meanOf f = 0) : shiftMean f = f := by
  funext x
  simp [shiftMean, h]

theorem shiftMean_fderiv (f : E3 → E3) (x : E3) : fderiv ℝ (shiftMean f) x = fderiv ℝ f x := by
  unfold shiftMean
  exact fderiv_sub_const (meanOf f)

theorem shiftMean_smoothDivFree {f : E3 → E3} (h : Clay.NavierStokes.SmoothDivFree f) :
    Clay.NavierStokes.SmoothDivFree (shiftMean f) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold shiftMean
    exact h.1.sub contDiff_const
  · have h2 := h.2 x
    simpa [Clay.NavierStokes.div, Clay.NavierStokes.dx, shiftMean_fderiv] using h2

theorem shiftMean_periodic {f : E3 → E3} (h : Clay.NavierStokes.PeriodicDatum f) :
    Clay.NavierStokes.PeriodicDatum (shiftMean f) := by
  intro j x
  simp only [shiftMean, h j x]

theorem r209_child3_corrected :
    GlobalRegularityTorus → ∀ c3 : E3 → E3, Clay.NavierStokes.SmoothDivFree c3 →
      Clay.NavierStokes.PeriodicDatum c3 → coeff (shiftMean c3) 0 = 0 :=
  fun _ c3 _ _ => coeff_shiftMean_zero c3

theorem r209_child3_corrected_datum (c3 : E3 → E3) (h1 : Clay.NavierStokes.SmoothDivFree c3)
    (h2 : Clay.NavierStokes.PeriodicDatum c3) :
    Clay.NavierStokes.SmoothDivFree (shiftMean c3) ∧ Clay.NavierStokes.PeriodicDatum (shiftMean c3) ∧
      coeff (shiftMean c3) 0 = 0 :=
  ⟨shiftMean_smoothDivFree h1, shiftMean_periodic h2, coeff_shiftMean_zero c3⟩

theorem integral_Ico_char (n : ℤ) (hn : n ≠ 0) :
    ∫ y in Set.Ico (0 : ℝ) 1, Complex.exp (-(2 * π * Complex.I * (n : ℂ) * (y : ℂ))) = 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hc : (-(2 * π * Complex.I * (n : ℂ))) ≠ 0 := by
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hn', hpi, Complex.I_ne_zero]
  have hfun : (fun y : ℝ => Complex.exp (-(2 * π * Complex.I * (n : ℂ) * (y : ℂ))))
      = fun y : ℝ => Complex.exp ((-(2 * π * Complex.I * (n : ℂ))) * (y : ℂ)) := by
    funext y; congr 1; ring
  rw [hfun, integral_exp_mul_complex hc]
  have h1 : Complex.exp ((-(2 * π * Complex.I * (n : ℂ))) * ((1 : ℝ) : ℂ)) = 1 := by
    have : (-(2 * π * Complex.I * (n : ℂ))) * ((1 : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1]
  simp

theorem integral_char_cube (k : Mode) (hk : k ≠ 0) :
    ∫ x in cube, Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : E3 → (Fin 3 → ℝ)) := by
    first
      | exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      | exact (MeasurableEquiv.toLp (2 : ENNReal) (Fin 3 → ℝ)).symm.measurableEmbedding
  have hset : cube = (WithLp.ofLp : E3 → (Fin 3 → ℝ)) ⁻¹' (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x; simp [cube, Set.mem_pi]
  rw [hset]
  have h2 := hmp.setIntegral_preimage_emb hemb
    (fun y : Fin 3 → ℝ => Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ))))
    (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1)
  rw [h2]
  have hprod : ∀ y : Fin 3 → ℝ,
      Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ)))
        = ∏ i, Complex.exp (-(2 * π * Complex.I * (k i : ℂ) * (y i : ℂ))) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hprod]
  have hv : (volume : Measure (Fin 3 → ℝ)).restrict (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1)
      = Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hv]
  rw [integral_fintype_prod_eq_prod
    (fun i (y : ℝ) => Complex.exp (-(2 * π * Complex.I * (k i : ℂ) * (y : ℂ))))]
  exact Finset.prod_eq_zero (Finset.mem_univ i0) (integral_Ico_char (k i0) hi0)

def ch (k : Mode) (x : E3) : ℂ := Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)))

theorem norm_ch (k : Mode) (x : E3) : ‖ch k x‖ = 1 := by
  have h : -(2 * (π : ℂ) * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))
      = ((-(2 * π * ∑ i, ((k i : ℤ) : ℝ) * x i) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold ch
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_ch (k : Mode) : Continuous (ch k) := by
  have hproj : ∀ i : Fin 3, Continuous (fun x : E3 => x i) := fun i => (EuclideanSpace.proj i).continuous
  unfold ch
  refine Complex.continuous_exp.comp ?_
  refine Continuous.neg ?_
  refine Continuous.mul continuous_const ?_
  refine continuous_finset_sum _ fun i _ => ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp (hproj i))

theorem coeff_shiftMean_ne (f : E3 → E3) (k : Mode) (hk : k ≠ 0) (a : Fin 3) :
    coeff (shiftMean f) k a = coeff f k a := by
  have hfin : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube_vol]⟩
  have hzero : ∫ x in cube, ch k x = 0 := integral_char_cube k hk
  have hch_int : Integrable (ch k) (volume.restrict cube) :=
    Integrable.of_bound (continuous_ch k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_ch k x).le)
  have hsplit : ∀ x, ((f x a : ℝ) : ℂ) * ch k x
      = ((shiftMean f x a : ℝ) : ℂ) * ch k x + ((meanOf f a : ℝ) : ℂ) * ch k x := by
    intro x
    have h1 : shiftMean f x a = f x a - meanOf f a := by simp [shiftMean]
    rw [h1]; push_cast; ring
  unfold coeff
  change ∫ x in cube, ((shiftMean f x a : ℝ) : ℂ) * ch k x = ∫ x in cube, ((f x a : ℝ) : ℂ) * ch k x
  by_cases hS : Integrable (fun x => ((shiftMean f x a : ℝ) : ℂ) * ch k x) (volume.restrict cube)
  · have hF : (fun x => ((f x a : ℝ) : ℂ) * ch k x)
        = fun x => ((shiftMean f x a : ℝ) : ℂ) * ch k x + ((meanOf f a : ℝ) : ℂ) * ch k x := funext hsplit
    rw [hF, integral_add hS (hch_int.const_mul _), integral_const_mul, hzero]
    simp
  · have hF' : ¬ Integrable (fun x => ((f x a : ℝ) : ℂ) * ch k x) (volume.restrict cube) := by
      intro hF
      apply hS
      have hS' : (fun x => ((shiftMean f x a : ℝ) : ℂ) * ch k x)
          = fun x => ((f x a : ℝ) : ℂ) * ch k x - ((meanOf f a : ℝ) : ℂ) * ch k x := by
        funext x
        have := hsplit x
        linear_combination (-1 : ℂ) * this
      rw [hS']
      exact hF.sub (hch_int.const_mul _)
    rw [integral_undef hS, integral_undef hF']

theorem coeff_shiftMean_eq_update (f : E3 → E3) :
    coeff (shiftMean f) = Function.update (coeff f) 0 0 := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [coeff_shiftMean_zero]
  · rw [Function.update_of_ne hk]
    funext a
    exact coeff_shiftMean_ne f k hk a

theorem summable_iff_of_ne_zero {F G : Mode → ℝ} (h : ∀ k, k ≠ 0 → F k = G k) :
    Summable F ↔ Summable G := by
  classical
  constructor
  · intro hF
    have : G = Function.update F 0 (G 0) := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact (h k hk).symm
    rw [this]; exact hF.update 0 (G 0)
  · intro hG
    have : F = Function.update G 0 (F 0) := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact h k hk
    rw [this]; exact hG.update 0 (F 0)

theorem inHs_shift_iff (f : E3 → E3) (r : ℝ) :
    InHs r (coeff (shiftMean f)) ↔ InHs r (coeff f) := by
  unfold InHs InHsS
  refine forall_congr' fun i => summable_iff_of_ne_zero fun k hk => ?_
  show weight r k ^ 2 * ‖coeff (shiftMean f) k i‖ ^ 2 = weight r k ^ 2 * ‖coeff f k i‖ ^ 2
  rw [coeff_shiftMean_ne f k hk i]

theorem divFree_shift_iff (f : E3 → E3) :
    DivFree (coeff (shiftMean f)) ↔ DivFree (coeff f) := by
  unfold DivFree
  refine forall_congr' fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [coeff_shiftMean_ne f k hk]

theorem isRealField_shift_iff (f : E3 → E3) :
    IsRealField (coeff (shiftMean f)) ↔ IsRealField (coeff f) := by
  unfold IsRealField
  constructor
  · intro h k i
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero]
      rw [coeff_zero_eq_mean]
      simp
    · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
      have h1 := h k i
      rwa [coeff_shiftMean_ne f (-k) hk' i, coeff_shiftMean_ne f k hk i] at h1
  · intro h k i
    by_cases hk : k = 0
    · subst hk
      simp only [neg_zero]
      rw [coeff_shiftMean_zero]
      simp
    · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [coeff_shiftMean_ne f (-k) hk' i, coeff_shiftMean_ne f k hk i]
      exact h k i

theorem shifted_hypotheses_iff (f : E3 → E3) :
    ((∀ r, InHs r (coeff (shiftMean f))) ∧ DivFree (coeff (shiftMean f)) ∧
        coeff (shiftMean f) 0 = 0 ∧ IsRealField (coeff (shiftMean f)))
      ↔ ((∀ r, InHs r (coeff f)) ∧ DivFree (coeff f) ∧ IsRealField (coeff f)) := by
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨fun r => (inHs_shift_iff f r).mp (h1 r), (divFree_shift_iff f).mp h2,
      (isRealField_shift_iff f).mp h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨fun r => (inHs_shift_iff f r).mpr (h1 r), (divFree_shift_iff f).mpr h2,
      coeff_shiftMean_zero f, (isRealField_shift_iff f).mpr h4⟩

end
end E34P4
end Sec_E34P4Child3

section Sec_E34P4ClayCmp

set_option autoImplicit false

namespace E34P4C

theorem periodic_iff (f : Clay.NavierStokes.E3 → Clay.NavierStokes.E3) :
    Clay.NavierStokes.PeriodicDatum f ↔ NavierStokes.Comparator.IsOnePeriodic f := by
  constructor
  · intro h x i; exact h i x
  · intro h j x; exact h x j

theorem div_eq (f : Clay.NavierStokes.E3 → Clay.NavierStokes.E3) (x : Clay.NavierStokes.E3) :
    Clay.NavierStokes.div f x = NavierStokes.Comparator.divergence f x := by
  simp only [Clay.NavierStokes.div, Clay.NavierStokes.dx, Clay.NavierStokes.comp, Clay.NavierStokes.e,
    NavierStokes.Comparator.divergence]
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [real_inner_comm]

theorem clay_iff_cmp (f : Clay.NavierStokes.E3 → Clay.NavierStokes.E3) :
    (Clay.NavierStokes.SmoothDivFree f ∧ Clay.NavierStokes.PeriodicDatum f) ↔
      NavierStokes.Comparator.InitialVelocityConditionPeriodic f := by
  constructor
  · rintro ⟨⟨hs, hd⟩, hp⟩
    exact ⟨⟨fun x => by rw [← div_eq]; exact hd x, hs⟩, (periodic_iff f).mp hp⟩
  · intro h
    exact ⟨⟨h.smooth, fun x => by rw [div_eq]; exact h.div_free x⟩, (periodic_iff f).mpr h.isOnePeriodic⟩

end E34P4C
end Sec_E34P4ClayCmp

section Sec_E34P5K11Mod

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Real
open Function

namespace E34P5K11

noncomputable section

abbrev Eu3 := EuclideanSpace ℝ (Fin 3)

theorem slice_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    (w : Eu3 → ℝ → F)
    (hw : ContDiffOn ℝ n (fun z : Eu3 × ℝ => w z.1 z.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ n (fun y : Eu3 => w y t) :=
  hw.comp_contDiff (f := fun y : Eu3 => (y, t)) (contDiff_id.prodMk contDiff_const)
    (fun y => ⟨Set.mem_univ _, ht⟩)

theorem shift_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} (hn : n ≠ 0)
    (w : Eu3 → ℝ → F)
    (hw : ContDiffOn ℝ n (fun z : Eu3 × ℝ => w z.1 z.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (x m : Eu3) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s : ℝ => w (x - s • m) s) (Set.Ici 0) t
      = derivWithin (fun s : ℝ => w (x - t • m) s) (Set.Ici 0) t
        - fderiv ℝ (fun z : Eu3 => w z t) (x - t • m) m := by
  set S : Set (Eu3 × ℝ) := Set.univ ×ˢ Set.Ici (0 : ℝ) with hS
  set L := fderivWithin ℝ (fun z : Eu3 × ℝ => w z.1 z.2) S (x - t • m, t) with hL
  have hmem : (x - t • m, t) ∈ S := ⟨Set.mem_univ _, ht⟩
  have hdiff : DifferentiableWithinAt ℝ (fun z : Eu3 × ℝ => w z.1 z.2) S (x - t • m, t) :=
    (hw.differentiableOn hn) _ hmem
  have hLd : HasFDerivWithinAt (fun z : Eu3 × ℝ => w z.1 z.2) L S (x - t • m, t) :=
    hdiff.hasFDerivWithinAt
  have hφ : HasDerivAt (fun s : ℝ => (x - s • m, s)) (-m, (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => x - s • m) (-m) t := by
      have h := ((hasDerivAt_id' t).smul_const m).const_sub x
      simpa using h
    exact h1.prodMk (hasDerivAt_id t)
  have hmaps : Set.MapsTo (fun s : ℝ => (x - s • m, s)) (Set.Ici 0) S :=
    fun s hs => ⟨Set.mem_univ _, hs⟩
  have h1 := hLd.comp_hasDerivWithinAt (f := fun s : ℝ => (x - s • m, s)) t hφ.hasDerivWithinAt hmaps
  have hψ : HasDerivAt (fun s : ℝ => (x - t • m, s)) ((0 : Eu3), (1 : ℝ)) t :=
    (hasDerivAt_const t (x - t • m)).prodMk (hasDerivAt_id t)
  have hmaps2 : Set.MapsTo (fun s : ℝ => (x - t • m, s)) (Set.Ici 0) S :=
    fun s hs => ⟨Set.mem_univ _, hs⟩
  have h2 := hLd.comp_hasDerivWithinAt (f := fun s : ℝ => (x - t • m, s)) t hψ.hasDerivWithinAt hmaps2
  have hslice : HasFDerivAt (fun z : Eu3 => w z t)
      (L.comp ((ContinuousLinearMap.id ℝ Eu3).prod (0 : Eu3 →L[ℝ] ℝ))) (x - t • m) := by
    have hf : HasFDerivAt (fun z : Eu3 => (z, t))
        ((ContinuousLinearMap.id ℝ Eu3).prod (0 : Eu3 →L[ℝ] ℝ)) (x - t • m) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const t _)
    have hmapsz : Set.MapsTo (fun z : Eu3 => (z, t)) Set.univ S :=
      fun z _ => ⟨Set.mem_univ _, ht⟩
    have := hLd.comp (x - t • m) (hf.hasFDerivWithinAt (s := Set.univ)) hmapsz
    exact hasFDerivWithinAt_univ.mp this
  have e1 : derivWithin (fun s : ℝ => w (x - s • m) s) (Set.Ici 0) t = L (-m, 1) :=
    h1.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t (Set.mem_Ici.mpr ht))
  have e2 : derivWithin (fun s : ℝ => w (x - t • m) s) (Set.Ici 0) t = L (0, 1) :=
    h2.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t (Set.mem_Ici.mpr ht))
  have e3 : fderiv ℝ (fun z : Eu3 => w z t) (x - t • m) m = L (m, 0) := by
    rw [hslice.fderiv]; simp
  rw [e1, e2, e3]
  have : ((-m : Eu3), (1 : ℝ)) = ((0 : Eu3), (1 : ℝ)) - (m, (0 : ℝ)) := by simp
  rw [this, map_sub]

theorem fderiv_shift (g : Eu3 → Eu3) (a m x : Eu3) :
    fderiv ℝ (fun z : Eu3 => g (z - a) + m) x = fderiv ℝ g (x - a) := by
  rw [fderiv_add_const]; exact fderiv_comp_sub a

theorem lap_shift (g : Eu3 → Eu3) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (a m x : Eu3) :
    Laplacian.laplacian (fun z : Eu3 => g (z - a) + m) x = Laplacian.laplacian g (x - a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fun z : Eu3 => g (z - a) + m),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis g]
  have h1 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun z : Eu3 => g (z - a)) x :=
    ((hg.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le
      (by first | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤) | (norm_cast; exact le_top) | simp)
  have h2 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun _ : Eu3 => m) x := contDiffAt_const
  have e : (fun z : Eu3 => g (z - a) + m) = (fun z : Eu3 => g (z - a)) + fun _ : Eu3 => m := rfl
  have h3 : iteratedFDeriv ℝ 2 (fun z : Eu3 => g (z - a) + m) x
      = iteratedFDeriv ℝ 2 (fun z : Eu3 => g (z - a)) x := by
    rw [e, iteratedFDeriv_add_apply h1 h2, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  show ∑ i, (iteratedFDeriv ℝ 2 (fun z : Eu3 => g (z - a) + m) x)
        ![(stdOrthonormalBasis ℝ Eu3) i, (stdOrthonormalBasis ℝ Eu3) i]
      = ∑ i, (iteratedFDeriv ℝ 2 g (x - a)) ![(stdOrthonormalBasis ℝ Eu3) i, (stdOrthonormalBasis ℝ Eu3) i]
  rw [h3, iteratedFDeriv_comp_sub 2 a x]

theorem K11 (nu : ℝ) (u₀ : Eu3 → Eu3) (m : Eu3) (w : Eu3 → ℝ → Eu3) (q : Eu3 → ℝ → ℝ)
    (h : NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic nu (fun x => u₀ x - m)
      (f := 0) w q) :
    NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ (f := 0)
      (fun x t => w (x - t • m) t + m) (fun x t => q (x - t • m) t) := by
  have hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Eu3 × ℝ => w z.1 z.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := h.velocity_smooth
  have hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Eu3 × ℝ => q z.1 z.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := h.pressure_smooth
  have hn0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Eu3 × ℝ => (z.1 - z.2 • m, z.2)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  have hmaps : Set.MapsTo (fun z : Eu3 × ℝ => (z.1 - z.2 • m, z.2))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    fun z hz => ⟨Set.mem_univ _, hz.2⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x t ht
    show derivWithin (fun s : ℝ => w (x - s • m) s + m) (Set.Ici 0) t
        + fderiv ℝ (fun x' : Eu3 => w (x' - t • m) t + m) x (w (x - t • m) t + m)
        = nu • Laplacian.laplacian (fun x' : Eu3 => w (x' - t • m) t + m) x
          - gradient (fun x' : Eu3 => q (x' - t • m) t) x + (0 : Eu3 → ℝ → Eu3) x t
    have hwt := slice_contDiff w hv t ht
    have hder : derivWithin (fun s : ℝ => w (x - s • m) s + m) (Set.Ici 0) t
        = derivWithin (fun s : ℝ => w (x - t • m) s) (Set.Ici 0) t
          - fderiv ℝ (fun z : Eu3 => w z t) (x - t • m) m := by
      rw [derivWithin_add_const]
      exact shift_deriv hn0 w hv x m t ht
    have hgr : gradient (fun x' : Eu3 => q (x' - t • m) t) x
        = gradient (fun z : Eu3 => q z t) (x - t • m) := by
      unfold gradient
      rw [fderiv_comp_sub (f := fun z : Eu3 => q z t) (t • m)]
    have key := h.navier_stokes (x - t • m) t ht
    simp only [Pi.zero_apply, add_zero] at key ⊢
    rw [hder, fderiv_shift (fun z : Eu3 => w z t) (t • m) m x, lap_shift (fun z : Eu3 => w z t) hwt,
      hgr, map_add]
    rw [← key]
    abel
  · intro x t ht
    have key := h.div_free (x - t • m) t ht
    show NavierStokes.Comparator.divergence (fun x' : Eu3 => w (x' - t • m) t + m) x = 0
    simp only [NavierStokes.Comparator.divergence] at key ⊢
    rw [fderiv_shift (fun z : Eu3 => w z t) (t • m) m x]
    exact key
  · intro x
    show w (x - (0 : ℝ) • m) 0 + m = u₀ x
    have := h.initial_condition x
    simp [this]
  · have := (hv.comp hΨ.contDiffOn hmaps).add (contDiffOn_const (c := m))
    exact this.congr (fun z _ => rfl)
  · exact (hp.comp hΨ.contDiffOn hmaps).congr (fun z _ => rfl)
  · intro t ht x i
    show w (x + EuclideanSpace.single i 1 - t • m) t + m = w (x - t • m) t + m
    have hper : w (x - t • m + EuclideanSpace.single i 1) t = w (x - t • m) t :=
      h.isOnePeriodic_velocity t ht (x - t • m) i
    rw [add_sub_right_comm, hper]
  · intro t ht x i
    show q (x + EuclideanSpace.single i 1 - t • m) t = q (x - t • m) t
    have hper : q (x - t • m + EuclideanSpace.single i 1) t = q (x - t • m) t :=
      h.isOnePeriodic_pressure t ht (x - t • m) i
    rw [add_sub_right_comm, hper]

end
end E34P5K11
end Sec_E34P5K11Mod

section Sec_E34_P5_child0_v3

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Real
open MeasureTheory

namespace E34P5C0

noncomputable section

open OpenObligations.Torus

theorem vec_expand (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ j : Fin 3, v j • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  ext b
  simp [Pi.single_apply]

theorem advect_eq (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Clay.NavierStokes.advect g x = fderiv ℝ g x (g x) := by
  conv_rhs => rw [vec_expand (g x)]
  rw [map_sum]
  unfold Clay.NavierStokes.advect
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Clay.NavierStokes.comp, Clay.NavierStokes.dx, Clay.NavierStokes.e,
    EuclideanSpace.inner_single_right]

theorem grad_eq (q : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Clay.NavierStokes.grad q x = gradient q x := by
  unfold Clay.NavierStokes.grad gradient
  set G := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ q x) with hG
  conv_rhs => rw [vec_expand G]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (x := EuclideanSpace.single j (1 : ℝ)) (y := fderiv ℝ q x)
  rw [← hG] at h1
  simp only [EuclideanSpace.inner_single_right] at h1
  simp only [Clay.NavierStokes.dx, Clay.NavierStokes.e]
  rw [← h1]
  simp

theorem lap_eq (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : EuclideanSpace ℝ (Fin 3)) :
    Clay.NavierStokes.lap g x = Laplacian.laplacian g x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) :=
      hg.fderiv_right (by first | exact_mod_cast (le_top : ((1 : ℕ) + 1 : ℕ∞) ≤ ⊤) | simp)
    exact (h1.differentiable (by simp)) x
  have hj : ∀ j : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single j 1)
        = (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) := by
    intro j
    have h1 : HasFDerivAt (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hd.hasFDerivAt
    rw [h1.fderiv]
    rfl
  show ∑ j, Clay.NavierStokes.dx (fun y => Clay.NavierStokes.dx g j y) j x
    = ∑ i, (iteratedFDeriv ℝ 2 g x) ![(EuclideanSpace.basisFun (Fin 3) ℝ) i, (EuclideanSpace.basisFun (Fin 3) ℝ) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Clay.NavierStokes.dx, Clay.NavierStokes.e, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hj j

theorem cmp_to_clay (ν : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (h : NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ (f := 0) v p) :
    Clay.NavierStokes.NSEq ν (fun t x => v x t) (fun t x => p x t) Clay.NavierStokes.zeroForce ∧
    Clay.NavierStokes.DivFree (fun t x => v x t) ∧
    Clay.NavierStokes.Initial (fun t x => v x t) u₀ ∧
    Clay.NavierStokes.PeriodicField (fun t x => v x t) ∧
    Clay.NavierStokes.PeriodicField (fun t x => p x t) ∧
    Clay.NavierStokes.SmoothHalf (fun t x => v x t) ∧
    Clay.NavierStokes.SmoothHalf (fun t x => p x t) := by
  have hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := h.velocity_smooth
  have hp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := h.pressure_smooth
  have hsw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.2, z.1)) := contDiff_snd.prodMk contDiff_fst
  have hmaps : Set.MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.2, z.1))
      Clay.NavierStokes.halfSpace (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    fun z hz => ⟨Set.mem_univ _, hz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have key := h.navier_stokes x t ht
    have hwt := E34P5K11.slice_contDiff v hv t ht
    show derivWithin (fun s => v x s) (Set.Ici 0) t + Clay.NavierStokes.advect (fun y => v y t) x
      = ν • Clay.NavierStokes.lap (fun y => v y t) x - Clay.NavierStokes.grad (fun y => p y t) x
        + Clay.NavierStokes.zeroForce t x
    rw [advect_eq, lap_eq _ hwt, grad_eq]
    simpa [Clay.NavierStokes.zeroForce] using key
  · intro t ht x
    exact (E34P4C.div_eq _ x).trans (h.div_free x t ht)
  · intro x
    exact h.initial_condition x
  · intro t ht j x
    exact h.isOnePeriodic_velocity t ht x j
  · intro t ht j x
    exact h.isOnePeriodic_pressure t ht x j
  · exact (hv.comp hsw.contDiffOn hmaps)
  · exact (hp.comp hsw.contDiffOn hmaps)

def K10Stmt : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀ →
      (∀ r, InHs r (coeff u₀)) ∧ DivFree (coeff u₀) ∧ IsRealField (coeff u₀) ∧ synth (coeff u₀) = u₀

def K12Stmt : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : OpenObligations.Torus.Field), (∀ r, InHs r u₀) → DivFree u₀ →
    IsRealField u₀ → ∀ (u : ℝ → OpenObligations.Torus.Field),
      (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) →
        ∃ p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
          NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν (synth u₀) (f := 0)
            (fun x t => synth (u t) x) p

theorem child0_shifted (K10 : K10Stmt) (K12 : K12Stmt) :
    GlobalRegularityTorus → ∀ (c1 : ℝ), 0 < c1 →
      ∀ (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3),
        Clay.NavierStokes.SmoothDivFree c3 → Clay.NavierStokes.PeriodicDatum c3 →
        ∀ (w : ℝ → OpenObligations.Torus.Field),
          (∀ T : ℝ, 0 ≤ T → MildSolution 2 c1 T (coeff (E34P4.shiftMean c3)) w) →
          ∃ (u : ℝ → Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
            (p : ℝ → Clay.NavierStokes.E3 → ℝ),
            Clay.NavierStokes.NSEq c1 u p Clay.NavierStokes.zeroForce ∧
            Clay.NavierStokes.DivFree u ∧ Clay.NavierStokes.Initial u c3 ∧
            Clay.NavierStokes.PeriodicField u ∧ Clay.NavierStokes.PeriodicField p ∧
            Clay.NavierStokes.SmoothHalf u ∧ Clay.NavierStokes.SmoothHalf p := by
  intro _ c1 hc1 c3 h1 h2 w hmild
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c3) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  obtain ⟨hall, hdf, hreal, hsyn⟩ := K10 _ hcmp
  obtain ⟨p, hp⟩ := K12 c1 hc1 _ hall hdf hreal w hmild
  rw [hsyn] at hp
  have hk := E34P5K11.K11 c1 c3 (E34P4.meanOf c3) (fun x t => synth (w t) x) p hp
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := cmp_to_clay c1 c3 _ _ hk
  exact ⟨_, _, hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩

theorem child0_orig_of_meanZero (K10 : K10Stmt) (K12 : K12Stmt) :
    GlobalRegularityTorus → ∀ (c1 : ℝ), 0 < c1 →
      ∀ (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3),
        Clay.NavierStokes.SmoothDivFree c3 → Clay.NavierStokes.PeriodicDatum c3 →
        E34P4.meanOf c3 = 0 →
        ∀ (w : ℝ → OpenObligations.Torus.Field),
          (∀ T : ℝ, 0 ≤ T → MildSolution 2 c1 T (coeff c3) w) →
          ∃ (u : ℝ → Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
            (p : ℝ → Clay.NavierStokes.E3 → ℝ),
            Clay.NavierStokes.NSEq c1 u p Clay.NavierStokes.zeroForce ∧
            Clay.NavierStokes.DivFree u ∧ Clay.NavierStokes.Initial u c3 ∧
            Clay.NavierStokes.PeriodicField u ∧ Clay.NavierStokes.PeriodicField p ∧
            Clay.NavierStokes.SmoothHalf u ∧ Clay.NavierStokes.SmoothHalf p := by
  intro hG c1 hc1 c3 h1 h2 hm w hmild
  refine child0_shifted K10 K12 hG c1 hc1 c3 h1 h2 w ?_
  rw [E34P4.shiftMean_of_meanZero c3 hm]
  exact hmild

#print axioms child0_orig_of_meanZero
#print axioms advect_eq
#print axioms grad_eq
#print axioms lap_eq
#print axioms cmp_to_clay
#print axioms child0_shifted

end
end E34P5C0
end Sec_E34_P5_child0_v3

section Sec_E34P6K10

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Real
open MeasureTheory Set

namespace E34P6K10

noncomputable section

open OpenObligations.Torus

abbrev R3 : Type := Fin 3 → ℝ
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

theorem insertNth_front (j : Fin 3) (y : Fin 2 → ℝ) :
    (Fin.insertNth j (1 : ℝ) y : R3) = (Fin.insertNth j (0 : ℝ) y : R3) + Pi.single j 1 := by
  funext m
  refine Fin.succAboveCases j ?_ ?_ m
  · simp
  · intro i
    simp [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j i)]

theorem ibp_zero (G : R3 → ℂ) (G' : R3 → R3 →L[ℝ] ℂ) (j : Fin 3)
    (hG : ∀ y, HasFDerivAt G (G' y) y)
    (hcont : Continuous fun y => G' y (Pi.single j 1))
    (hper : ∀ y, G (y + Pi.single j 1) = G y) :
    ∫ y in Set.Icc (0 : R3) 1, G' y (Pi.single j 1) = 0 := by
  classical
  let f : Fin 3 → R3 → ℂ := fun i y => if i = j then G y else 0
  let f' : Fin 3 → R3 → R3 →L[ℝ] ℂ := fun i y => if i = j then G' y else 0
  have Hc : ∀ i, ContinuousOn (f i) (Set.Icc (0 : R3) 1) := by
    intro i
    by_cases h : i = j
    · simp only [f, if_pos h]
      exact (continuous_iff_continuousAt.2 fun y => (hG y).continuousAt).continuousOn
    · simp only [f, if_neg h]
      exact continuousOn_const
  have Hd : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo ((0 : R3) i) ((1 : R3) i)) \ (∅ : Set R3),
      ∀ i, HasFDerivAt (f i) (f' i x) x := by
    intro x _ i
    by_cases h : i = j
    · simp only [f, f', if_pos h]; exact hG x
    · simp only [f, f', if_neg h]; exact hasFDerivAt_const (0 : ℂ) x
  have hsum : ∀ x, ∑ i, f' i x (Pi.single i (1 : ℝ)) = G' x (Pi.single j 1) := by
    intro x
    rw [Finset.sum_eq_single j]
    · simp [f']
    · intro b _ hb; simp [f', hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have Hi : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i (1 : ℝ))) (Set.Icc (0 : R3) 1) := by
    simp_rw [hsum]; exact hcont.integrableOn_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : R3) 1
    (Pi.le_def.2 fun _ => zero_le_one) f f' ∅ Set.countable_empty Hc Hd Hi
  simp_rw [hsum] at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    have hh : ∀ y : Fin 2 → ℝ, G (Fin.insertNth i (1 : ℝ) y) = G (Fin.insertNth i (0 : ℝ) y) := by
      intro y; rw [insertNth_front, hper]
    simp [f, hh]
  · simp [f, hi]

def chi (k : Mode) (y : R3) : ℂ :=
  Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ)))

def gF (u₀ : E3 → E3) (a : Fin 3) (y : R3) : ℝ := u₀ (WithLp.toLp 2 y) a

theorem coeff_eq_Icc (u₀ : E3 → E3) (k : Mode) (a : Fin 3) :
    coeff u₀ k a = ∫ y in Set.Icc (0 : R3) 1, (gF u₀ a y : ℂ) * chi k y := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (WithLp.ofLp : E3 → R3) := by
    first
      | exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      | exact (MeasurableEquiv.toLp (2 : ENNReal) (Fin 3 → ℝ)).symm.measurableEmbedding
  have hset : {x : E3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}
      = (WithLp.ofLp : E3 → R3) ⁻¹' (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [Set.mem_pi]
  have h2 := hmp.setIntegral_preimage_emb hemb (fun y : R3 => (gF u₀ a y : ℂ) * chi k y)
    (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1)
  have hae : (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1) =ᵐ[volume] Set.Icc (0 : R3) 1 := by
    rw [volume_pi]; exact Measure.univ_pi_Ico_ae_eq_Icc
  calc coeff u₀ k a
      = ∫ x in (WithLp.ofLp : E3 → R3) ⁻¹' (Set.pi Set.univ fun _ => Ico (0 : ℝ) 1),
          (gF u₀ a (WithLp.ofLp x) : ℂ) * chi k (WithLp.ofLp x) := by
        unfold coeff; rw [hset]; congr 1
    _ = ∫ y in Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1), (gF u₀ a y : ℂ) * chi k y := h2
    _ = ∫ y in Set.Icc (0 : R3) 1, (gF u₀ a y : ℂ) * chi k y := setIntegral_congr_set hae

theorem chi_periodic (k : Mode) (j : Fin 3) (y : R3) : chi k (y + Pi.single j 1) = chi k y := by
  have h0 : ∀ i, (((y + (Pi.single j (1 : ℝ) : R3)) i : ℝ) : ℂ) = (y i : ℂ) + (if i = j then 1 else 0) := by
    intro i; by_cases h : i = j <;> simp [h, Pi.single_apply]
  have h1 : ∑ i, (k i : ℂ) * (((y + (Pi.single j (1 : ℝ) : R3)) i : ℝ) : ℂ)
      = ∑ i, (k i : ℂ) * (y i : ℂ) + (k j : ℂ) := by
    simp_rw [h0, mul_add, Finset.sum_add_distrib]
    simp
  unfold chi
  rw [h1]
  have : -(2 * (π : ℂ) * Complex.I * (∑ i, (k i : ℂ) * (y i : ℂ) + (k j : ℂ))) =
      -(2 * π * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ)) + ((-(k j) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem gF_periodic (u₀ : E3 → E3) (hp : NavierStokes.Comparator.IsOnePeriodic u₀)
    (a j : Fin 3) (y : R3) : gF u₀ a (y + Pi.single j 1) = gF u₀ a y := by
  unfold gF
  have : (WithLp.toLp 2 (y + Pi.single j 1) : E3) = WithLp.toLp 2 y + EuclideanSpace.single j 1 := by
    ext i; simp [Pi.single_apply, EuclideanSpace.single_apply]
  rw [this, hp]

def Tl : R3 →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

theorem Tl_apply (y : R3) : Tl y = WithLp.toLp 2 y := rfl

def Dg (u₀ : E3 → E3) (a : Fin 3) (y : R3) : R3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp ((fderiv ℝ u₀ (WithLp.toLp 2 y)).comp Tl)

theorem hasFDerivAt_gF (u₀ : E3 → E3) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₀) (a : Fin 3) (y : R3) :
    HasFDerivAt (gF u₀ a) (Dg u₀ a y) y := by
  have h1 : HasFDerivAt (fun z : R3 => u₀ (Tl z)) ((fderiv ℝ u₀ (Tl y)).comp Tl) y :=
    (((hs.differentiable (by simp)) (Tl y)).hasFDerivAt).comp y Tl.hasFDerivAt
  have h2 := (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.comp y h1
  exact h2

theorem Dg_single (u₀ : E3 → E3) (a j : Fin 3) (y : R3) :
    Dg u₀ a y (Pi.single j 1) = fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a := rfl

def Lchi (k : Mode) : R3 →L[ℝ] ℂ :=
  (-(2 * (π : ℂ) * Complex.I)) • ∑ i : Fin 3, (k i : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

theorem Lchi_apply (k : Mode) (y : R3) :
    Lchi k y = -(2 * π * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ)) := by
  simp [Lchi]
  try ring

theorem Lchi_single (k : Mode) (j : Fin 3) :
    Lchi k (Pi.single j 1) = -(2 * π * Complex.I * (k j : ℂ)) := by
  rw [Lchi_apply]
  have h : ∀ i : Fin 3, (k i : ℂ) * ((((Pi.single j (1 : ℝ) : R3) i : ℝ)) : ℂ) = if i = j then (k j : ℂ) else 0 := by
    intro i; by_cases hi : i = j <;> simp [hi, Pi.single_apply]
  simp_rw [h, Finset.sum_ite_eq']
  simp

theorem hasFDerivAt_chi (k : Mode) (y : R3) : HasFDerivAt (chi k) (chi k y • Lchi k) y := by
  have hL : HasFDerivAt (fun z : R3 => Lchi k z) (Lchi k) y := (Lchi k).hasFDerivAt
  have he : HasFDerivAt Complex.exp (Complex.exp (Lchi k y) • (1 : ℂ →L[ℝ] ℂ)) (Lchi k y) := by
    refine ((Complex.hasDerivAt_exp (Lchi k y)).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext x
    simp [mul_comm]
  have h3 := he.comp y hL
  have hfun : chi k = Complex.exp ∘ (fun z : R3 => Lchi k z) := by
    funext z; simp [chi, Lchi_apply]
  rw [hfun]
  convert h3 using 1
  ext v
  simp [mul_comm]

theorem coeff_deriv (u₀ : E3 → E3) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₀)
    (hp : NavierStokes.Comparator.IsOnePeriodic u₀) (k : Mode) (j a : Fin 3) :
    ∫ y in Set.Icc (0 : R3) 1,
        ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a : ℝ) : ℂ) * chi k y
      = (2 * π * Complex.I * (k j : ℂ)) * ∫ y in Set.Icc (0 : R3) 1, (gF u₀ a y : ℂ) * chi k y := by
  have hDc : Continuous fun y : R3 => fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a := by
    have h1 : Continuous (fderiv ℝ u₀) := hs.continuous_fderiv (by simp)
    have h2 : Continuous fun y : R3 => (WithLp.toLp 2 y : E3) := Tl.continuous
    have h3 : Continuous fun y : R3 => fderiv ℝ u₀ (WithLp.toLp 2 y) := h1.comp h2
    exact (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous.comp h3)
  have hgc : Continuous (gF u₀ a) := by
    have : Continuous fun y : R3 => u₀ (WithLp.toLp 2 y) := hs.continuous.comp Tl.continuous
    exact (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp this
  have hchic : Continuous (chi k) := by
    have : Continuous fun y : R3 => Lchi k y := (Lchi k).continuous
    have e : chi k = Complex.exp ∘ (fun z : R3 => Lchi k z) := by
      funext z; simp [chi, Lchi_apply]
    rw [e]; exact Complex.continuous_exp.comp this
  have h1 : ∀ y : R3, HasFDerivAt (fun z : R3 => (gF u₀ a z : ℂ)) (Complex.ofRealCLM.comp (Dg u₀ a y)) y :=
    fun y => Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_gF u₀ hs a y)
  have hdf := fun y : R3 => (h1 y).mul (hasFDerivAt_chi k y)
  have hev : ∀ y : R3, fderiv ℝ (fun z : R3 => (gF u₀ a z : ℂ) * chi k z) y (Pi.single j 1) =
      (gF u₀ a y : ℂ) * (chi k y * (-(2 * π * Complex.I * (k j : ℂ))))
        + chi k y * ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a : ℝ) : ℂ) := by
    intro y
    have h2 : fderiv ℝ (fun z : R3 => (gF u₀ a z : ℂ) * chi k z) y
        = (gF u₀ a y : ℂ) • chi k y • Lchi k + chi k y • Complex.ofRealCLM.comp (Dg u₀ a y) :=
      (hdf y).fderiv
    rw [h2]
    simp [Lchi_single, Dg_single]
  have hcont : Continuous fun y : R3 =>
      fderiv ℝ (fun z : R3 => (gF u₀ a z : ℂ) * chi k z) y (Pi.single j 1) := by
    simp_rw [hev]
    exact ((Complex.continuous_ofReal.comp hgc).mul (hchic.mul continuous_const)).add
      (hchic.mul (Complex.continuous_ofReal.comp hDc))
  have hper : ∀ y : R3, (gF u₀ a (y + Pi.single j 1) : ℂ) * chi k (y + Pi.single j 1)
      = (gF u₀ a y : ℂ) * chi k y := by
    intro y
    simp only [gF_periodic u₀ hp a j y, chi_periodic]
  have h0 := ibp_zero (fun z : R3 => (gF u₀ a z : ℂ) * chi k z)
    (fun y => fderiv ℝ (fun z : R3 => (gF u₀ a z : ℂ) * chi k z) y) j
    (fun y => ((hdf y).differentiableAt.hasFDerivAt)) hcont hper
  simp_rw [hev] at h0
  have hi1 : IntegrableOn (fun y : R3 => (gF u₀ a y : ℂ) * (chi k y * (-(2 * π * Complex.I * (k j : ℂ))))) (Set.Icc (0 : R3) 1) :=
    ((Complex.continuous_ofReal.comp hgc).mul (hchic.mul continuous_const)).integrableOn_Icc
  have hi2 : IntegrableOn (fun y : R3 => chi k y * ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a : ℝ) : ℂ)) (Set.Icc (0 : R3) 1) :=
    (hchic.mul (Complex.continuous_ofReal.comp hDc)).integrableOn_Icc
  rw [integral_add hi1 hi2] at h0
  have e1 : ∫ y in Set.Icc (0 : R3) 1, (gF u₀ a y : ℂ) * (chi k y * (-(2 * π * Complex.I * (k j : ℂ))))
      = -(2 * π * Complex.I * (k j : ℂ)) * ∫ y in Set.Icc (0 : R3) 1, (gF u₀ a y : ℂ) * chi k y := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  have e2 : ∫ y in Set.Icc (0 : R3) 1, chi k y * ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a : ℝ) : ℂ)
      = ∫ y in Set.Icc (0 : R3) 1, ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) a : ℝ) : ℂ) * chi k y := by
    congr 1; funext y; ring
  rw [e1, e2] at h0
  linear_combination h0

theorem K10c (u₀ : E3 → E3) : IsRealField (coeff u₀) := by
  intro k i
  unfold coeff
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_neg, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I, Finset.mul_sum, map_ofNat]

theorem div_sum (u₀ : E3 → E3) (x : E3) :
    NavierStokes.Comparator.divergence u₀ x = ∑ j, fderiv ℝ u₀ x (EuclideanSpace.single j 1) j := by
  simp only [NavierStokes.Comparator.divergence]
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [EuclideanSpace.inner_single_left]

theorem K10b (u₀ : E3 → E3) (h : NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀) :
    DivFree (coeff u₀) := by
  intro k
  have hs := h.smooth
  have hp := h.isOnePeriodic
  have hcont : ∀ j : Fin 3, Continuous fun y : R3 =>
      ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) j : ℝ) : ℂ) * chi k y := by
    intro j
    have h1 : Continuous (fderiv ℝ u₀) := hs.continuous_fderiv (by simp)
    have h2 : Continuous fun y : R3 => (WithLp.toLp 2 y : E3) := Tl.continuous
    have h3 : Continuous fun y : R3 => fderiv ℝ u₀ (WithLp.toLp 2 y) := h1.comp h2
    have h4 : Continuous fun y : R3 => fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) j :=
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous.comp h3)
    have h5 : Continuous (chi k) := by
      have e : chi k = Complex.exp ∘ (fun z : R3 => Lchi k z) := by
        funext z; simp [chi, Lchi_apply]
      rw [e]; exact Complex.continuous_exp.comp (Lchi k).continuous
    exact (Complex.continuous_ofReal.comp h4).mul h5
  have e1 : ∀ j : Fin 3, (2 * π * Complex.I * (k j : ℂ)) * coeff u₀ k j
      = ∫ y in Set.Icc (0 : R3) 1,
          ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) j : ℝ) : ℂ) * chi k y := by
    intro j
    rw [coeff_eq_Icc, ← coeff_deriv u₀ hs hp k j j]
  have key : ∑ j : Fin 3, (2 * π * Complex.I * (k j : ℂ)) * coeff u₀ k j = 0 := by
    simp_rw [e1]
    rw [← integral_finset_sum _ (fun j _ => (hcont j).integrableOn_Icc)]
    have hz : ∀ y : R3, ∑ j : Fin 3,
        ((fderiv ℝ u₀ (WithLp.toLp 2 y) (EuclideanSpace.single j 1) j : ℝ) : ℂ) * chi k y = 0 := by
      intro y
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← div_sum, h.div_free]
      simp
    simp [hz]
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (2 * π * Complex.I) * ∑ j : Fin 3, (k j : ℂ) * coeff u₀ k j = 0 := by
    rw [Finset.mul_sum]
    simpa [mul_assoc] using key
  exact (mul_eq_zero.1 h2).resolve_left hne

def SmP (v : E3 → E3) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ NavierStokes.Comparator.IsOnePeriodic v

def Dj (j : Fin 3) (v : E3 → E3) : E3 → E3 := fun x => fderiv ℝ v x (EuclideanSpace.single j 1)

theorem SmP_Dj (j : Fin 3) (v : E3 → E3) (h : SmP v) : SmP (Dj j v) := by
  obtain ⟨hs, hp⟩ := h
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ v) :=
      hs.fderiv_right (by first | simp | (norm_cast; simp) | exact le_of_eq (by simp))
    exact h1.clm_apply contDiff_const
  · intro x i
    have h2 : (fun y => v (y + EuclideanSpace.single i 1)) = v := funext fun y => hp y i
    have h3 : fderiv ℝ (fun y => v (y + EuclideanSpace.single i 1)) x
        = fderiv ℝ v (x + EuclideanSpace.single i 1) := by
      first | exact fderiv_comp_add_right _ | exact fderiv_comp_add_right _ _
    rw [h2] at h3
    show fderiv ℝ v (x + EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = fderiv ℝ v x (EuclideanSpace.single j 1)
    rw [← h3]

theorem coeff_Dj (v : E3 → E3) (h : SmP v) (j : Fin 3) (k : Mode) (a : Fin 3) :
    coeff (Dj j v) k a = (2 * π * Complex.I * (k j : ℂ)) * coeff v k a := by
  rw [coeff_eq_Icc (Dj j v), coeff_eq_Icc v]
  exact coeff_deriv v h.1 h.2 k j a

def Diter (j : Fin 3) : ℕ → (E3 → E3) → (E3 → E3)
  | 0, v => v
  | n + 1, v => Dj j (Diter j n v)

theorem SmP_Diter (j : Fin 3) (v : E3 → E3) (h : SmP v) : ∀ n, SmP (Diter j n v)
  | 0 => h
  | n + 1 => SmP_Dj j _ (SmP_Diter j v h n)

theorem coeff_Diter (j : Fin 3) (v : E3 → E3) (h : SmP v) (k : Mode) (a : Fin 3) :
    ∀ n, coeff (Diter j n v) k a = (2 * π * Complex.I * (k j : ℂ)) ^ n * coeff v k a
  | 0 => by simp [Diter]
  | n + 1 => by
      show coeff (Dj j (Diter j n v)) k a = _
      rw [coeff_Dj _ (SmP_Diter j v h n), coeff_Diter j v h k a n]; ring

theorem norm_chi (k : Mode) (y : R3) : ‖chi k y‖ = 1 := by
  have h : -(2 * (π : ℂ) * Complex.I * ∑ i, (k i : ℂ) * (y i : ℂ))
      = ((-(2 * π * ∑ i, ((k i : ℤ) : ℝ) * y i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold chi; rw [h]; exact Complex.norm_exp_ofReal_mul_I _

theorem coeff_bound (v : E3 → E3) (hc : Continuous v) :
    ∃ C : ℝ, ∀ (k : Mode) (a : Fin 3), ‖coeff v k a‖ ≤ C := by
  have hcont : Continuous fun y : R3 => ‖v (WithLp.toLp 2 y)‖ := (hc.comp Tl.continuous).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : R3)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, fun k a => ?_⟩
  rw [coeff_eq_Icc]
  have hvol : volume.real (Set.Icc (0 : R3) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  have key := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : R3) 1) (C := C)
    (f := fun y : R3 => (gF v a y : ℂ) * chi k y) isCompact_Icc.measure_lt_top (fun y hy => ?_)
  · simpa [hvol] using key
  · rw [norm_mul, norm_chi, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hC y hy
    have h2 : |gF v a y| ≤ ‖v (WithLp.toLp 2 y)‖ := by
      unfold gF; rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ a
    have h3 : ‖‖v (WithLp.toLp 2 y)‖‖ = ‖v (WithLp.toLp 2 y)‖ := by simp
    linarith

theorem abs_pow_even (x : ℝ) (N : ℕ) : |x| ^ (2 * N) = (x ^ 2) ^ N := by
  rw [pow_mul, sq_abs]

theorem norm_twopiIk (k : ℤ) : ‖(2 * (π : ℂ) * Complex.I * (k : ℂ))‖ = 2 * π * |(k : ℝ)| := by
  simp [norm_mul, Complex.norm_I, abs_of_pos Real.pi_pos]

theorem decay_mixed (u₀ : E3 → E3) (h : SmP u₀) (a b c : ℕ) :
    ∃ C : ℝ, ∀ (k : Mode) (i : Fin 3),
      |((k 0 : ℤ) : ℝ)| ^ a * |((k 1 : ℤ) : ℝ)| ^ b * |((k 2 : ℤ) : ℝ)| ^ c * ‖coeff u₀ k i‖ ≤ C := by
  have h2 := SmP_Diter 2 u₀ h c
  have h1 := SmP_Diter 1 _ h2 b
  have h0 := SmP_Diter 0 _ h1 a
  obtain ⟨C, hC⟩ := coeff_bound _ h0.1.continuous
  refine ⟨C, fun k i => ?_⟩
  have e : coeff (Diter 0 a (Diter 1 b (Diter 2 c u₀))) k i =
      (2 * π * Complex.I * (k 0 : ℂ)) ^ a * ((2 * π * Complex.I * (k 1 : ℂ)) ^ b *
        ((2 * π * Complex.I * (k 2 : ℂ)) ^ c * coeff u₀ k i)) := by
    rw [coeff_Diter 0 _ h1 k i a, coeff_Diter 1 _ h2 k i b, coeff_Diter 2 _ h k i c]
  have hn : ‖coeff (Diter 0 a (Diter 1 b (Diter 2 c u₀))) k i‖ =
      (2 * π) ^ (a + b + c) * (|((k 0 : ℤ) : ℝ)| ^ a * |((k 1 : ℤ) : ℝ)| ^ b *
        |((k 2 : ℤ) : ℝ)| ^ c * ‖coeff u₀ k i‖) := by
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_twopiIk, norm_twopiIk, norm_twopiIk]
    ring
  have h1' : 1 ≤ (2 * π) ^ (a + b + c) := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hnn : 0 ≤ |((k 0 : ℤ) : ℝ)| ^ a * |((k 1 : ℤ) : ℝ)| ^ b * |((k 2 : ℤ) : ℝ)| ^ c * ‖coeff u₀ k i‖ := by
    positivity
  have hk := hC k i
  rw [hn] at hk
  exact (le_mul_of_one_le_left hnn h1').trans hk

theorem decay_prod (u₀ : E3 → E3) (h : SmP u₀) (N : ℕ) :
    ∃ C : ℝ, ∀ (k : Mode) (i : Fin 3),
      (1 + (((k 0 : ℤ) : ℝ) ^ 2) ^ N) * (1 + (((k 1 : ℤ) : ℝ) ^ 2) ^ N) * (1 + (((k 2 : ℤ) : ℝ) ^ 2) ^ N)
        * ‖coeff u₀ k i‖ ≤ C := by
  obtain ⟨C000, h000⟩ := decay_mixed u₀ h 0 0 0
  obtain ⟨C100, h100⟩ := decay_mixed u₀ h (2 * N) 0 0
  obtain ⟨C010, h010⟩ := decay_mixed u₀ h 0 (2 * N) 0
  obtain ⟨C001, h001⟩ := decay_mixed u₀ h 0 0 (2 * N)
  obtain ⟨C110, h110⟩ := decay_mixed u₀ h (2 * N) (2 * N) 0
  obtain ⟨C101, h101⟩ := decay_mixed u₀ h (2 * N) 0 (2 * N)
  obtain ⟨C011, h011⟩ := decay_mixed u₀ h 0 (2 * N) (2 * N)
  obtain ⟨C111, h111⟩ := decay_mixed u₀ h (2 * N) (2 * N) (2 * N)
  refine ⟨C000 + C100 + C010 + C001 + C110 + C101 + C011 + C111, fun k i => ?_⟩
  have g000 := h000 k i
  have g100 := h100 k i
  have g010 := h010 k i
  have g001 := h001 k i
  have g110 := h110 k i
  have g101 := h101 k i
  have g011 := h011 k i
  have g111 := h111 k i
  simp only [pow_zero, one_mul, mul_one, abs_pow_even] at g000 g100 g010 g001 g110 g101 g011 g111
  set A := (((k 0 : ℤ) : ℝ) ^ 2) ^ N with hA
  set B := (((k 1 : ℤ) : ℝ) ^ 2) ^ N with hB
  set D := (((k 2 : ℤ) : ℝ) ^ 2) ^ N with hD
  set E := ‖coeff u₀ k i‖ with hE
  have eq : (1 + A) * (1 + B) * (1 + D) * E
      = E + A * E + B * E + D * E + A * B * E + A * D * E + B * D * E + A * B * D * E := by ring
  rw [eq]
  linarith

theorem modeSq_eq (k : Mode) :
    modeSq k = ((k 0 : ℤ) : ℝ) ^ 2 + ((k 1 : ℤ) : ℝ) ^ 2 + ((k 2 : ℤ) : ℝ) ^ 2 := by
  simp [modeSq, Fin.sum_univ_three]

theorem weight_sq_eq (s : ℝ) (k : Mode) : weight s k ^ 2 = (1 + modeSq k) ^ s := by
  have hm : 0 ≤ modeSq k := by unfold modeSq; positivity
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; push_cast; ring

theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  have h2 : (0 : ℝ) < 2 ^ N := pow_pos two_pos N
  have h3 : 0 ≤ t ^ N := pow_nonneg ht N
  by_cases h : t ≤ 1
  · calc (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + t ^ N) := by nlinarith
  · push_neg at h
    calc (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * t ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + t ^ N) := by nlinarith

theorem ratio_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t ^ N) * (1 + t) ≤ 2 * (1 + t ^ (N + 1)) := by
  have h : 0 ≤ (1 - t) * (1 - t ^ N) := by
    by_cases h1 : t ≤ 1
    · exact mul_nonneg (by linarith) (by have := pow_le_one₀ ht h1 (n := N); linarith)
    · push_neg at h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by have := one_le_pow₀ h1.le (n := N); linarith)
  have e : 2 * (1 + t ^ (N + 1)) - (1 + t ^ N) * (1 + t) = (1 - t) * (1 - t ^ N) := by ring
  linarith

theorem weight_sq_le (r : ℝ) (N : ℕ) (hN : r ≤ N) (k : Mode) :
    weight r k ^ 2 ≤ 8 ^ N * ((1 + (((k 0 : ℤ) : ℝ) ^ 2) ^ N) * (1 + (((k 1 : ℤ) : ℝ) ^ 2) ^ N)
      * (1 + (((k 2 : ℤ) : ℝ) ^ 2) ^ N)) := by
  have ha0 : 0 ≤ ((k 0 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hb0 : 0 ≤ ((k 1 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hc0 : 0 ≤ ((k 2 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hm := modeSq_eq k
  have hm0 : 0 ≤ modeSq k := by rw [hm]; positivity
  have h1 : (1 + modeSq k) ^ r ≤ (1 + modeSq k) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hN
  rw [weight_sq_eq]
  refine h1.trans ?_
  rw [Real.rpow_natCast]
  have h2 : 1 + modeSq k ≤ (1 + ((k 0 : ℤ) : ℝ) ^ 2) * (1 + ((k 1 : ℤ) : ℝ) ^ 2) * (1 + ((k 2 : ℤ) : ℝ) ^ 2) := by
    rw [hm]
    nlinarith [mul_nonneg ha0 hb0, mul_nonneg hb0 hc0, mul_nonneg ha0 hc0,
      mul_nonneg (mul_nonneg ha0 hb0) hc0]
  have ea := one_add_pow_le _ ha0 N
  have eb := one_add_pow_le _ hb0 N
  have ec := one_add_pow_le _ hc0 N
  calc (1 + modeSq k) ^ N
      ≤ ((1 + ((k 0 : ℤ) : ℝ) ^ 2) * (1 + ((k 1 : ℤ) : ℝ) ^ 2) * (1 + ((k 2 : ℤ) : ℝ) ^ 2)) ^ N :=
        pow_le_pow_left₀ (by linarith) h2 N
    _ = (1 + ((k 0 : ℤ) : ℝ) ^ 2) ^ N * (1 + ((k 1 : ℤ) : ℝ) ^ 2) ^ N * (1 + ((k 2 : ℤ) : ℝ) ^ 2) ^ N := by
        rw [mul_pow, mul_pow]
    _ ≤ (2 ^ N * (1 + (((k 0 : ℤ) : ℝ) ^ 2) ^ N)) * (2 ^ N * (1 + (((k 1 : ℤ) : ℝ) ^ 2) ^ N))
          * (2 ^ N * (1 + (((k 2 : ℤ) : ℝ) ^ 2) ^ N)) := by
        refine mul_le_mul (mul_le_mul ea eb (by positivity) (by positivity)) ec (by positivity) (by positivity)
    _ = 8 ^ N * ((1 + (((k 0 : ℤ) : ℝ) ^ 2) ^ N) * (1 + (((k 1 : ℤ) : ℝ) ^ 2) ^ N)
          * (1 + (((k 2 : ℤ) : ℝ) ^ 2) ^ N)) := by
        have : (8 : ℝ) ^ N = 2 ^ N * 2 ^ N * 2 ^ N := by rw [← mul_pow, ← mul_pow]; norm_num
        rw [this]; ring

theorem cons_prod (n : ℕ) (h : ℤ → ℝ) (x : ℤ) (y : Fin n → ℤ) :
    ∏ i : Fin (n + 1), h ((Fin.cons x y : Fin (n + 1) → ℤ) i) = h x * ∏ i : Fin n, h (y i) := by
  rw [Fin.prod_univ_succ]
  simp

theorem summable_pi_prod (n : ℕ) (h : ℤ → ℝ) (h0 : ∀ z, 0 ≤ h z) (hs : Summable h) :
    Summable (fun k : Fin n → ℤ => ∏ i, h (k i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have hf' : (0 : ℤ → ℝ) ≤ h := fun z => h0 z
    have hg' : (0 : (Fin n → ℤ) → ℝ) ≤ (fun k : Fin n → ℤ => ∏ i, h (k i)) := fun k => by
      show (0 : ℝ) ≤ ∏ i, h (k i)
      exact Finset.prod_nonneg fun i _ => h0 _
    have hprod0 := Summable.mul_of_nonneg hs ih hf' hg'
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) => h p.1 * ∏ i, h (p.2 i)) := hprod0
    have hcomp : Summable ((fun k : Fin (n + 1) → ℤ => ∏ i, h (k i)) ∘
        (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ))) := by
      refine hprod.congr fun p => ?_
      obtain ⟨x, y⟩ := p
      exact (cons_prod n h x y).symm
    exact ((Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff).1 hcomp

theorem summable_h : Summable (fun n : ℤ => 1 / (1 + ((n : ℝ)) ^ 2)) := by
  have h1 : Summable (fun n : ℤ => 1 / ((n : ℝ)) ^ 2) := Real.summable_one_div_int_pow.2 (by norm_num)
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < ((n : ℝ)) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      positivity
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le hpos (by linarith)

theorem K10a (u₀ : E3 → E3) (h : NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀) :
    ∀ r, InHs r (coeff u₀) := by
  intro r i
  have hsm : SmP u₀ := ⟨h.smooth, h.isOnePeriodic⟩
  set N : ℕ := ⌈max r 0⌉₊ + 1 with hNdef
  have hrN : r ≤ N := by
    have h1 : max r 0 ≤ (⌈max r 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : r ≤ max r 0 := le_max_left _ _
    rw [hNdef]; push_cast; linarith
  obtain ⟨C, hC⟩ := decay_prod u₀ hsm (N + 1)
  obtain ⟨B, hB⟩ := coeff_bound u₀ h.smooth.continuous
  have hmaj : Summable (fun k : Mode =>
      (8 ^ (N + 1) * (C * B)) * ∏ j : Fin 3, (1 / (1 + (((k j : ℤ) : ℝ)) ^ 2))) :=
    (summable_pi_prod 3 (fun n : ℤ => 1 / (1 + ((n : ℝ)) ^ 2)) (fun z => by positivity) summable_h).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hmaj
  have ha0 : 0 ≤ ((k 0 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hb0 : 0 ≤ ((k 1 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hc0 : 0 ≤ ((k 2 : ℤ) : ℝ) ^ 2 := sq_nonneg _
  set a := ((k 0 : ℤ) : ℝ) ^ 2 with ha
  set b := ((k 1 : ℤ) : ℝ) ^ 2 with hb
  set c := ((k 2 : ℤ) : ℝ) ^ 2 with hc
  set E := ‖coeff u₀ k i‖ with hE
  have hE0 : 0 ≤ E := norm_nonneg _
  have hEB : E ≤ B := hB k i
  have hPC : (1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)) * E ≤ C := hC k i
  have hP0 : 0 ≤ (1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)) := by positivity
  have hw := weight_sq_le r N hrN k
  have hra := ratio_le a ha0 N
  have hrb := ratio_le b hb0 N
  have hrc := ratio_le c hc0 N
  have hd : 0 < (1 + a) * (1 + b) * (1 + c) := by positivity
  have hPN0 : 0 ≤ (1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N) := by positivity
  have hrat : ((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N)) * ((1 + a) * (1 + b) * (1 + c))
      ≤ 8 * ((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1))) := by
    have e : ((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N)) * ((1 + a) * (1 + b) * (1 + c))
        = ((1 + a ^ N) * (1 + a)) * ((1 + b ^ N) * (1 + b)) * ((1 + c ^ N) * (1 + c)) := by ring
    rw [e]
    calc ((1 + a ^ N) * (1 + a)) * ((1 + b ^ N) * (1 + b)) * ((1 + c ^ N) * (1 + c))
        ≤ (2 * (1 + a ^ (N + 1))) * (2 * (1 + b ^ (N + 1))) * (2 * (1 + c ^ (N + 1))) :=
          mul_le_mul (mul_le_mul hra hrb (by positivity) (by positivity)) hrc (by positivity) (by positivity)
      _ = 8 * ((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1))) := by ring

  have key : weight r k ^ 2 * E ^ 2 * ((1 + a) * (1 + b) * (1 + c)) ≤ 8 ^ (N + 1) * (C * B) := by
    have s1 : weight r k ^ 2 * E ^ 2 * ((1 + a) * (1 + b) * (1 + c))
        ≤ (8 ^ N * ((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N))) * E ^ 2 * ((1 + a) * (1 + b) * (1 + c)) := by
      have : 0 ≤ E ^ 2 * ((1 + a) * (1 + b) * (1 + c)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hw this]
    refine s1.trans ?_
    have s2 : (8 ^ N * ((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N))) * E ^ 2 * ((1 + a) * (1 + b) * (1 + c))
        = 8 ^ N * (((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N)) * ((1 + a) * (1 + b) * (1 + c))) * E ^ 2 := by ring
    rw [s2]
    have s3 : 8 ^ N * (((1 + a ^ N) * (1 + b ^ N) * (1 + c ^ N)) * ((1 + a) * (1 + b) * (1 + c))) * E ^ 2
        ≤ 8 ^ N * (8 * ((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)))) * E ^ 2 := by
      have h8 : (0 : ℝ) ≤ 8 ^ N := by positivity
      have := mul_le_mul_of_nonneg_left hrat h8
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine s3.trans ?_
    have s4 : 8 ^ N * (8 * ((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)))) * E ^ 2
        = 8 ^ (N + 1) * (((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)) * E) * E) := by ring
    rw [s4]
    have s5 : ((1 + a ^ (N + 1)) * (1 + b ^ (N + 1)) * (1 + c ^ (N + 1)) * E) * E ≤ C * B :=
      mul_le_mul hPC hEB hE0 (le_trans (mul_nonneg hP0 hE0) hPC)
    exact mul_le_mul_of_nonneg_left s5 (by positivity)
  have hprod : ∏ j : Fin 3, (1 / (1 + (((k j : ℤ) : ℝ)) ^ 2)) = 1 / ((1 + a) * (1 + b) * (1 + c)) := by
    simp [Fin.prod_univ_three, ha, hb, hc, div_eq_inv_mul, mul_inv, mul_comm, mul_assoc, mul_left_comm]
  rw [hprod, mul_one_div, le_div_iff₀ hd]
  exact key

abbrev T3 : Type := UnitAddTorus (Fin 3)

def pr : R3 → T3 := fun y i => ((y i : ℝ) : UnitAddCircle)

theorem pr_oqm : IsOpenQuotientMap pr := by
  have h := IsOpenQuotientMap.piMap (ι := Fin 3) (A := fun _ => ℝ) (B := fun _ => UnitAddCircle)
    (f := fun _ => (QuotientAddGroup.mk : ℝ → UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact h

def prC : C(R3, T3) := ⟨pr, pr_oqm.continuous⟩

theorem prC_quot : Topology.IsQuotientMap prC := pr_oqm.isQuotientMap

theorem pr_eq_iff (y y' : R3) (h : pr y = pr y') : ∀ i, ∃ m : ℤ, y' i = y i + m := by
  intro i
  have h1 : ((y i : ℝ) : UnitAddCircle) = ((y' i : ℝ) : UnitAddCircle) := congrFun h i
  have h2 : (-(y i) + y' i) ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.1 h1
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  refine ⟨m, ?_⟩
  simp at hm
  linarith

theorem continuous_gF (u₀ : E3 → E3) (hc : Continuous u₀) (a : Fin 3) : Continuous (gF u₀ a) :=
  (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp (hc.comp Tl.continuous)

theorem gF_shift (u₀ : E3 → E3) (hp : NavierStokes.Comparator.IsOnePeriodic u₀) (a : Fin 3) (y : R3)
    (i : Fin 3) (m : ℤ) : gF u₀ a (y + (m : ℝ) • (Pi.single i (1 : ℝ) : R3)) = gF u₀ a y := by
  have hper : Function.Periodic (fun t : ℝ => gF u₀ a (y + t • (Pi.single i (1 : ℝ) : R3))) 1 := by
    intro t
    have := gF_periodic u₀ hp a i (y + t • (Pi.single i (1 : ℝ) : R3))
    simpa [add_smul, add_assoc] using this
  have h2 := (hper.int_mul m) 0
  simpa using h2

theorem gF_compat (u₀ : E3 → E3) (hp : NavierStokes.Comparator.IsOnePeriodic u₀) (a : Fin 3)
    (y y' : R3) (h : pr y = pr y') : gF u₀ a y = gF u₀ a y' := by
  obtain ⟨m0, h0⟩ := pr_eq_iff y y' h 0
  obtain ⟨m1, h1⟩ := pr_eq_iff y y' h 1
  obtain ⟨m2, h2⟩ := pr_eq_iff y y' h 2
  have hy' : y' = ((y + (m0 : ℝ) • (Pi.single 0 (1 : ℝ) : R3)) + (m1 : ℝ) • (Pi.single 1 (1 : ℝ) : R3))
      + (m2 : ℝ) • (Pi.single 2 (1 : ℝ) : R3) := by
    funext i
    fin_cases i
    · simp [h0, Pi.single_apply]
    · simp [h1, Pi.single_apply]
    · simp [h2, Pi.single_apply]
  rw [hy', gF_shift u₀ hp a _ 2 m2, gF_shift u₀ hp a _ 1 m1, gF_shift u₀ hp a _ 0 m0]

def Fr (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) : C(T3, ℝ) :=
  prC_quot.lift ⟨gF u₀ a, continuous_gF u₀ hsm.1.continuous a⟩
    (fun y y' h => gF_compat u₀ hsm.2 a y y' h)

theorem Fr_pr (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) (y : R3) : Fr u₀ hsm a (pr y) = gF u₀ a y := by
  have h := congrArg (fun φ : C(R3, ℝ) => φ y) (prC_quot.lift_comp ⟨gF u₀ a, continuous_gF u₀ hsm.1.continuous a⟩
    (fun y y' h => gF_compat u₀ hsm.2 a y y' h))
  exact h

def Fc (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) : C(T3, ℂ) :=
  ⟨fun z => ((Fr u₀ hsm a z : ℝ) : ℂ), Complex.continuous_ofReal.comp (Fr u₀ hsm a).continuous⟩

theorem Fc_pr (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) (y : R3) :
    Fc u₀ hsm a (pr y) = ((gF u₀ a y : ℝ) : ℂ) := by
  show ((Fr u₀ hsm a (pr y) : ℝ) : ℂ) = _
  rw [Fr_pr]

theorem mFourier_pr (n : Mode) (y : R3) :
    UnitAddTorus.mFourier n (pr y) = Complex.exp (2 * π * Complex.I * ∑ i, (n i : ℂ) * (y i : ℂ)) := by
  have h : ∀ i : Fin 3, fourier (n i) ((y i : ℝ) : UnitAddCircle)
      = Complex.exp (2 * π * Complex.I * ((n i : ℂ) * (y i : ℂ))) := by
    intro i
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  show ∏ i : Fin 3, fourier (n i) ((y i : ℝ) : UnitAddCircle) = _
  simp_rw [h]
  rw [← Complex.exp_sum, ← Finset.mul_sum]

theorem mFourier_neg_pr (n : Mode) (y : R3) : UnitAddTorus.mFourier (-n) (pr y) = chi n y := by
  rw [mFourier_pr]
  unfold chi
  congr 1
  have h : ∀ i : Fin 3, (((-n) i : ℤ) : ℂ) * (y i : ℂ) = -((n i : ℂ) * (y i : ℂ)) := by
    intro i; simp
  simp_rw [h, Finset.sum_neg_distrib]
  ring

theorem mFourierCoeff_Fc (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) (n : Mode) :
    UnitAddTorus.mFourierCoeff (Fc u₀ hsm a) n = coeff u₀ n a := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0, coeff_eq_Icc]
  have hset : {x : R3 | ∀ i, x i ∈ Set.Ioc ((0 : R3) i) ((0 : R3) i + 1)}
      = Set.pi Set.univ (fun i => Set.Ioc ((0 : R3) i) ((1 : R3) i)) := by
    ext x; simp [Set.mem_pi]
  have hae : (Set.pi Set.univ fun i => Set.Ioc ((0 : R3) i) ((1 : R3) i)) =ᵐ[volume] Set.Icc (0 : R3) 1 := by
    rw [volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [hset, setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  have e1 : UnitAddTorus.mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) = chi n y := mFourier_neg_pr n y
  have e2 : (Fc u₀ hsm a) (fun i => ((y i : ℝ) : UnitAddCircle)) = ((gF u₀ a y : ℝ) : ℂ) := Fc_pr u₀ hsm a y
  simp only [e1, e2, smul_eq_mul]
  ring

theorem coeff_summable (u₀ : E3 → E3) (hsm : SmP u₀) (a : Fin 3) : Summable (fun n : Mode => coeff u₀ n a) := by
  obtain ⟨C, hC⟩ := decay_prod u₀ hsm 1
  have hS : Summable (fun n : Mode => C * ∏ j : Fin 3, (1 / (1 + (((n j : ℤ) : ℝ)) ^ 2))) :=
    (summable_pi_prod 3 (fun z : ℤ => 1 / (1 + ((z : ℝ)) ^ 2)) (fun z => by positivity) summable_h).mul_left C
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hS)
  have h1 := hC n a
  simp only [pow_one] at h1
  have hd : 0 < (1 + ((n 0 : ℤ) : ℝ) ^ 2) * (1 + ((n 1 : ℤ) : ℝ) ^ 2) * (1 + ((n 2 : ℤ) : ℝ) ^ 2) := by positivity
  have hprod : ∏ j : Fin 3, (1 / (1 + (((n j : ℤ) : ℝ)) ^ 2))
      = 1 / ((1 + ((n 0 : ℤ) : ℝ) ^ 2) * (1 + ((n 1 : ℤ) : ℝ) ^ 2) * (1 + ((n 2 : ℤ) : ℝ) ^ 2)) := by
    simp [Fin.prod_univ_three, div_eq_inv_mul, mul_inv, mul_comm, mul_assoc, mul_left_comm]
  rw [hprod, mul_one_div, le_div_iff₀ hd]
  linarith

theorem K10d (u₀ : E3 → E3) (h : NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀) :
    synth (coeff u₀) = u₀ := by
  have hsm : SmP u₀ := ⟨h.smooth, h.isOnePeriodic⟩
  funext x
  ext a
  have hS := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := Fc u₀ hsm a)
    (by
      have : UnitAddTorus.mFourierCoeff (Fc u₀ hsm a) = fun n => coeff u₀ n a :=
        funext fun n => mFourierCoeff_Fc u₀ hsm a n
      rw [this]; exact coeff_summable u₀ hsm a)
    (pr (WithLp.ofLp x))
  have hsum_eq : (fun n : Mode => UnitAddTorus.mFourierCoeff (Fc u₀ hsm a) n •
        UnitAddTorus.mFourier n (pr (WithLp.ofLp x)))
      = fun k => coeff u₀ k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
    funext k
    rw [mFourierCoeff_Fc, mFourier_pr, smul_eq_mul]
  rw [hsum_eq, Fc_pr] at hS
  show (∑' k : Mode, coeff u₀ k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re = u₀ x a
  rw [hS.tsum_eq, Complex.ofReal_re]
  rfl

#print axioms K10d
#print axioms K10a
#print axioms ibp_zero
#print axioms coeff_eq_Icc
#print axioms coeff_deriv
#print axioms K10c
#print axioms K10b

end
end E34P6K10

end Sec_E34P6K10

section Sec_E34P6Bind

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Real
open OpenObligations.Torus

namespace E34P6

noncomputable section

theorem k10_clay (K10 : E34P5C0.K10Stmt) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3) :
    (∀ r, InHs r (coeff c3)) ∧ DivFree (coeff c3) ∧ IsRealField (coeff c3) ∧ synth (coeff c3) = c3 :=
  K10 c3 ((E34P4C.clay_iff_cmp c3).mp ⟨h1, h2⟩)

theorem child_1_of_K10 (K10 : E34P5C0.K10Stmt) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3) :
    ∀ r : ℝ, InHs r (coeff c3) := (k10_clay K10 c3 h1 h2).1

theorem child_2_of_K10 (K10 : E34P5C0.K10Stmt) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3) :
    DivFree (coeff c3) := (k10_clay K10 c3 h1 h2).2.1

theorem child_4_of_K10 (K10 : E34P5C0.K10Stmt) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3) :
    IsRealField (coeff c3) := (k10_clay K10 c3 h1 h2).2.2.1

theorem child_3_corrected (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3) :
    coeff (E34P4.shiftMean c3) 0 = 0 := E34P4.coeff_shiftMean_zero c3

theorem bind_corrected (K10 : E34P5C0.K10Stmt) (K12 : E34P5C0.K12Stmt) :
    GlobalRegularityTorus → Clay.NavierStokes.StatementB := by
  intro hG
  unfold Clay.NavierStokes.StatementB
  intro ν hν c3 h1 h2
  have e1 := child_1_of_K10 K10 c3 h1 h2
  have e2 := child_2_of_K10 K10 c3 h1 h2
  have e4 := child_4_of_K10 K10 c3 h1 h2
  obtain ⟨s1, s2, s3, s4⟩ := (E34P4.shifted_hypotheses_iff c3).mpr ⟨e1, e2, e4⟩
  obtain ⟨w, hw⟩ := hG ν hν (coeff (E34P4.shiftMean c3)) s1 s2 s3 s4
  unfold Clay.NavierStokes.SolTorus
  exact E34P5C0.child0_shifted K10 K12 hG ν hν c3 h1 h2 w hw

theorem bind_corrected_as_BindCoreToClayB (K10 : E34P5C0.K10Stmt) (K12 : E34P5C0.K12Stmt) :
    GlobalRegularityTorus → Clay.NavierStokes.StatementB := bind_corrected K10 K12

theorem K10_proved : E34P5C0.K10Stmt :=
  fun u₀ h => ⟨E34P6K10.K10a u₀ h, E34P6K10.K10b u₀ h, E34P6K10.K10c u₀, E34P6K10.K10d u₀ h⟩

theorem bind_corrected_K12_only (K12 : E34P5C0.K12Stmt) :
    GlobalRegularityTorus → Clay.NavierStokes.StatementB := bind_corrected K10_proved K12

#print axioms K10_proved
#print axioms bind_corrected_K12_only
#print axioms k10_clay
#print axioms child_3_corrected
#print axioms bind_corrected

end
end E34P6
end Sec_E34P6Bind
