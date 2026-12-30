import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace NavierStokes.ProblemStatement

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev SpaceTime := ℝ × Space

abbrev VelocityField := SpaceTime → Space
abbrev PressureField := SpaceTime → ℝ

def coordinateVector (i : Fin 3) : Space := EuclideanSpace.single i 1

def preSingularDomain : Set SpaceTime := Ico 0 1 ×ˢ univ

def futureDomain : Set SpaceTime := Ici 0 ×ˢ univ

def UnitSpatialPeriodsOn {V : Type*} (times : Set ℝ) (g : SpaceTime → V) : Prop :=
  ∀ t ∈ times, ∀ x : Space, ∀ i : Fin 3,
    g (t, x + coordinateVector i) = g (t, x)

def temporalDerivative (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  fderiv ℝ (fun s : ℝ => u (s, x)) t 1

def spatialDerivative (u : VelocityField) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  fderiv ℝ (fun y : Space => u (t, y)) x

def advection (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  spatialDerivative u t x (u (t, x))

def spatialDivergence (u : VelocityField) (t : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, (spatialDerivative u t x (coordinateVector i)) i

def pressureGradient (p : PressureField) (t : ℝ) (x : Space) : Space :=
  ∑ i : Fin 3,
    (fderiv ℝ (fun y : Space => p (t, y)) x (coordinateVector i)) • coordinateVector i

def spatialLaplacian (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  ∑ i : Fin 3,
    fderiv ℝ (fun y : Space => spatialDerivative u t y (coordinateVector i))
      x (coordinateVector i)

def navierStokesResidual (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) : Space :=
  temporalDerivative u t x + advection u t x - spatialLaplacian u t x +
    pressureGradient p t x

def CompactFutureTimeSupport (f : VelocityField) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : Space, f (t, x) = 0

def SpeedUnboundedAtOne (u : VelocityField) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ →
    ∃ t : ℝ, ∃ x : Space, t ∈ Ioo 0 1 ∧ 1 - δ < t ∧ M < ‖u (t, x)‖

structure CandidateProperties (u : VelocityField) (p : PressureField)
    (f : VelocityField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  force_smooth : ContDiffOn ℝ ∞ f futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ico 0 1) u
  pressure_periodic : UnitSpatialPeriodsOn (Ico 0 1) p
  force_periodic : UnitSpatialPeriodsOn (Ici 0) f
  zero_initial_velocity : ∀ x : Space, u (0, x) = 0
  force_time_support : CompactFutureTimeSupport f
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
    navierStokesResidual u p t x = f (t, x)
  speed_unbounded : SpeedUnboundedAtOne u

def candidateStatement : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
    CandidateProperties u p f

theorem smooth_at_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    ContDiffAt ℝ ∞ g (t, x) := by
  exact hg.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)

theorem unit_period_negative {V : Type*} {times : Set ℝ} {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn times g) {t : ℝ} (ht : t ∈ times)
    (x : Space) (i : Fin 3) :
    g (t, x - coordinateVector i) = g (t, x) := by
  have h := hg t ht (x - coordinateVector i) i
  simpa only [sub_add_cancel] using h.symm

@[simp] theorem zero_residual (t : ℝ) (x : Space) :
    navierStokesResidual (fun _ => 0) (fun _ => 0) t x = 0 := by
  simp [navierStokesResidual, temporalDerivative, advection, spatialLaplacian,
    spatialDerivative, pressureGradient]

theorem zero_force_time_support : CompactFutureTimeSupport (fun _ => 0) := by
  exact ⟨0, le_refl 0, fun _ _ _ => rfl⟩

theorem zero_velocity_not_unbounded : ¬ SpeedUnboundedAtOne (fun _ => 0) := by
  intro h
  obtain ⟨t, x, _, _, hlarge⟩ := h 1 zero_lt_one 1 zero_lt_one
  have hlt : (1 : ℝ) < 0 := by simpa only [norm_zero] using hlarge
  exact (not_lt_of_ge zero_le_one) hlt

theorem unbounded_speed_excludes_uniform_bound {u : VelocityField}
    (h : SpeedUnboundedAtOne u) :
    ¬ ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, ‖u (t, x)‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hpositive : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨t, x, ht, _, hlarge⟩ := h (max C 1) hpositive 1 zero_lt_one
  have hbound := (hC t ⟨ht.1.le, ht.2⟩ x).trans (le_max_left C 1)
  exact (not_lt_of_ge hbound) hlarge

end NavierStokes.ProblemStatement
