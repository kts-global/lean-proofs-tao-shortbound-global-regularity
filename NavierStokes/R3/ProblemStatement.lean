import NavierStokes.ProblemStatement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Support

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokesR3.ProblemStatement

abbrev Space := NavierStokes.ProblemStatement.Space

abbrev SpaceTime := NavierStokes.ProblemStatement.SpaceTime

abbrev VelocityField := NavierStokes.ProblemStatement.VelocityField
abbrev PressureField := NavierStokes.ProblemStatement.PressureField

abbrev preSingularDomain := NavierStokes.ProblemStatement.preSingularDomain

abbrev futureDomain := NavierStokes.ProblemStatement.futureDomain

def positiveTimeDomain : Set SpaceTime := Ioi 0 ×ˢ univ

def navierStokesResidual (ν : ℝ) (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) : Space :=
  NavierStokes.ProblemStatement.temporalDerivative u t x +
    NavierStokes.ProblemStatement.advection u t x -
    ν • NavierStokes.ProblemStatement.spatialLaplacian u t x +
    NavierStokes.ProblemStatement.pressureGradient p t x

def CompactPositiveTimeSupport (f : VelocityField) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ positiveTimeDomain

def SquareIntegrableAtTime (u : VelocityField) (t : ℝ) : Prop :=
  Integrable (fun x : Space => ‖u (t, x)‖ ^ 2) (volume : Measure Space)

def kineticEnergy (u : VelocityField) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : Space, ‖u (t, x)‖ ^ 2 ∂(volume : Measure Space)

def UniformFiniteEnergy (times : Set ℝ) (u : VelocityField) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ times,
    SquareIntegrableAtTime u t ∧ kineticEnergy u t ≤ E

abbrev SpeedUnboundedAtOne := NavierStokes.ProblemStatement.SpeedUnboundedAtOne

structure CandidateProperties (ν : ℝ) (u : VelocityField) (p : PressureField)
    (f : VelocityField) (K : Set Space) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  support_compact : IsCompact K
  velocity_support : ∀ t ∈ Ico (0 : ℝ) 1,
    tsupport (fun x : Space => u (t, x)) ⊆ K
  pressure_support : ∀ t ∈ Ico (0 : ℝ) 1,
    tsupport (fun x : Space => p (t, x)) ⊆ K
  force_smooth : ContDiff ℝ ∞ f
  force_support : CompactPositiveTimeSupport f
  zero_initial_velocity : ∀ x : Space, u (0, x) = 0
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space,
    NavierStokes.ProblemStatement.spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
    navierStokesResidual ν u p t x = f (t, x)
  energy_bounded : UniformFiniteEnergy (Ico 0 1) u
  speed_unbounded : SpeedUnboundedAtOne u

structure Candidate (ν : ℝ) where
  velocity : VelocityField
  pressure : PressureField
  force : VelocityField
  support : Set Space
  properties : CandidateProperties ν velocity pressure force support

structure GlobalFiniteEnergySolution (ν : ℝ) (f : VelocityField) where
  velocity : VelocityField
  pressure : PressureField
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ pressure futureDomain
  zero_initial_velocity : ∀ x : Space, velocity (0, x) = 0
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : Space,
    NavierStokes.ProblemStatement.spatialDivergence velocity t x = 0
  navier_stokes : ∀ t ∈ Ioi (0 : ℝ), ∀ x : Space,
    navierStokesResidual ν velocity pressure t x = f (t, x)
  energy_bounded : UniformFiniteEnergy (Ici 0) velocity

def candidateStatement (ν : ℝ) : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
    CandidateProperties ν u p f K

def coreBreakdownStatement : Prop :=
  ∀ ν : ℝ, 0 < ν → candidateStatement ν

def breakdownStatement : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f)

theorem candidateStatement_iff_nonempty (ν : ℝ) :
    candidateStatement ν ↔ Nonempty (Candidate ν) := by
  constructor
  · rintro ⟨u, p, f, K, h⟩
    exact ⟨⟨u, p, f, K, h⟩⟩
  · rintro ⟨c⟩
    exact ⟨c.velocity, c.pressure, c.force, c.support, c.properties⟩

@[simp] theorem residual_at_viscosity_one (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    navierStokesResidual 1 u p t x =
      NavierStokes.ProblemStatement.navierStokesResidual u p t x := by
  simp [navierStokesResidual, NavierStokes.ProblemStatement.navierStokesResidual]

theorem CompactPositiveTimeSupport.eq_zero_of_nonpos {f : VelocityField}
    (hf : CompactPositiveTimeSupport f) {t : ℝ} (ht : t ≤ 0) (x : Space) :
    f (t, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact (not_lt_of_ge ht) (hf.2 h).1

theorem UniformFiniteEnergy.mono {times shorter : Set ℝ} {u : VelocityField}
    (hu : UniformFiniteEnergy times u) (hsub : shorter ⊆ times) :
    UniformFiniteEnergy shorter u := by
  obtain ⟨E, hE, hu⟩ := hu
  exact ⟨E, hE, fun t ht => hu t (hsub ht)⟩

theorem zero_force_has_global_solution (ν : ℝ) :
    Nonempty (GlobalFiniteEnergySolution ν (fun _ => 0)) := by
  refine ⟨{
    velocity := fun _ => 0
    pressure := fun _ => 0
    velocity_smooth := contDiff_const.contDiffOn
    pressure_smooth := contDiff_const.contDiffOn
    zero_initial_velocity := fun _ => rfl
    divergence_free := ?_
    navier_stokes := ?_
    energy_bounded := ?_
  }⟩
  · intro t ht x
    simp [NavierStokes.ProblemStatement.spatialDivergence,
      NavierStokes.ProblemStatement.spatialDerivative]
  · intro t ht x
    simp [navierStokesResidual, NavierStokes.ProblemStatement.temporalDerivative,
      NavierStokes.ProblemStatement.advection,
      NavierStokes.ProblemStatement.spatialLaplacian,
      NavierStokes.ProblemStatement.spatialDerivative,
      NavierStokes.ProblemStatement.pressureGradient]
  · refine ⟨0, le_refl 0, ?_⟩
    intro t ht
    constructor
    · simp [SquareIntegrableAtTime]
    · simp [kineticEnergy]

theorem breakdown_implies_core (h : breakdownStatement) : coreBreakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, _⟩ := h ν hν
  exact ⟨u, p, f, K, hc⟩

end NavierStokesR3.ProblemStatement
