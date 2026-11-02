import Mathlib
import ComparatorChallenges.NavierStokesComplete

/-!
# OpenObligations.Torus.Core (S476): the periodic local theory, as exact statements

The originating project listed its open obligations in this file as unproved statements. This package ships none of them (they were removed, see docs/PRUNING.md). Nothing in this file is claimed as a result.
The torus is the authors' ℝ³/ℤ³ (1-periodic: `IsOnePeriodic`), so the Fourier modes are `exp (2π i k·x)` and the heat rate is `4π²ν|k|²`.
Their definitions (`OptionB`, `InitialVelocityConditionPeriodic`, `NavierStokesExistenceAndSmoothnessPeriodic`) are used unchanged.
-/

open scoped BigOperators Real
open Set MeasureTheory

namespace OpenObligations.Torus

noncomputable section

abbrev Mode := Fin 3 → ℤ
abbrev Vec := Fin 3 → ℂ
abbrev Field := Mode → Vec

def modeSq (k : Mode) : ℝ := ∑ i, ((k i : ℤ) : ℝ) ^ 2
def waveSq (k : Mode) : ℝ := 4 * π ^ 2 * modeSq k
/-- `weight s k ^ 2 = (1 + |k|²)^s`. -/
def weight (s : ℝ) (k : Mode) : ℝ := (1 + modeSq k) ^ (s / 2)

def InHsS (s : ℝ) (f : Mode → ℂ) : Prop := Summable fun k => weight s k ^ 2 * ‖f k‖ ^ 2
def hsNormSqS (s : ℝ) (f : Mode → ℂ) : ℝ := ∑' k, weight s k ^ 2 * ‖f k‖ ^ 2
def hsNormS (s : ℝ) (f : Mode → ℂ) : ℝ := Real.sqrt (hsNormSqS s f)

def InHs (s : ℝ) (u : Field) : Prop := ∀ i, InHsS s fun k => u k i
def hsNormSq (s : ℝ) (u : Field) : ℝ := ∑ i, hsNormSqS s fun k => u k i
def hsNorm (s : ℝ) (u : Field) : ℝ := Real.sqrt (hsNormSq s u)

def DivFree (u : Field) : Prop := ∀ k, ∑ i, (k i : ℂ) * u k i = 0
def IsRealField (u : Field) : Prop := ∀ k i, u (-k) i = star (u k i)

def conv (f g : Mode → ℂ) : Mode → ℂ := fun k => ∑' j, f j * g (k - j)

def leray (k : Mode) (w : Vec) : Vec :=
  if k = 0 then 0 else fun a => w a - ((∑ i, (k i : ℂ) * w i) / ((modeSq k : ℝ) : ℂ)) * (k a : ℂ)
def lerayField (u : Field) : Field := fun k => leray k (u k)

def heatMult (ν t : ℝ) (k : Mode) : ℝ := Real.exp (-(ν * waveSq k * t))
def heat (ν t : ℝ) (u : Field) : Field := fun k a => (heatMult ν t k : ℂ) * u k a

/-- Fourier coefficients of `(u·∇)u`: `(2πi) Σ_j (û(j)·(k-j)) û(k-j)`. -/
def nonlin (u : Field) : Field := fun k a =>
  (2 * π * Complex.I) * ∑' j : Mode, (∑ i, u j i * ((k - j) i : ℂ)) * u (k - j) a

/-- Mild (Duhamel) solution on `[0,T]`, continuous into `H^s`. -/
structure MildSolution (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field) : Prop where
  initial : u 0 = u₀
  inHs : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t)
  continuous : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
    hsNormSq s (u t' - u t) < ε
  duhamel : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
    u t k = (fun a => (heatMult ν t k : ℂ) * u₀ k a) -
      ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a) : Vec)

/-- Maximal mild solution with lifespan `Tstar ∈ (0,∞]`. -/
structure IsMaximalMild (s ν : ℝ) (u₀ : Field) (Tstar : ENNReal) (u : ℝ → Field) : Prop where
  pos : 0 < Tstar
  mild : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tstar → MildSolution s ν T u₀ u
  maximal : ∀ (T' : ℝ) (v : ℝ → Field), Tstar < ENNReal.ofReal T' →
    ¬ (MildSolution s ν T' u₀ v ∧ ∀ t, 0 ≤ t → ENNReal.ofReal t < Tstar → v t = u t)

/-! ## K1–K4: the function-space and operator layer -/


/-! ## K5–K8: the Fujita–Kato local theory and the first global theorem -/


/-! ## K9–K12: the bridge to the authors' definitions on ℝ³/ℤ³ -/

/-- The velocity field with Fourier coefficients `u`. -/
def synth (u : Field) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a =>
    (∑' k : Mode, u k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re

/-- Fourier coefficients of a 1-periodic field, over the unit cube. -/
def coeff (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Field := fun k a =>
  ∫ x in {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Ico (0 : ℝ) 1},
    (u₀ x a : ℂ) * Complex.exp (-(2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)))


/-! ## The reduction for B, forward direction.
Its single open core is `GlobalRegularityTorus`; K10, K11, K12 are the bridges it consumes. -/

def GlobalRegularityTorus : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → u₀ 0 = 0 → IsRealField u₀ →
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u


end

end OpenObligations.Torus
