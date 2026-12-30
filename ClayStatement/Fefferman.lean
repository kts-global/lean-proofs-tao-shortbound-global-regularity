import Mathlib

noncomputable section
open MeasureTheory RealInnerProductSpace

namespace Clay.NavierStokes

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def e (j : Fin 3) : E3 := EuclideanSpace.single j 1

def dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E3 → F) (j : Fin 3) (x : E3) : F :=
  fderiv ℝ g x (e j)

def comp (v : E3) (j : Fin 3) : ℝ := ⟪v, e j⟫

def lap (g : E3 → E3) (x : E3) : E3 := ∑ j, dx (fun y => dx g j y) j x

def grad (q : E3 → ℝ) (x : E3) : E3 := ∑ i, dx q i x • e i

def div (g : E3 → E3) (x : E3) : ℝ := ∑ j, comp (dx g j x) j

def advect (g : E3 → E3) (x : E3) : E3 := ∑ j, comp (g x) j • dx g j x

def halfSpace : Set (ℝ × E3) := {z | 0 ≤ z.1}

def NSEq (ν : ℝ) (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) (f : ℝ → E3 → E3) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E3,
    derivWithin (fun s => u s x) (Set.Ici 0) t + advect (u t) x
      = ν • lap (u t) x - grad (p t) x + f t x

def DivFree (u : ℝ → E3 → E3) : Prop := ∀ t : ℝ, 0 ≤ t → ∀ x, div (u t) x = 0

def Initial (u : ℝ → E3 → E3) (u0 : E3 → E3) : Prop := ∀ x, u 0 x = u0 x

def SmoothHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → E3 → F) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => g z.1 z.2) halfSpace

def SmoothDivFree (u0 : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u0 ∧ ∀ x, div u0 x = 0

def Decay (u0 : E3 → E3) : Prop :=
  ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u0 x‖ ≤ C / (1 + ‖x‖) ^ K

def ForceR3 (f : ℝ → E3 → E3) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => f z.1 z.2) halfSpace ∧
  ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x,
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × E3 => f z.1 z.2) halfSpace (t, x)‖
      ≤ C / (1 + ‖x‖ + t) ^ K

def FiniteEnergy (u : ℝ → E3 → E3) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    Integrable (fun x => ‖u t x‖ ^ 2) ∧ ∫ x, ‖u t x‖ ^ 2 < C

def PeriodicDatum (u0 : E3 → E3) : Prop := ∀ j x, u0 (x + e j) = u0 x

def PeriodicField {F : Type*} (g : ℝ → E3 → F) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ j x, g t (x + e j) = g t x

def ForceTorus (f : ℝ → E3 → E3) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => f z.1 z.2) halfSpace ∧
  (∀ t : ℝ, 0 ≤ t → ∀ j x, f t (x + e j) = f t x) ∧
  ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x,
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × E3 => f z.1 z.2) halfSpace (t, x)‖
      ≤ C / (1 + t) ^ K

def zeroForce : ℝ → E3 → E3 := fun _ _ => 0

def SolR3 (ν : ℝ) (u0 : E3 → E3) (f : ℝ → E3 → E3) : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
    NSEq ν u p f ∧ DivFree u ∧ Initial u u0 ∧
    SmoothHalf u ∧ SmoothHalf p ∧ FiniteEnergy u

def SolTorus (ν : ℝ) (u0 : E3 → E3) (f : ℝ → E3 → E3) : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
    NSEq ν u p f ∧ DivFree u ∧ Initial u u0 ∧
    PeriodicField u ∧ PeriodicField p ∧ SmoothHalf u ∧ SmoothHalf p

def StatementA : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : E3 → E3,
    SmoothDivFree u0 → Decay u0 → SolR3 ν u0 zeroForce

def StatementB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : E3 → E3,
    SmoothDivFree u0 → PeriodicDatum u0 → SolTorus ν u0 zeroForce

def StatementC : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ (u0 : E3 → E3) (f : ℝ → E3 → E3),
    SmoothDivFree u0 ∧ Decay u0 ∧ ForceR3 f ∧ ¬ SolR3 ν u0 f

def StatementD : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ (u0 : E3 → E3) (f : ℝ → E3 → E3),
    SmoothDivFree u0 ∧ PeriodicDatum u0 ∧ ForceTorus f ∧ ¬ SolTorus ν u0 f

def ClayNavierStokes : Prop :=
  StatementA ∨ StatementB ∨ StatementC ∨ StatementD

end Clay.NavierStokes
