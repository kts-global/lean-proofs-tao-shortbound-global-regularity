import E37P34_Physical_v1

set_option autoImplicit false

open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Duration

namespace Jacobs.Geometry.Middle

theorem solTorus_synth_of_global {ν : ℝ} (hν : 0 < ν) {u₀ : Field} (D : Data u₀)
    (g : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce := by
  obtain ⟨u, hu⟩ := g
  obtain ⟨p, hp⟩ := E35P4H.K12_proved ν hν u₀ D.smooth D.div D.real u hu
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := E34P5C0.cmp_to_clay ν _ _ _ hp
  exact ⟨_, _, hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩

theorem solTorus_synth_shear {ν : ℝ} (hν : 0 < ν) {S R : Finset Mode} {V w : Mode → ℂ} (h : Shear S R V w) :
    Clay.NavierStokes.SolTorus ν (synth (shearD V w)) Clay.NavierStokes.zeroForce :=
  solTorus_synth_of_global hν h.data (global_of_midControlled hν h.data (shear_midControlled h hν))

def exS : Finset Mode := {![1,0,0], ![-1,0,0]}
def exR : Finset Mode := {![1,1,0], ![-1,-1,0]}
noncomputable def exV (A : ℝ) : Mode → ℂ := fun k => if k ∈ exS then (A : ℂ) else 0
noncomputable def exW (B : ℝ) : Mode → ℂ := fun k => if k ∈ exR then (B : ℂ) else 0

lemma exS_neg (k : Mode) : -k ∈ exS ↔ k ∈ exS := by
  have h : ∀ k : Mode, k ∈ exS → -k ∈ exS := by decide
  exact ⟨fun c => by simpa using h _ c, h k⟩

lemma exR_neg (k : Mode) : -k ∈ exR ↔ k ∈ exR := by
  have h : ∀ k : Mode, k ∈ exR → -k ∈ exR := by decide
  exact ⟨fun c => by simpa using h _ c, h k⟩

theorem shear_example (A B : ℝ) : Shear exS exR (exV A) (exW B) where
  Voff k hk := by simp [exV, hk]
  woff k hk := by simp [exW, hk]
  Vline := by decide
  wplane := by decide
  Sneg := by decide
  Vreal k := by simp only [exV, exS_neg]; split_ifs <;> simp
  wreal k := by simp only [exW, exR_neg]; split_ifs <;> simp
  Vmean := by
    have : (0 : Mode) ∉ exS := by decide
    simp [exV, this]
  wmean := by
    have : (0 : Mode) ∉ exR := by decide
    simp [exW, this]

theorem solTorus_example {ν : ℝ} (hν : 0 < ν) (A B : ℝ) :
    Clay.NavierStokes.SolTorus ν (synth (shearD (exV A) (exW B))) Clay.NavierStokes.zeroForce :=
  solTorus_synth_shear hν (shear_example A B)

end Jacobs.Geometry.Middle

#print axioms Jacobs.Geometry.Middle.solTorus_synth_shear
#print axioms Jacobs.Geometry.Middle.solTorus_example
