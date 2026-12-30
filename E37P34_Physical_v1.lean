import E37P34_Middle_v3
import E37P20_Physical_v1

set_option autoImplicit false

open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Duration

namespace Jacobs.Geometry.Middle

theorem solTorus_of_global {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (g : ∃ w : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (coeff (E34P4.shiftMean c3)) w) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce := by
  have e1 := E34P6.child_1_of_K10 E34P6.K10_proved c3 h1 h2
  have e2 := E34P6.child_2_of_K10 E34P6.K10_proved c3 h1 h2
  have e4 := E34P6.child_4_of_K10 E34P6.K10_proved c3 h1 h2
  obtain ⟨s1, s2, _, s4⟩ := (E34P4.shifted_hypotheses_iff c3).mpr ⟨e1, e2, e4⟩
  obtain ⟨w, hw⟩ := g
  have hcmp : NavierStokes.Comparator.InitialVelocityConditionPeriodic (E34P4.shiftMean c3) :=
    (E34P4C.clay_iff_cmp _).mp ⟨E34P4.shiftMean_smoothDivFree h1, E34P4.shiftMean_periodic h2⟩
  obtain ⟨hall, hdf, hreal, hsyn⟩ := E34P6.K10_proved _ hcmp
  obtain ⟨p, hp⟩ := E35P4H.K12_proved ν hν _ hall hdf hreal w hw
  rw [hsyn] at hp
  have hk := E34P5K11.K11 ν c3 (E34P4.meanOf c3) (fun x t => synth (w t) x) p hp
  obtain ⟨hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩ := E34P5C0.cmp_to_clay ν c3 _ _ hk
  exact ⟨_, _, hns, hdiv, hinit, hpv, hpp, hsv, hsp⟩

theorem solTorus_of_midControlled {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (D : Data (coeff (E34P4.shiftMean c3))) (h : MidControlled ν (coeff (E34P4.shiftMean c3))) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce :=
  solTorus_of_global hν c3 h1 h2 (global_of_midControlled hν D h)

theorem solTorus_of_shear {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    {S R : Finset Mode} {V w : Mode → ℂ} (h : Shear S R V w) (e : coeff (E34P4.shiftMean c3) = shearD V w) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce := by
  refine solTorus_of_midControlled hν c3 h1 h2 ?_ ?_
  · rw [e]; exact h.data
  · rw [e]; exact shear_midControlled h hν

end Jacobs.Geometry.Middle

#print axioms Jacobs.Geometry.Middle.solTorus_of_midControlled
#print axioms Jacobs.Geometry.Middle.solTorus_of_shear
