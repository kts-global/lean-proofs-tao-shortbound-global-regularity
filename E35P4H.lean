import E34P6Bind
import E35P4G

set_option autoImplicit false

namespace OpenObligations.Torus

theorem S547_K12_mild_is_classical (ν : ℝ) (hν : 0 < ν) (u₀ : Field) (hall : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (u : ℝ → Field) (hg : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν (synth u₀) (f := 0)
        (fun x t => synth (u t) x) p :=
  E35P4G.K12_parent ν hν u₀ hall hd hr u hg

end OpenObligations.Torus

namespace E35P4H

theorem K12_proved : E34P5C0.K12Stmt :=
  fun ν hν u₀ hall hd hr u hg => OpenObligations.Torus.S547_K12_mild_is_classical ν hν u₀ hall hd hr u hg

theorem bind_discharged : OpenObligations.Torus.GlobalRegularityTorus → Clay.NavierStokes.StatementB :=
  E34P6.bind_corrected_K12_only K12_proved

theorem R310_bridge_torus_to_B_discharged : OpenObligations.Torus.GlobalRegularityTorus → Clay.NavierStokes.StatementB :=
  bind_discharged

set_option pp.fullNames true
#check @OpenObligations.Torus.S547_K12_mild_is_classical
#print axioms OpenObligations.Torus.S547_K12_mild_is_classical
#print axioms K12_proved
#print axioms bind_discharged
#print axioms R310_bridge_torus_to_B_discharged

end E35P4H
