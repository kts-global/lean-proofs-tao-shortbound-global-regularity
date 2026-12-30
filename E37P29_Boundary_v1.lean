import E37P29_Whole_v4

set_option autoImplicit false

open scoped Real

namespace Jacobs.Geometry.Whole

theorem solR3_old_boundary {ν : ℝ} (hν : 0 < ν) (c0 : E37P22.E → E37P22.E)
    (h : Clay.NavierStokes.SmoothDivFree c0) (hd : Clay.NavierStokes.Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolR3 ν c0 Clay.NavierStokes.zeroForce := by
  refine solR3_sharp hν c0 h hd (lt_of_le_of_lt hsmall ?_)
  have p : 0 < π ^ 2 * ν ^ 4 := by positivity
  nlinarith

end Jacobs.Geometry.Whole

#print axioms Jacobs.Geometry.Whole.solR3_old_boundary
