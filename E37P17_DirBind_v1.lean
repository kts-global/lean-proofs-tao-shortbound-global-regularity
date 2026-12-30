import E37P29_Preserve_v2
import E37P14_Closed2_v2
import E37P17_DirClosed_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus OpenObligations.Torus.Energy

namespace E37P17

theorem solutionFacts_of_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) : SolutionFacts T u where
  h3 := inHs3_along hs hu
  divF := fun t ht => Jacobs.Geometry.Preserve.divFree_preserved 2 1 T u₀ u hu hd t ht
  realF := fun t ht =>
    Jacobs.Geometry.Preserve.real_preserved 2 1 T u₀ u (by norm_num) one_pos hu hr t ht
  meanZero := fun t ht => by
    rw [zero_mode_const hu ht]
    exact h0
  gradCont := gradSq_cont hu
  lapInt := (gradient_balance hT one_pos hu hd hr).1
  prodInt := E37P11.D_intervalIntegrable hu hd hr hT
  incr := fun s hs' t ht hst => E37P11.gradSq_increment hu hd hr hs'.1 hst ht.2

theorem gradSq_closed_direct_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hsmall : cDir * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, cDir * gradSq (u t) ≤ 1 := by
  have F := solutionFacts_of_mild hs hu hd hr hT h0
  have hs0 : cDir * gradSq (u 0) ≤ 1 := by
    rw [hu.initial]
    exact hsmall
  exact gradSq_closed_direct F hT hs0

theorem gradSq_decay_direct_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hsmall : cDir * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      gradSq u₀ * Real.exp (-(8 * Real.pi ^ 2 * (1 - Real.sqrt (cDir * gradSq u₀)) * t)) := by
  have F := solutionFacts_of_mild hs hu hd hr hT h0
  have hs0 : cDir * gradSq (u 0) ≤ 1 := by
    rw [hu.initial]
    exact hsmall
  have h := gradSq_decay_direct F hT hs0
  rw [hu.initial] at h
  exact h

end E37P17

#print axioms E37P17.solutionFacts_of_mild
#print axioms E37P17.gradSq_closed_direct_mild
#print axioms E37P17.gradSq_decay_direct_mild
