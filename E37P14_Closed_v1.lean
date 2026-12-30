import E37P29_Preserve_v2
import E37P14_Bar_v1
import E37P14_Sqrt_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

theorem inHs3_along {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) : ∀ t ∈ Icc (0 : ℝ) T, InHs 3 (u t) := by
  have h3 := OpenObligations.Torus.Smooth.K6_smoothing 2 1 T (by norm_num) one_pos u₀ u hu 3
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · have h00 : u t = u₀ := by
      rw [← h0]
      exact hu.initial
    rw [h00]
    exact hs 3
  · exact h3 t ⟨hpos, ht.2⟩

theorem prod_bound_sqrt {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) :
    ∀ t ∈ Icc (0 : ℝ) T,
      stretching (u t) - lapSq (u t) ≤ (Real.sqrt ((smallK - 1) * gradSq (u t)) - 1) * lapSq (u t) := by
  intro t ht
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 1 T u₀ u hu hd
  have hrt := Jacobs.Geometry.Preserve.real_preserved 2 1 T u₀ u (by norm_num) one_pos hu hr
  have h := stretching_le_sqrt_any (inHs3_along hs hu t ht) (hdt t ht) (hrt t ht)
  linarith

theorem prod_bound_quad {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) :
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (stretching (u t) - lapSq (u t)) ≤ ((smallK - 1) * gradSq (u t) - 1) * lapSq (u t) := by
  intro t ht
  have hK1 := smallK_sub_one_nn
  have hp := prod_bound_sqrt hs hu hd hr t ht
  have hH := lapSq_nn (u t)
  have hx2 : Real.sqrt ((smallK - 1) * gradSq (u t)) ^ 2 = (smallK - 1) * gradSq (u t) :=
    Real.sq_sqrt (mul_nonneg hK1 (gradSq_nn _))
  have hx2H : Real.sqrt ((smallK - 1) * gradSq (u t)) ^ 2 * lapSq (u t) =
      (smallK - 1) * gradSq (u t) * lapSq (u t) := by rw [hx2]
  nlinarith [mul_nonneg hH (sq_nonneg (Real.sqrt ((smallK - 1) * gradSq (u t)) - 1)), hx2H, hp]

theorem gradSq_closed_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (hsmall : (smallK - 1) * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, (smallK - 1) * gradSq (u t) ≤ 1 := by
  have hK1 := smallK_sub_one_nn
  have hdiff := prod_bound_quad hs hu hd hr
  obtain ⟨hl, -, -⟩ := gradient_balance hT one_pos hu hd hr
  have hGc : ContinuousOn (fun t => gradSq (u t)) (Icc (0 : ℝ) T) := gradSq_cont hu
  have hD := E37P11.D_intervalIntegrable hu hd hr hT
  have h0' : (smallK - 1) * gradSq (u 0) ≤ 1 := by
    rw [hu.initial]
    exact hsmall
  exact E37P14.barrier_closed (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (K := smallK - 1)
    hT hK1 hGc hD hl (fun t _ => lapSq_nn _)
    (fun s hs' t ht hst => E37P11.gradSq_increment hu hd hr hs'.1 hst ht.2) hdiff h0'

theorem gradSq_antitone_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (hsmall : (smallK - 1) * gradSq u₀ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → gradSq (u t) ≤ gradSq (u s) := by
  have hdiff := prod_bound_quad hs hu hd hr
  have hcl := gradSq_closed_small hs hu hd hr hT hsmall
  obtain ⟨hl, -, -⟩ := gradient_balance hT one_pos hu hd hr
  have hD := E37P11.D_intervalIntegrable hu hd hr hT
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (kap := 0)
    hT hD hl (fun s hs' t ht hst => E37P11.gradSq_increment hu hd hr hs'.1 hst ht.2)
    (fun t ht => by
      have h1 := hdiff t ht
      have h2 := hcl t ht
      have hH := lapSq_nn (u t)
      show 2 * (stretching (u t) - lapSq (u t)) ≤ -0 * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) hH, h1])
  intro s hs' t ht hst
  have h := key s hs' t ht hst
  simpa using h

theorem gradSq_reserve_small {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (hsmall : (smallK - 1) * gradSq u₀ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      gradSq (u t) + 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)) * ∫ r in s..t, lapSq (u r)
        ≤ gradSq (u s) := by
  have hK1 := smallK_sub_one_nn
  have hprod := prod_bound_sqrt hs hu hd hr
  have hanti := gradSq_antitone_small hs hu hd hr hT hsmall
  obtain ⟨hl, -, -⟩ := gradient_balance hT one_pos hu hd hr
  have hD := E37P11.D_intervalIntegrable hu hd hr hT
  have hx : ∀ τ ∈ Icc (0 : ℝ) T,
      Real.sqrt ((smallK - 1) * gradSq (u τ)) ≤ Real.sqrt ((smallK - 1) * gradSq u₀) := by
    intro τ hτ
    apply Real.sqrt_le_sqrt
    have h := hanti 0 ⟨le_rfl, hT⟩ τ hτ hτ.1
    rw [hu.initial] at h
    exact mul_le_mul_of_nonneg_left h hK1
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T)
    (kap := 2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀)))
    hT hD hl (fun s hs' t ht hst => E37P11.gradSq_increment hu hd hr hs'.1 hst ht.2)
    (fun t ht => by
      have hp := hprod t ht
      have hH := lapSq_nn (u t)
      have hxt := hx t ht
      show 2 * (stretching (u t) - lapSq (u t)) ≤
        -(2 * (1 - Real.sqrt ((smallK - 1) * gradSq u₀))) * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 hxt) hH, hp])
  intro s hs' t ht hst
  exact key s hs' t ht hst

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.inHs3_along
#print axioms OpenObligations.Torus.Energy.prod_bound_sqrt
#print axioms OpenObligations.Torus.Energy.prod_bound_quad
#print axioms OpenObligations.Torus.Energy.gradSq_closed_small
#print axioms OpenObligations.Torus.Energy.gradSq_antitone_small
#print axioms OpenObligations.Torus.Energy.gradSq_reserve_small
