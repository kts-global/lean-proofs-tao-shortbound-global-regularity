import E37P29_Torus_v1

set_option autoImplicit false

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Centred

theorem product_floor {u0 : Field} (hD : Data u0) (h0 : 0 < total u0) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u0 Tstar u) (htop : Tstar ≠ ⊤)
    {a : ℝ} (ha0 : 0 ≤ a) (haT : a < Tstar.toReal) : P1 1 < total (u a) * gradSq (u a) := by
  by_contra hc
  have h : total (u a) * gradSq (u a) ≤ P1 1 := not_lt.1 hc
  have mild : ∀ s : ℝ, 0 ≤ s → s < Tstar.toReal → MildSolution 2 1 s u0 u := fun s hs hlt =>
    hmax.mild s hs ((ENNReal.ofReal_lt_iff_lt_toReal hs htop).2 hlt)
  obtain ⟨t1, ha1, ht1L⟩ := exists_between haT
  have t10 : 0 ≤ t1 := ha0.trans ha1.le
  have hu1 := mild t1 t10 ht1L
  have aI : a ∈ Icc (0:ℝ) t1 := ⟨ha0, ha1.le⟩
  have oI : t1 ∈ Icc (0:ℝ) t1 := right_mem_Icc.2 t10
  have strict : StrictAntiOn (fun s => total (u s) * gradSq (u s)) (Icc a t1) := by
    have sub : Icc a t1 ⊆ Icc (0:ℝ) t1 := Icc_subset_Icc ha0 le_rfl
    have inv := product_le one_pos hu1 hD h0 t10 aI one_pos le_rfl (by rw [one_pow, one_mul]; exact h)
    refine strictAntiOn_of_deriv_neg (convex_Icc a t1) ((prod_cont one_pos hu1 hD t10).mono sub)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    have tI : t ∈ Ioo (0:ℝ) t1 := ⟨lt_of_le_of_lt ha0 ht.1, ht.2⟩
    have d' : HasDerivAt (fun s => total (u s) * gradSq (u s))
        (2 * (total (u t) * stretching (u t) - 1 * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2))) t := by
      refine ((total_deriv one_pos hu1 hD tI).mul (gradSq_deriv one_pos hu1 hD tI)).congr_deriv ?_
      ring
    rw [d'.deriv]
    have r := prod_rate one_pos hu1 hD h0 (Ioo_subset_Icc_self tI) one_pos (inv t (Ioo_subset_Icc_self ht))
    rw [sub_self, zero_mul, zero_mul, neg_zero] at r
    linarith
  have dec := strict (left_mem_Icc.2 ha1.le) (right_mem_Icc.2 ha1.le) ha1
  simp only at dec
  have p1 := pos_along one_pos hu1 hD h0 oI
  have P0 := P1_pos one_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = total (u t1) * gradSq (u t1) / P1 1 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact div_pos (mul_pos p1.1 p1.2) P0
  have x1 : x < 1 := by rw [hx, div_lt_one P0]; exact lt_of_lt_of_le dec h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 x0)
  have θ4 : θ ^ 4 = x := by
    have e : θ ^ 2 = Real.sqrt x := by rw [hθ, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, e, Real.sq_sqrt x0.le]
  have θ1 : θ < 1 := by
    by_contra hc
    have : (1:ℝ) ≤ θ ^ 4 := one_le_pow₀ (not_lt.1 hc)
    linarith
  have start : total (u t1) * gradSq (u t1) ≤ θ ^ 4 * P1 1 := by
    rw [θ4, hx, div_mul_cancel₀ _ P0.ne']
  obtain ⟨t0, t00, t0L, top⟩ :=
    Jacobs.Geometry.Agmon.lifespan_grad_top hD h0 hmax htop (gradSq (u t1) * Gb θ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max t0 t1 := ⟨_, rfl⟩
  have tL : t < Tstar.toReal := by rw [ht]; exact max_lt t0L ht1L
  have t1t : t1 ≤ t := by rw [ht]; exact le_max_right _ _
  have t0t : t0 ≤ t := by rw [ht]; exact le_max_left _ _
  have T0 : 0 ≤ t := t10.trans t1t
  have huT := mild t T0 tL
  have b := grad_bound one_pos huT hD h0 T0 (a := t1) ⟨t10, t1t⟩ θ0 θ1 start t ⟨t1t, le_rfl⟩
  exact absurd (top t t0t tL) (not_lt.2 b)

end Jacobs.Geometry.Centred

#print axioms Jacobs.Geometry.Centred.product_floor
#check @Jacobs.Geometry.Centred.product_floor
