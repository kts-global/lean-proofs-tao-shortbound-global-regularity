import E37P19_Theta_v3
import E37P16_Lattice_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real Topology

namespace E37P20

lemma one_sub_exp_bounds {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-(a * t)) ∧ 1 - Real.exp (-(a * t)) ≤ a * t ∧ 1 - Real.exp (-(a * t)) ≤ 1 := by
  have h1 : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha ht))
  have h2 := Real.add_one_le_exp (-(a * t))
  have h3 := Real.exp_pos (-(a * t))
  exact ⟨by linarith, by linarith, by linarith⟩

lemma integrable_g {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-(a * t))) * t ^ (-(3/2) : ℝ)) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ => (1 - Real.exp (-(a * t))) * t ^ (-(3/2) : ℝ)) := by
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hb : IntegrableOn (fun t : ℝ => a * t ^ (-(1/2) : ℝ)) (Ioc 0 1) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1/2))
        (by norm_num)).const_mul a
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h
    refine Integrable.mono' hb hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    obtain ⟨h0, h1, _⟩ := one_sub_exp_bounds ha ht.1.le
    have hp : 0 ≤ t ^ (-(3/2) : ℝ) := Real.rpow_nonneg ht.1.le _
    have e : t * t ^ (-(3/2) : ℝ) = t ^ (-(1/2) : ℝ) := by
      have h := Real.rpow_add ht.1 1 (-(3/2) : ℝ)
      rw [Real.rpow_one] at h
      rw [← h]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hp)]
    calc (1 - Real.exp (-(a * t))) * t ^ (-(3/2) : ℝ) ≤ (a * t) * t ^ (-(3/2) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ = a * t ^ (-(1/2) : ℝ) := by rw [mul_assoc, e]
  · have hb : IntegrableOn (fun t : ℝ => t ^ (-(3/2) : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' hb hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    obtain ⟨h0, _, h1⟩ := one_sub_exp_bounds ha ht0.le
    have hp : 0 ≤ t ^ (-(3/2) : ℝ) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hp)]
    exact mul_le_of_le_one_left hp h1

lemma integral_g {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0:ℝ), (1 - Real.exp (-(a * t))) * t ^ (-(3/2) : ℝ) = 2 * Real.sqrt π * Real.sqrt a := by
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t => 1 - Real.exp (-(a * t))) (a * Real.exp (-(a * x))) x := by
    intro x _
    have h := ((((hasDerivAt_id x).const_mul a).neg).exp).const_sub 1
    simp only [id_eq, Pi.neg_apply] at h
    refine h.congr_deriv ?_
    ring
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => -2 * t ^ (-(1/2) : ℝ)) (x ^ (-(3/2) : ℝ)) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (p := -(1/2)) (Or.inl (ne_of_gt hx))).const_mul (-2 : ℝ)
    refine h.congr_deriv ?_
    rw [show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num]
    ring
  have hhalf : IntegrableOn (fun t : ℝ => t ^ ((1/2 : ℝ) - 1) * Real.exp (-(a * t))) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha]
    have h1 : 0 < Real.Gamma (1/2) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < (1 / a) ^ (1/2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    exact (mul_pos h2 h1).ne'
  have eq2 : ∀ x : ℝ, (a * Real.exp (-(a * x))) * (-2 * x ^ (-(1/2) : ℝ))
      = (-2 * a) * (x ^ ((1/2 : ℝ) - 1) * Real.exp (-(a * x))) := by
    intro x
    rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num]
    ring
  have huv' : IntegrableOn ((fun t => 1 - Real.exp (-(a * t))) * (fun t : ℝ => t ^ (-(3/2) : ℝ))) (Ioi 0) :=
    integrable_g ha.le
  have hu'v : IntegrableOn ((fun t => a * Real.exp (-(a * t))) * (fun t : ℝ => -2 * t ^ (-(1/2) : ℝ))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hhalf.const_mul (-2 * a)) (fun x _ => ?_) measurableSet_Ioi
    exact (eq2 x).symm
  have hbound : ∀ t : ℝ, 0 < t → ‖(1 - Real.exp (-(a * t))) * (-2 * t ^ (-(1/2) : ℝ))‖
      = (1 - Real.exp (-(a * t))) * (2 * t ^ (-(1/2) : ℝ)) := by
    intro t ht
    obtain ⟨h0, _, _⟩ := one_sub_exp_bounds ha.le ht.le
    have hp : 0 ≤ t ^ (-(1/2) : ℝ) := Real.rpow_nonneg ht.le _
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_neg, abs_two]
  have h_zero : Tendsto ((fun t => 1 - Real.exp (-(a * t))) * (fun t : ℝ => -2 * t ^ (-(1/2) : ℝ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => 2 * a * Real.sqrt t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => 2 * a * Real.sqrt t) := by fun_prop
      have h' := h.tendsto 0
      simp only [Real.sqrt_zero, mul_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    obtain ⟨_, h1, _⟩ := one_sub_exp_bounds ha.le ht0.le
    have hp : 0 ≤ t ^ (-(1/2) : ℝ) := Real.rpow_nonneg ht0.le _
    have e : t * t ^ (-(1/2) : ℝ) = Real.sqrt t := by
      have h := Real.rpow_add ht0 1 (-(1/2) : ℝ)
      rw [Real.rpow_one] at h
      rw [Real.sqrt_eq_rpow, ← h]; norm_num
    rw [Pi.mul_apply, hbound t ht0]
    calc (1 - Real.exp (-(a * t))) * (2 * t ^ (-(1/2) : ℝ)) ≤ (a * t) * (2 * t ^ (-(1/2) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * a * (t * t ^ (-(1/2) : ℝ)) := by ring
      _ = 2 * a * Real.sqrt t := by rw [e]
  have h_infty : Tendsto ((fun t => 1 - Real.exp (-(a * t))) * (fun t : ℝ => -2 * t ^ (-(1/2) : ℝ)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => 2 * t ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul 2
      simpa using h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨_, _, h1⟩ := one_sub_exp_bounds ha.le ht.le
    have hp : 0 ≤ t ^ (-(1/2) : ℝ) := Real.rpow_nonneg ht.le _
    rw [Pi.mul_apply, hbound t ht]
    exact mul_le_of_le_one_left (by positivity) h1
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have e : ∫ x in Ioi (0:ℝ), (a * Real.exp (-(a * x))) * (-2 * x ^ (-(1/2) : ℝ))
      = (-2 * a) * ∫ x in Ioi (0:ℝ), x ^ ((1/2 : ℝ) - 1) * Real.exp (-(a * x)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => eq2 x
  rw [key, e, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hss : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  field_simp
  rw [hss]
  ring

lemma term_integral {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun t => (1 - Real.exp (-(c * t))) * Real.exp (-(s * t))) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (1 - Real.exp (-(c * t))) * Real.exp (-(s * t)) = c / (s * (s + c)) := by
  have hi : ∀ r : ℝ, 0 < r → IntegrableOn (fun t => Real.exp (-r * t)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), Real.exp (-r * t) = 1 / r := by
    intro r hr
    refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.2 hr) 0, ?_⟩
    rw [integral_exp_mul_Ioi (neg_lt_zero.2 hr) 0, mul_zero, Real.exp_zero]
    field_simp
  have e : ∀ t : ℝ, (1 - Real.exp (-(c * t))) * Real.exp (-(s * t))
      = Real.exp (-s * t) - Real.exp (-(s + c) * t) := by
    intro t
    rw [sub_mul, one_mul, ← Real.exp_add, neg_mul]
    congr 2
    ring
  obtain ⟨i1, v1⟩ := hi s hs
  obtain ⟨i2, v2⟩ := hi (s + c) (by positivity)
  refine ⟨IntegrableOn.congr_fun (i1.sub i2) (fun t _ => (e t).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => e t), integral_sub i1 i2, v1, v2]
  have h1 : s ≠ 0 := hs.ne'
  have h2 : s + c ≠ 0 := by positivity
  field_simp
  ring

lemma finite_theta {F : Finset Mode} (hF : ∀ k ∈ F, k ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ F, Real.exp (-(modeSq k * t)) ≤ E37P19.Th t ^ 3 - 1 := by
  obtain ⟨B, hB⟩ : ∃ B : Finset ℤ, B = insert 0 (F.biUnion fun k => Finset.univ.image k) := ⟨_, rfl⟩
  have hsub : F ⊆ (Fintype.piFinset fun _ : Fin 3 => B).erase 0 := by
    intro k hk
    refine Finset.mem_erase.2 ⟨hF k hk, Fintype.mem_piFinset.2 fun i => ?_⟩
    rw [hB]
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have h0 : (0 : Mode) ∈ Fintype.piFinset fun _ : Fin 3 => B :=
    Fintype.mem_piFinset.2 fun i => by rw [hB]; exact Finset.mem_insert_self _ _
  have hprod : ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 => B), Real.exp (-(modeSq k * t))
      = (∑ n ∈ B, Real.exp (-t * (n:ℝ) ^ 2)) ^ 3 := by
    have h := Finset.prod_univ_sum (fun _ : Fin 3 => B) (fun _ (n : ℤ) => Real.exp (-t * (n:ℝ) ^ 2))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_sum]
    congr 1
    unfold modeSq
    rw [← Finset.mul_sum]
    ring
  have hle : ∑ n ∈ B, Real.exp (-t * (n:ℝ) ^ 2) ≤ E37P19.Th t := by
    unfold E37P19.Th
    exact (E37P19.Th_bound ht).1.sum_le_tsum B (fun n _ => (Real.exp_pos _).le)
  have h3 : (∑ n ∈ B, Real.exp (-t * (n:ℝ) ^ 2)) ^ 3 ≤ E37P19.Th t ^ 3 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => (Real.exp_pos _).le) hle 3
  have h4 := Finset.sum_erase_add _ (fun k : Mode => Real.exp (-(modeSq k * t))) h0
  have h5 : Real.exp (-(modeSq (0 : Mode) * t)) = 1 := by simp [modeSq]
  rw [h5, hprod] at h4
  have h6 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Mode => Real.exp (-(modeSq k * t)))
    hsub (fun k _ _ => (Real.exp_pos _).le)
  linarith

lemma finite_lattice_bound {ν : ℝ} (hν : 0 < ν) {F : Finset Mode} (hF : ∀ k ∈ F, k ≠ 0) :
    ∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹ ≤ 2 * π ^ 2 / ν := by
  have hc : 0 < ν ^ 2 := by positivity
  have hti : ∀ k ∈ F, IntegrableOn
      (fun t => (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))) (Ioi 0) :=
    fun k hk => (term_integral (modeSq_pos' (hF k hk)) hc).1
  have h1 : ∑ k ∈ F, ν ^ 2 * (modeSq k * (modeSq k + ν ^ 2))⁻¹
      = ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t)) := by
    rw [integral_finsetSum F hti]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(term_integral (modeSq_pos' (hF k hk)) hc).2, div_eq_mul_inv]
  have h2 : ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))
      ≤ ∫ t in Ioi (0:ℝ), Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ)) := by
    refine setIntegral_mono_on (integrable_finsetSum F hti)
      ((integrable_g hc.le).const_mul _) measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    obtain ⟨h0, _, _⟩ := one_sub_exp_bounds hc.le ht0.le
    have e : Real.sqrt (π / t) ^ 3 = Real.sqrt π ^ 3 * t ^ (-(3/2) : ℝ) := by
      rw [Real.sqrt_div' π ht0.le, div_pow, div_eq_mul_inv]
      congr 1
      rw [Real.sqrt_eq_rpow t, ← Real.rpow_natCast (t ^ (1/2 : ℝ)) 3, ← Real.rpow_mul ht0.le,
        ← Real.rpow_neg ht0.le]
      norm_num
    rw [← Finset.mul_sum]
    calc (1 - Real.exp (-(ν ^ 2 * t))) * ∑ k ∈ F, Real.exp (-(modeSq k * t))
        ≤ (1 - Real.exp (-(ν ^ 2 * t))) * Real.sqrt (π / t) ^ 3 :=
          mul_le_mul_of_nonneg_left ((finite_theta hF ht0).trans (E37P19.theta_cube_le ht0)) h0
      _ = Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ)) := by rw [e]; ring
  have h3 : ∫ t in Ioi (0:ℝ), Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
      = 2 * π ^ 2 * ν := by
    rw [integral_const_mul, integral_g hc, Real.sqrt_sq hν.le]
    have h4 : Real.sqrt π ^ 4 = π ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [show Real.sqrt π ^ 3 * (2 * Real.sqrt π * ν) = 2 * Real.sqrt π ^ 4 * ν by ring, h4]
  have h5 : ν ^ 2 * ∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹ ≤ 2 * π ^ 2 * ν := by
    rw [Finset.mul_sum, h1]
    exact h2.trans_eq h3
  rw [le_div_iff₀ hν]
  refine le_of_mul_le_mul_left ?_ hν
  calc ν * ((∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹) * ν)
      = ν ^ 2 * ∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹ := by ring
    _ ≤ 2 * π ^ 2 * ν := h5
    _ = ν * (2 * π ^ 2) := by ring

noncomputable def lamT (ν : ℝ) (k : Mode) : ℝ := if k = 0 then 0 else (modeSq k * (modeSq k + ν ^ 2))⁻¹

lemma lamT_nonneg (ν : ℝ) (k : Mode) : 0 ≤ lamT ν k := by
  unfold lamT
  split_ifs
  · exact le_rfl
  · have := modeSq_nonneg' k
    positivity

theorem lattice_sum_bound {ν : ℝ} (hν : 0 < ν) :
    Summable (lamT ν) ∧ ∑' k, lamT ν k ≤ 2 * π ^ 2 / ν := by
  have hpart : ∀ s : Finset Mode, ∑ k ∈ s, lamT ν k ≤ 2 * π ^ 2 / ν := by
    intro s
    have e : ∑ k ∈ s, lamT ν k = ∑ k ∈ s.filter (fun k => k ≠ 0), (modeSq k * (modeSq k + ν ^ 2))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold lamT
      by_cases hk : k = 0 <;> simp [hk]
    rw [e]
    exact finite_lattice_bound hν fun k hk => (Finset.mem_filter.1 hk).2
  exact ⟨summable_of_sum_le (lamT_nonneg ν) hpart,
    Real.tsum_le_of_sum_le (lamT_nonneg ν) hpart⟩

end E37P20

#print axioms E37P20.integral_g
#print axioms E37P20.finite_theta
#print axioms E37P20.finite_lattice_bound
#print axioms E37P20.lattice_sum_bound
