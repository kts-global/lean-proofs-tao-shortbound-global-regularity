import E37P20_Boundary_v3

set_option autoImplicit false

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Centred

def lamG (A B : ℝ) (k : Mode) : ℝ := if k = 0 then 0 else ((modeSq k + A) * (modeSq k + B))⁻¹

lemma lamG_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (k : Mode) : 0 ≤ lamG A B k := by
  unfold lamG
  split_ifs
  · exact le_rfl
  · have := modeSq_nonneg' k
    exact inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))

lemma lattice_kernel {K w : ℝ → ℝ} {v : Mode → ℝ} (Kc : Continuous K) (Kpos : ∀ t, 0 < t → 0 < K t)
    (term : ∀ k : Mode, k ≠ 0 →
      IntegrableOn (fun t => K t * Real.exp (-(modeSq k * t))) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), K t * Real.exp (-(modeSq k * t)) = v k)
    (maj : IntegrableOn (fun t => K t * Real.sqrt (π / t) ^ 3) (Ioi 0))
    (v0 : ∀ k, k ≠ 0 → 0 ≤ v k) (_ : w = K) :
    Summable (fun k : Mode => if k = 0 then 0 else v k) ∧
      ∑' k : Mode, (if k = 0 then 0 else v k) < ∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => K t / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ∫ t in Ioc (3:ℝ) π, g t := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; exact Kc.div_const _
  have h3π : (3:ℝ) < π := Real.pi_gt_three
  have hδ : 0 < δ := by
    rw [hδdef, ← intervalIntegral.integral_of_le h3π.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun t ht => ?_) h3π
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    rw [hg]
    exact half_pos (Kpos t ht0)
  have hfin : ∀ F : Finset Mode, (∀ k ∈ F, k ≠ 0) →
      ∑ k ∈ F, v k ≤ (∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3) - δ := by
    intro F hF
    have hti : ∀ k ∈ F, IntegrableOn (fun t => K t * Real.exp (-(modeSq k * t))) (Ioi 0) :=
      fun k hk => (term k (hF k hk)).1
    have h1 : ∑ k ∈ F, v k = ∫ t in Ioi (0:ℝ), ∑ k ∈ F, K t * Real.exp (-(modeSq k * t)) := by
      rw [integral_finsetSum F hti]
      exact Finset.sum_congr rfl fun k hk => ((term k (hF k hk)).2).symm
    have hgi : IntegrableOn ((Ioc (3:ℝ) π).indicator g) (Ioi 0) :=
      ((hgc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).integrableOn
    have h2 : ∫ t in Ioi (0:ℝ), ∑ k ∈ F, K t * Real.exp (-(modeSq k * t))
        ≤ ∫ t in Ioi (0:ℝ), (K t * Real.sqrt (π / t) ^ 3 - (Ioc (3:ℝ) π).indicator g t) := by
      refine setIntegral_mono_on (integrable_finsetSum F hti) (maj.sub hgi) measurableSet_Ioi
        fun t ht => ?_
      have ht0 : 0 < t := ht
      have K0 := (Kpos t ht0).le
      rw [← Finset.mul_sum]
      have th := E37P20.finite_theta hF ht0
      by_cases hm : t ∈ Ioc (3:ℝ) π
      · rw [Set.indicator_of_mem hm, hg]
        have h1le : 1 ≤ Real.sqrt (π / t) ^ 3 := by
          refine one_le_pow₀ ?_
          rw [Real.one_le_sqrt, le_div_iff₀ ht0, one_mul]
          exact hm.2
        have small := E37P20.theta_small hm.1.le
        have a := mul_le_mul_of_nonneg_left (th.trans small) K0
        have b := mul_le_mul_of_nonneg_left h1le K0
        show K t * _ ≤ K t * Real.sqrt (π / t) ^ 3 - K t / 2
        linarith
      · rw [Set.indicator_of_notMem hm, sub_zero]
        exact mul_le_mul_of_nonneg_left (th.trans (E37P19.theta_cube_le ht0)) K0
    have h3 : ∫ t in Ioi (0:ℝ), (K t * Real.sqrt (π / t) ^ 3 - (Ioc (3:ℝ) π).indicator g t)
        = (∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3) - δ := by
      rw [integral_sub maj hgi, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.2 (show Set.Ioc (3:ℝ) Real.pi ⊆ Set.Ioi 0 from fun t ht => lt_trans (by norm_num : (0:ℝ) < 3) ht.1), ← hδdef]
    rw [h1, ← h3]
    exact h2
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3 := ⟨_, rfl⟩
  rw [← hI] at hfin ⊢
  have nn : ∀ k : Mode, 0 ≤ (if k = 0 then 0 else v k) := by
    intro k
    split_ifs with h
    · exact le_rfl
    · exact v0 k h
  have part : ∀ s : Finset Mode, ∑ k ∈ s, (if k = 0 then 0 else v k) ≤ I - δ := by
    intro s
    have e : ∑ k ∈ s, (if k = 0 then 0 else v k) = ∑ k ∈ s.filter (fun k => k ≠ 0), v k := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by
        by_cases h : k = 0
        · simp [h]
        · simp [h]
    rw [e]
    exact hfin _ fun k hk => (Finset.mem_filter.1 hk).2
  have s := summable_of_sum_le nn part
  exact ⟨s, lt_of_le_of_lt (Real.tsum_le_of_sum_le nn part) (by linarith)⟩

lemma sqrt_pi_div_cube {t : ℝ} (ht : 0 < t) :
    Real.sqrt (π / t) ^ 3 = Real.sqrt π ^ 3 * t ^ (-(3/2) : ℝ) := by
  rw [Real.sqrt_div' π ht.le, div_pow, div_eq_mul_inv]
  congr 1
  rw [Real.sqrt_eq_rpow t, ← Real.rpow_natCast (t ^ (1/2 : ℝ)) 3, ← Real.rpow_mul ht.le,
    ← Real.rpow_neg ht.le]
  norm_num

lemma lattice_distinct {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    Summable (lamG A B) ∧ ∑' k, lamG A B k < 2 * π ^ 2 / (Real.sqrt A + Real.sqrt B) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = B - A := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; linarith
  have B0 : 0 < B := lt_of_le_of_lt hA hAB
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun t => (1 - Real.exp (-(c * t))) * Real.exp (-(A * t)) / c := ⟨_, rfl⟩
  have Kc : Continuous K := by rw [hK]; fun_prop
  have Kpos : ∀ t, 0 < t → 0 < K t := by
    intro t ht
    have : Real.exp (-(c * t)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (mul_pos c0 ht)
    rw [hK]
    exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) c0
  have mne : ∀ k : Mode, k ≠ 0 → 0 < modeSq k + A := by
    intro k hk
    have := modeSq_pos' hk
    linarith
  have term : ∀ k : Mode, k ≠ 0 →
      IntegrableOn (fun t => K t * Real.exp (-(modeSq k * t))) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), K t * Real.exp (-(modeSq k * t)) = ((modeSq k + A) * (modeSq k + B))⁻¹ := by
    intro k hk
    have h := E37P20.term_integral (mne k hk) c0
    have e : (fun t => K t * Real.exp (-(modeSq k * t)))
        = fun t => c⁻¹ * ((1 - Real.exp (-(c * t))) * Real.exp (-((modeSq k + A) * t))) := by
      funext t
      have ex : Real.exp (-((modeSq k + A) * t))
          = Real.exp (-(A * t)) * Real.exp (-(modeSq k * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hK, ex]
      ring
    rw [e]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul, h.2]
    have e2 : modeSq k + A + c = modeSq k + B := by rw [hc]; ring
    rw [e2]
    have h1 := (mne k hk).ne'
    have h2 : modeSq k + B ≠ 0 := by
      have := modeSq_nonneg' k
      positivity
    have h3 := c0.ne'
    field_simp
  have split : ∀ t, 0 < t → K t * Real.sqrt (π / t) ^ 3
      = Real.sqrt π ^ 3 / c * ((1 - Real.exp (-(B * t))) * t ^ (-(3/2) : ℝ))
        - Real.sqrt π ^ 3 / c * ((1 - Real.exp (-(A * t))) * t ^ (-(3/2) : ℝ)) := by
    intro t ht
    have ex : Real.exp (-(B * t)) = Real.exp (-(c * t)) * Real.exp (-(A * t)) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    rw [sqrt_pi_div_cube ht, hK, ex]
    ring
  have iA := (E37P20.integrable_g hA).const_mul (Real.sqrt π ^ 3 / c)
  have iB := (E37P20.integrable_g B0.le).const_mul (Real.sqrt π ^ 3 / c)
  have maj : IntegrableOn (fun t => K t * Real.sqrt (π / t) ^ 3) (Ioi 0) :=
    Integrable.congr (iB.sub iA) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (split t ht).symm))
  have zA : ∫ t in Ioi (0:ℝ), (1 - Real.exp (-(A * t))) * t ^ (-(3/2) : ℝ)
      = 2 * Real.sqrt π * Real.sqrt A := by
    rcases eq_or_lt_of_le hA with h | h
    · rw [← h]; simp
    · exact E37P20.integral_g h
  have val : ∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3
      = 2 * π ^ 2 / (Real.sqrt A + Real.sqrt B) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split t ht), integral_sub iB iA,
      integral_const_mul, integral_const_mul, E37P20.integral_g B0, zA]
    have sB : 0 < Real.sqrt B := Real.sqrt_pos.2 B0
    have sA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
    have p4 : Real.sqrt π ^ 4 = π ^ 2 := by
      rw [show Real.sqrt π ^ 4 = (Real.sqrt π ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
    have ec : c = (Real.sqrt B - Real.sqrt A) * (Real.sqrt A + Real.sqrt B) := by
      have a := Real.sq_sqrt hA
      have b := Real.sq_sqrt B0.le
      rw [hc]; linear_combination a - b
    have d1 : Real.sqrt B - Real.sqrt A ≠ 0 := by
      have := Real.sqrt_lt_sqrt hA hAB
      exact (sub_pos.2 this).ne'
    have d2 : Real.sqrt A + Real.sqrt B ≠ 0 := by positivity
    rw [ec, ← p4]
    field_simp
  have v0 : ∀ k : Mode, k ≠ 0 → 0 ≤ ((modeSq k + A) * (modeSq k + B))⁻¹ := by
    intro k hk
    have := modeSq_nonneg' k
    exact inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have r := lattice_kernel (w := K) (v := fun k => ((modeSq k + A) * (modeSq k + B))⁻¹) Kc Kpos term maj v0 rfl
  rw [val] at r
  exact r

lemma lattice_double {a : ℝ} (ha : 0 < a) :
    Summable (lamG a a) ∧ ∑' k, lamG a a k < 2 * π ^ 2 / (Real.sqrt a + Real.sqrt a) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun t => t * Real.exp (-(a * t)) := ⟨_, rfl⟩
  have Kc : Continuous K := by rw [hK]; fun_prop
  have Kpos : ∀ t, 0 < t → 0 < K t := by
    intro t ht
    rw [hK]; exact mul_pos ht (Real.exp_pos _)
  have mpos : ∀ k : Mode, k ≠ 0 → 0 < modeSq k + a := by
    intro k hk
    have := modeSq_pos' hk
    linarith
  have integ : ∀ {p r : ℝ}, 0 < p → 0 < r →
      IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-(r * t))) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), t ^ (p - 1) * Real.exp (-(r * t)) = (1 / r) ^ p * Real.Gamma p := by
    intro p r hp hr
    have v := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr
    refine ⟨?_, v⟩
    by_contra h
    rw [integral_undef h] at v
    have : 0 < (1 / r) ^ p * Real.Gamma p :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hp)
    linarith
  have term : ∀ k : Mode, k ≠ 0 →
      IntegrableOn (fun t => K t * Real.exp (-(modeSq k * t))) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), K t * Real.exp (-(modeSq k * t)) = ((modeSq k + a) * (modeSq k + a))⁻¹ := by
    intro k hk
    have h := integ (p := 2) (r := modeSq k + a) two_pos (mpos k hk)
    have e : (fun t => K t * Real.exp (-(modeSq k * t)))
        = fun t => t ^ ((2:ℝ) - 1) * Real.exp (-((modeSq k + a) * t)) := by
      funext t
      have ex : Real.exp (-((modeSq k + a) * t))
          = Real.exp (-(a * t)) * Real.exp (-(modeSq k * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have r1 : t ^ ((2:ℝ) - 1) = t := by norm_num
      rw [hK, ex, r1]
      ring
    rw [e]
    refine ⟨h.1, ?_⟩
    rw [h.2, Real.Gamma_two, mul_one]
    have h1 := (mpos k hk).ne'
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have h := integ (p := 1 / 2) (r := a) (by norm_num) ha
  have split : ∀ t, 0 < t → K t * Real.sqrt (π / t) ^ 3
      = Real.sqrt π ^ 3 * (t ^ ((1/2 : ℝ) - 1) * Real.exp (-(a * t))) := by
    intro t ht
    have r1 : t * t ^ (-(3/2) : ℝ) = t ^ ((1/2 : ℝ) - 1) := by
      have h := Real.rpow_add ht 1 (-(3/2) : ℝ)
      rw [Real.rpow_one] at h
      rw [← h]; norm_num
    rw [sqrt_pi_div_cube ht, hK, ← r1]
    ring
  have maj : IntegrableOn (fun t => K t * Real.sqrt (π / t) ^ 3) (Ioi 0) :=
    Integrable.congr (h.1.const_mul (Real.sqrt π ^ 3)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (split t ht).symm))
  have val : ∫ t in Ioi (0:ℝ), K t * Real.sqrt (π / t) ^ 3
      = 2 * π ^ 2 / (Real.sqrt a + Real.sqrt a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split t ht), integral_const_mul, h.2,
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div' 1 ha.le, Real.sqrt_one]
    have s0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have p4 : Real.sqrt π ^ 4 = π ^ 2 := by
      rw [show Real.sqrt π ^ 4 = (Real.sqrt π ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
    rw [← p4]
    field_simp
    ring
  have v0 : ∀ k : Mode, k ≠ 0 → 0 ≤ ((modeSq k + a) * (modeSq k + a))⁻¹ := by
    intro k hk
    have := mpos k hk
    positivity
  have r := lattice_kernel (w := K) (v := fun k => ((modeSq k + a) * (modeSq k + a))⁻¹) Kc Kpos term maj v0 rfl
  rw [val] at r
  exact r

theorem lattice_two_roots {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : 0 < B) :
    Summable (lamG A B) ∧ ∑' k, lamG A B k < 2 * π ^ 2 / (Real.sqrt A + Real.sqrt B) := by
  rcases eq_or_lt_of_le hAB with h | h
  · subst h
    exact lattice_double hB
  · exact lattice_distinct hA h

end Jacobs.Geometry.Centred

#print axioms Jacobs.Geometry.Centred.lattice_two_roots
