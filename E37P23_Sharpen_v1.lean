import E37P23_Method_v2

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P23

noncomputable section

open E37P20

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma Zlat_le : Zlat ≤ 4 * π ^ 2 := by
  have h1 := lattice_sum_bound (ν := 1) one_pos
  have hle : ∀ k : Mode, (if k = 0 then 0 else (modeSq k)⁻¹ ^ 2) ≤ 2 * lamT 1 k := by
    intro k
    unfold lamT
    by_cases hk : k = 0
    · simp [hk]
    rw [if_neg hk, if_neg hk]
    have hm := one_le_modeSq' hk
    have hm0 : 0 < modeSq k := lt_of_lt_of_le one_pos hm
    rw [one_pow, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos hm0 2) (mul_pos hm0 (by linarith))]
    have := mul_le_mul_of_nonneg_left hm hm0.le
    nlinarith
  have h0 : ∀ k : Mode, 0 ≤ (if k = 0 then 0 else (modeSq k)⁻¹ ^ 2) := by
    intro k
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have s2 := h1.1.mul_left 2
  have s1 : Summable (fun k : Mode => if k = 0 then 0 else (modeSq k)⁻¹ ^ 2) :=
    Summable.of_nonneg_of_le h0 hle s2
  have h := Summable.tsum_le_tsum hle s1 s2
  rw [tsum_mul_left] at h
  unfold Zlat
  have h2 : ∑' k, lamT 1 k ≤ 2 * π ^ 2 := by simpa using h1.2
  linarith

def Kc : ℝ := 2 / 3 * cDir

lemma Kc_pos : 0 < Kc := by
  have := E37P19J.cDir_pos
  unfold Kc
  positivity

lemma Kc_le : Kc ≤ 1 / (6 * π ^ 2) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h16 : (0:ℝ) < 16 * π ^ 4 := by positivity
  have h := div_le_div_of_nonneg_right Zlat_le h16.le
  have e : 2 / 3 * (4 * π ^ 2 / (16 * π ^ 4)) = 1 / (6 * π ^ 2) := by
    field_simp
    ring
  unfold Kc cDir
  rw [← e]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

def Gev : ℝ := 4 * Real.exp (-1) * (1 / Kc)

theorem late_bound_linear (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hlate : hsNormSq 1 u₀ ≤ 12 * π ^ 2 * t) :
    gradSq (u t) ≤ Gev := by
  obtain ⟨-, he⟩ := datum_facts hs
  have he0 := eng_nonneg u₀
  have hK := Kc_pos
  have hwait : Kc * eng u₀ / 2 ≤ t := by
    have h1 := mul_le_mul Kc_le he he0 (by positivity)
    have h2 : 1 / (6 * π ^ 2) * hsNormSq 1 u₀ ≤ 2 * t := by
      have h3 := mul_le_mul_of_nonneg_left hlate (show (0:ℝ) ≤ 1 / (6 * π ^ 2) by positivity)
      have e : 1 / (6 * π ^ 2) * (12 * π ^ 2 * t) = 2 * t := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rw [e] at h3
      exact h3
    linarith
  have h := E37P20.eventual_decay (T := T) hs hu hd hr (hwait.trans ht.2) t ⟨hwait, ht.2⟩
  change gradSq (u t) ≤ 4 * Real.exp (-1) * (1 / Kc) * Real.exp (-(8 * π ^ 2) * (t - Kc * eng u₀ / 2)) at h
  have h1 : Real.exp (-(8 * π ^ 2) * (t - Kc * eng u₀ / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h2 : (0:ℝ) ≤ 8 * π ^ 2 := by positivity
    have h3 := mul_nonneg h2 (sub_nonneg.2 hwait)
    linarith
  have hG : 0 ≤ Gev := by
    unfold Gev
    have := Real.exp_pos (-1)
    positivity
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left h1 hG
  rw [mul_one] at this
  exact this

theorem failure_floor (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hbig : 1 < Kc * gradSq (u t)) :
    ∀ s ∈ Icc (0:ℝ) t, 1 < Kc * gradSq (u s) := by
  intro s hs'
  by_contra hcon
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans ht.2⟩
  have h := E37P20.closed_from hs hu hd hr hT hsT (not_lt.1 hcon) t ⟨hs'.2, ht.2⟩
  change Kc * gradSq (u t) ≤ 1 at h
  linarith

def WindowBound'' : Prop :=
  ∃ F : ℝ → ℝ, Monotone F ∧ ∀ (u₀ : Field), (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    12 + 1 / 100000 < hsNormSq 1 u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → 1 < T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) →
      12 * π ^ 2 * T < hsNormSq 1 u₀ →
      ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ F (hsNorm 1 u₀)

theorem shortBound_iff_window'' : OpenObligations.Torus.Tao.ShortBound ↔ WindowBound'' := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨F, hF, fun u₀ hs hd hr _ T hT hT1 _ _ u hu => h u₀ hs hd hr T hT hT1 u hu⟩
  · rintro ⟨F, hF, h⟩
    refine ⟨fun x => max (max (F x) (4 * max x 0)) (max C0 (Real.sqrt (max x 0 ^ 2 + Gev / (4 * π ^ 2)))),
      ?_, ?_⟩
    · intro x y hxy
      have hm : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
      refine max_le_max (max_le_max (hF hxy) (mul_le_mul_of_nonneg_left hm (by norm_num)))
        (max_le_max le_rfl (Real.sqrt_le_sqrt ?_))
      have := pow_le_pow_left₀ (le_max_right x 0) hm 2
      linarith
    · intro u₀ hs hd hr T hT hT1 u hu
      have hTm : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
      by_cases hsmall : hsNormSq 1 u₀ ≤ 12 + 1 / 100000
      · exact (shortBound_radius hs hu hd hr hT.le hsmall hTm).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      by_cases hearly : T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) ≤ 1
      · have h1 := outside_window hs hu hd hr hT.le hTm (Or.inl hearly)
        exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      by_cases hlate : hsNormSq 1 u₀ ≤ 12 * π ^ 2 * T
      · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
        have hG := late_bound_linear hs hu hd hr hTm hlate
        obtain ⟨h3, -, -⟩ := field_facts hs hu hd hr hTm
        have i1 : InHs 1 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 3) h3
        have i0 : InHs 0 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 3) h3
        have hsplit := (h1_split i1 i0).2
        have h00 : hsNormSq 0 (u T) ≤ hsNormSq 1 u₀ := by
          have a := eng_eq i0
          have b := eng_eq (hs 0)
          have d := (h1_split (hs 1) (hs 0)).2
          have hz : modeE (u T) 0 = modeE u₀ 0 := by
            unfold modeE
            rw [zero_mode_const hu hTm]
          have hle := eng_le hu hd hr hT.le hTm
          have hq : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn u₀) (by positivity)
          linarith
        have hA0 : 0 ≤ hsNormSq 1 u₀ := (eng_nonneg u₀).trans (datum_facts hs).2
        have hsq : max (hsNorm 1 u₀) 0 ^ 2 = hsNormSq 1 u₀ := by
          unfold hsNorm
          rw [max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hA0]
        rw [hsq]
        unfold hsNorm
        refine Real.sqrt_le_sqrt ?_
        rw [hsplit]
        have hq := div_le_div_of_nonneg_right hG (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
        linarith
      · exact (h u₀ hs hd hr (not_le.1 hsmall) T hT hT1 (not_le.1 hearly) (not_le.1 hlate) u hu).trans
          ((le_max_left _ _).trans (le_max_left _ _))

end

end E37P23

#print axioms E37P23.Zlat_le
#print axioms E37P23.late_bound_linear
#print axioms E37P23.failure_floor
#print axioms E37P23.shortBound_iff_window''
