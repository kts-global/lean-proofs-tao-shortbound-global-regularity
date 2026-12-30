import E37P23_Region_v2

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P23

noncomputable section

open E37P20

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem failure_above_barrier {B : ℝ} (hB : 0 < B) (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u)
    (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hbig : Cbig B < gradSq (u t)) :
    ∀ s ∈ Icc (0:ℝ) t, gradSq (u s) ≤ B →
      (1 + eps B) * (144 * π ^ 2) < eng (u s) * gradSq (u s) := by
  intro s hs' hG
  by_contra hcon
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans ht.2⟩
  obtain ⟨hsa, hda, hra, hua⟩ := restart hs hu hd hr hsT
  have hta : t - s ∈ Icc (0:ℝ) (T - s) := ⟨sub_nonneg.2 hs'.2, by linarith [ht.2]⟩
  have h := enlarged_bound hB hsa hua hda hra (sub_nonneg.2 hsT.2) hG (not_lt.1 hcon) (t - s) hta
  have e : s + (t - s) = t := by ring
  simp only [e] at h
  exact absurd hbig (not_lt.2 h)

theorem lattice_sum_lower {ν : ℝ} (hν : 1 ≤ ν) : 1 / (12 * ν) ≤ Lam ν := by
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊ν⌋₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.le_floor (by exact_mod_cast hν)
  have hNν : (N:ℝ) ≤ ν := by rw [hN]; exact Nat.floor_le hν0.le
  have hν2N : ν ≤ 2 * (N:ℝ) := by
    have h1 : ν < (N:ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one ν
    have h2 : (1:ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  obtain ⟨F, hF⟩ : ∃ F : Finset Mode,
      F = (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) N).erase 0 := ⟨_, rfl⟩
  have hcard : 8 * N ^ 3 ≤ F.card := by
    have h0 : (0 : Mode) ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) N) := by
      rw [Fintype.mem_piFinset]
      intro _
      rw [Finset.mem_Icc]
      constructor <;> simp
    have h1 : (Finset.Icc (-(N:ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    have h2 : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) N).card = (2 * N + 1) ^ 3 := by
      rw [Fintype.card_piFinset, Finset.prod_const, h1]
      simp
    rw [hF, Finset.card_erase_of_mem h0, h2]
    have h3 : (2 * N + 1) ^ 3 = 8 * N ^ 3 + 12 * N ^ 2 + 6 * N + 1 := by ring
    omega
  have hterm : ∀ k ∈ F, (12 * ν ^ 4)⁻¹ ≤ lamT ν k := by
    intro k hk
    rw [hF, Finset.mem_erase, Fintype.mem_piFinset] at hk
    obtain ⟨hk0, hki⟩ := hk
    have hm : modeSq k ≤ 3 * ν ^ 2 := by
      unfold modeSq
      have h1 : ∀ i : Fin 3, ((k i : ℝ)) ^ 2 ≤ ν ^ 2 := by
        intro i
        have h2 := Finset.mem_Icc.1 (hki i)
        have h3 : (k i : ℝ) ≤ N := by exact_mod_cast h2.2
        have h4 : -(N:ℝ) ≤ (k i : ℝ) := by exact_mod_cast h2.1
        exact sq_le_sq' (by linarith) (by linarith)
      refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
      simp
    have hm0 := modeSq_pos' hk0
    unfold lamT
    rw [if_neg hk0]
    refine inv_anti₀ (mul_pos hm0 (by positivity)) ?_
    have h := mul_le_mul hm (show modeSq k + ν ^ 2 ≤ 4 * ν ^ 2 by linarith)
      (by positivity) (by positivity)
    refine h.trans (le_of_eq ?_)
    ring
  have hsum := Finset.card_nsmul_le_sum F (fun k => lamT ν k) ((12 * ν ^ 4)⁻¹) hterm
  rw [nsmul_eq_mul] at hsum
  have hle : ∑ k ∈ F, lamT ν k ≤ Lam ν := by
    unfold Lam
    exact (lattice_sum_bound hν0).1.sum_le_tsum F fun k _ => lamT_nonneg ν k
  have hc : ν ^ 3 ≤ (F.card : ℝ) := by
    have h1 : (8:ℝ) * (N:ℝ) ^ 3 ≤ (F.card : ℝ) := by exact_mod_cast hcard
    have h2 := pow_le_pow_left₀ hν0.le hν2N 3
    have h3 : (2 * (N:ℝ)) ^ 3 = 8 * (N:ℝ) ^ 3 := by ring
    linarith
  have e : 1 / (12 * ν) = ν ^ 3 * (12 * ν ^ 4)⁻¹ := by
    have := hν0.ne'
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (hsum.trans hle)

def qg : ℝ := 3 + 2 * Real.sqrt 2

lemma qg_ge : 1 ≤ qg := by
  have := Real.sqrt_nonneg 2
  unfold qg; linarith

lemma qg_shape : 16 * qg * (qg - 1) ^ 2 = (qg + 1) ^ 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : qg ^ 2 - 6 * qg + 1 = 0 := by
    unfold qg
    linear_combination 4 * h2
  linear_combination (-(qg ^ 2 - 6 * qg + 1)) * h

theorem ghost_history_blows_up :
    ∃ (e G H S : ℝ → ℝ) (tstar : ℝ), 0 < tstar ∧ tstar ≤ 1 ∧
      (∀ t ∈ Ico (0:ℝ) tstar, 0 < e t ∧ 0 < G t ∧
        HasDerivAt e (-(2 * G t)) t ∧ HasDerivAt G (2 * (S t - H t)) t ∧
        G t ^ 2 ≤ e t * H t ∧ 4 * π ^ 2 * e t ≤ G t ∧ 4 * π ^ 2 * G t ≤ H t ∧
        (∃ ν : ℝ, 0 ≤ ν ∧ ν ^ 2 * (4 * π ^ 2 * G t) = H t ∧
          9 * π ^ 2 * (e t * S t) ^ 4 ≤ (ν * Lam ν / (2 * π ^ 2)) ^ 2 * (e t * G t) *
            ((e t * H t) * G t ^ 2 * (e t * H t - G t ^ 2) ^ 2)) ∧
        2 * (S t - H t) ≤ 3 * G t ^ 3 / (128 * π ^ 2)) ∧
      (∀ C : ℝ, ∃ t ∈ Ico (0:ℝ) tstar, C < G t) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 82944 * π ^ 6 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨e0, he0def⟩ : ∃ e0 : ℝ, e0 = Real.sqrt (P / (4 * π ^ 2)) := ⟨_, rfl⟩
  have he0 : 0 < e0 := by rw [he0def]; exact Real.sqrt_pos.2 (div_pos hP0 (by positivity))
  have he02 : e0 ^ 2 = P / (4 * π ^ 2) := by
    rw [he0def, Real.sq_sqrt (div_nonneg hP0.le (by positivity))]
  have hts : e0 ^ 2 / (4 * P) = 1 / (16 * π ^ 2) := by
    rw [he02]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have := hP0.ne'
    field_simp
    ring
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ, e = fun t => Real.sqrt (e0 ^ 2 - 4 * P * t) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => P / e t := ⟨_, rfl⟩
  have hpos : ∀ t : ℝ, t < e0 ^ 2 / (4 * P) → 0 < e0 ^ 2 - 4 * P * t := by
    intro t ht
    have h := (lt_div_iff₀ (show (0:ℝ) < 4 * P by linarith)).1 ht
    linarith
  refine ⟨e, G, fun t => qg * G t ^ 2 / e t, fun t => (qg + 1) * G t ^ 2 / e t,
    e0 ^ 2 / (4 * P), div_pos (pow_pos he0 2) (by linarith), ?_, ?_, ?_⟩
  · rw [hts, div_le_one (by positivity)]
    have h3 : (3:ℝ) ≤ π := Real.pi_gt_three.le
    have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h3 2
    linarith
  · intro t ht
    have hD := hpos t ht.2
    have het : 0 < e t := by rw [he]; exact Real.sqrt_pos.2 hD
    have hGt : G t = P / e t := by rw [hG]
    have hGp : 0 < G t := by rw [hGt]; exact div_pos hP0 het
    have hGe : G t * e t = P := by rw [hGt]; exact div_mul_cancel₀ P het.ne'
    have hq := qg_ge
    have hde : HasDerivAt e (-(2 * G t)) t := by
      have h1 : HasDerivAt (fun s => e0 ^ 2 - 4 * P * s) (-(4 * P)) t := by
        have := ((hasDerivAt_id t).const_mul (4 * P)).const_sub (e0 ^ 2)
        simpa using this
      have h2 := h1.sqrt hD.ne'
      have e1 : -(4 * P) / (2 * Real.sqrt (e0 ^ 2 - 4 * P * t)) = -(2 * G t) := by
        have h3 : Real.sqrt (e0 ^ 2 - 4 * P * t) = e t := by rw [he]
        rw [h3, hGt]
        have := het.ne'
        field_simp
        ring
      rw [e1] at h2
      rw [he]
      exact h2
    have hrate : 2 * ((qg + 1) * G t ^ 2 / e t - qg * G t ^ 2 / e t) = 2 * G t ^ 2 / e t := by
      have := het.ne'
      field_simp
      ring
    have hdG : HasDerivAt G (2 * ((qg + 1) * G t ^ 2 / e t - qg * G t ^ 2 / e t)) t := by
      have h1 := (hasDerivAt_const t P).div hde het.ne'
      have e1 : (0 * e t - P * -(2 * G t)) / e t ^ 2 = 2 * G t ^ 2 / e t := by
        rw [← hGe]
        have := het.ne'
        field_simp
        ring
      rw [e1] at h1
      rw [hrate]
      have h2 : HasDerivAt (fun s => P / e s) (2 * G t ^ 2 / e t) t := h1
      rw [← hG] at h2
      exact h2
    have heH : e t * (qg * G t ^ 2 / e t) = qg * G t ^ 2 := mul_div_cancel₀ _ het.ne'
    have heS : e t * ((qg + 1) * G t ^ 2 / e t) = (qg + 1) * G t ^ 2 := mul_div_cancel₀ _ het.ne'
    have hG2 : 0 ≤ G t ^ 2 := sq_nonneg _
    have hspread : G t ^ 2 ≤ e t * (qg * G t ^ 2 / e t) := by
      rw [heH]
      have := mul_le_mul_of_nonneg_right hq hG2
      linarith
    have het2 : e t ^ 2 ≤ e0 ^ 2 := by
      have h1 : e t ^ 2 = e0 ^ 2 - 4 * P * t := by
        rw [he]; exact Real.sq_sqrt hD.le
      have h2 : 0 ≤ 4 * P * t := mul_nonneg (by linarith) ht.1
      linarith
    have gap1 : 4 * π ^ 2 * e t ≤ G t := by
      rw [hGt, le_div_iff₀ het]
      have h1 := mul_le_mul_of_nonneg_left (het2.trans_eq he02) (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
      have e1 : 4 * π ^ 2 * (P / (4 * π ^ 2)) = P := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [e1] at h1
      linarith
    have gap2 : 4 * π ^ 2 * G t ≤ qg * G t ^ 2 / e t := by
      rw [le_div_iff₀ het]
      have h1 := mul_le_mul_of_nonneg_right gap1 hGp.le
      have h2 := mul_le_mul_of_nonneg_right hq hG2
      linarith
    refine ⟨het, hGp, hde, hdG, hspread, gap1, gap2, ?_, ?_⟩
    · obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.sqrt ((qg * G t ^ 2 / e t) / (4 * π ^ 2 * G t)) := ⟨_, rfl⟩
      have h4G : 0 < 4 * π ^ 2 * G t := mul_pos (by positivity) hGp
      have hquot : 1 ≤ (qg * G t ^ 2 / e t) / (4 * π ^ 2 * G t) := by
        rw [one_le_div h4G]; exact gap2
      have hν1 : 1 ≤ ν := by
        rw [hν, ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hquot
      refine ⟨ν, le_trans zero_le_one hν1, ?_, ?_⟩
      · rw [hν, Real.sq_sqrt (le_trans zero_le_one hquot)]
        exact div_mul_cancel₀ _ h4G.ne'
      have hL : 1 / (24 * π ^ 2) ≤ ν * Lam ν / (2 * π ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left (lattice_sum_lower hν1) (le_trans zero_le_one hν1)
        have e1 : ν * (1 / (12 * ν)) = 1 / 12 := by
          have : ν ≠ 0 := (lt_of_lt_of_le one_pos hν1).ne'
          field_simp
        rw [e1] at h1
        have e2 : 1 / (24 * π ^ 2) = (1 / 12) / (2 * π ^ 2) := by
          have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
        rw [e2]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hL2 := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 / (24 * π ^ 2) by positivity) hL 2
      have hLP : 144 * π ^ 2 ≤ (ν * Lam ν / (2 * π ^ 2)) ^ 2 * P := by
        have h1 := mul_le_mul_of_nonneg_right hL2 hP0.le
        have e1 : (1 / (24 * π ^ 2)) ^ 2 * P = 144 * π ^ 2 := by
          rw [hP]
          have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
        rw [e1] at h1
        exact h1
      have heG : e t * G t = P := by rw [mul_comm]; exact hGe
      rw [heH, heS, heG]
      have e3 : (qg * G t ^ 2) * G t ^ 2 * (qg * G t ^ 2 - G t ^ 2) ^ 2
          = qg * (qg - 1) ^ 2 * G t ^ 8 := by ring
      rw [e3]
      have e4 : qg * (qg - 1) ^ 2 = (qg + 1) ^ 4 / 16 := by
        linear_combination (1 / 16 : ℝ) * qg_shape
      rw [e4]
      have h5 : 0 ≤ (qg + 1) ^ 4 * G t ^ 8 / 16 :=
        div_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (by positivity)) (by norm_num)
      have h6 := mul_le_mul_of_nonneg_right hLP h5
      have e5 : 9 * π ^ 2 * ((qg + 1) * G t ^ 2) ^ 4
          = 144 * π ^ 2 * ((qg + 1) ^ 4 * G t ^ 8 / 16) := by ring
      have e6 : (ν * Lam ν / (2 * π ^ 2)) ^ 2 * P * ((qg + 1) ^ 4 / 16 * G t ^ 8)
          = (ν * Lam ν / (2 * π ^ 2)) ^ 2 * P * ((qg + 1) ^ 4 * G t ^ 8 / 16) := by ring
      rw [e5, e6]
      exact h6
    · show 2 * ((qg + 1) * G t ^ 2 / e t - qg * G t ^ 2 / e t) ≤ 3 * G t ^ 3 / (128 * π ^ 2)
      rw [hrate, div_le_div_iff₀ het (by positivity)]
      have h1 : 256 * π ^ 2 ≤ 3 * P := by
        rw [hP]
        have h3 : (3:ℝ) ≤ π := Real.pi_gt_three.le
        have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h3 4
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ π ^ 2 by positivity)
        have e1 : π ^ 2 * π ^ 4 = π ^ 6 := by ring
        rw [e1] at h5
        have h6 : (0:ℝ) ≤ π ^ 2 := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hG2
      have e2 : 3 * G t ^ 3 * e t = 3 * P * G t ^ 2 := by rw [← hGe]; ring
      rw [e2]
      linarith
  · intro C
    have hC : (0:ℝ) < |C| + 1 := by positivity
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (e0 / 2) (P / (|C| + 1)) := ⟨_, rfl⟩
    have hd0 : 0 < d := by rw [hd]; exact lt_min (half_pos he0) (div_pos hP0 hC)
    have hde0 : d ≤ e0 := by
      rw [hd]; exact (min_le_left _ _).trans (by linarith)
    have hd2 : d ^ 2 ≤ e0 ^ 2 := pow_le_pow_left₀ hd0.le hde0 2
    refine ⟨(e0 ^ 2 - d ^ 2) / (4 * P), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith [pow_pos hd0 2]) (by linarith)
    · have h1 : e ((e0 ^ 2 - d ^ 2) / (4 * P)) = d := by
        rw [he]
        show Real.sqrt (e0 ^ 2 - 4 * P * ((e0 ^ 2 - d ^ 2) / (4 * P))) = d
        have e1 : e0 ^ 2 - 4 * P * ((e0 ^ 2 - d ^ 2) / (4 * P)) = d ^ 2 := by
          have := hP0.ne'
          field_simp
          ring
        rw [e1, Real.sqrt_sq hd0.le]
      have h2 : G ((e0 ^ 2 - d ^ 2) / (4 * P)) = P / d := by
        rw [hG]
        show P / e ((e0 ^ 2 - d ^ 2) / (4 * P)) = P / d
        rw [h1]
      rw [h2, lt_div_iff₀ hd0]
      have h3 : d ≤ P / (|C| + 1) := by rw [hd]; exact min_le_right _ _
      have h4 := (le_div_iff₀ hC).1 h3
      have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) hd0.le
      linarith

end

end E37P23

#print axioms E37P23.failure_above_barrier
#print axioms E37P23.lattice_sum_lower
#print axioms E37P23.ghost_history_blows_up
