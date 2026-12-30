import E37P29_Preserve_v2
import E37P20_Balanced_v1
import E37P17_DirBind_v1
import E37P18_General_v1
import E37P19_Barrier_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

noncomputable section

def eng (f : Field) : ℝ := ∑' k, modeE (noMean f) k

lemma eng_nonneg (f : Field) : 0 ≤ eng f := tsum_nonneg fun k => modeE_nn _ k

lemma eng_eq {f : Field} (hf : InHs 0 f) : eng f = hsNormSq 0 f - modeE f 0 := by
  have h := hasSum_l2 hf
  have h2 := h.summable.tsum_eq_add_tsum_ite (0 : Mode)
  rw [h.tsum_eq] at h2
  have e : eng f = ∑' k : Mode, ite (k = 0) 0 (modeE f k) := by
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp [modeE, noMean]
    · simp [modeE, noMean, hk]
  linarith

lemma production_any_mean {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    (eng f * stretching f) ^ 4 ≤
      (eng f * gradSq f / (144 * π ^ 2)) * (eng f * lapSq f + gradSq f ^ 2) ^ 4 := by
  have h := production_balanced (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
  rw [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean] at h
  exact h

lemma field_any_mean {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    9 * π ^ 2 * eng f ^ 2 * stretching f ^ 4
        ≤ gradSq f ^ 3 * lapSq f * (eng f * lapSq f - gradSq f ^ 2) ^ 2 ∧
      gradSq f ^ 2 ≤ eng f * lapSq f := by
  have h := field_balanced (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
  rw [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean] at h
  exact h

lemma diff_le_cubic {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f - lapSq f ≤ 3 * gradSq f ^ 3 / (256 * π ^ 2) := by
  have hH0 := lapSq_nn f
  rcases eq_or_lt_of_le (gradSq_nn f) with hG | hG
  · have hS := E37P18.stretching_le_sqrt_perp (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr)
      (noMean_zero f)
    rw [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean, ← hG] at hS
    rw [← hG]
    simp at hS ⊢
    linarith
  · obtain ⟨hb, hGH⟩ := field_any_mean h3 hd hr
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = eng f := ⟨_, rfl⟩
    rw [← he] at hb hGH
    have he0 : 0 ≤ e := he ▸ eng_nonneg f
    have hG2 : 0 < gradSq f ^ 2 := pow_pos hG 2
    have heH : 0 < e * lapSq f := lt_of_lt_of_le hG2 hGH
    have hep : 0 < e := by
      rcases eq_or_lt_of_le he0 with h | h
      · rw [← h, zero_mul] at heH
        exact absurd heH (lt_irrefl _)
      · exact h
    have hsq : (e * lapSq f - gradSq f ^ 2) ^ 2 ≤ (e * lapSq f) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hGH) (by linarith [hG2]) 2
    have h1 : 9 * π ^ 2 * stretching f ^ 4 ≤ gradSq f ^ 3 * lapSq f ^ 3 := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hep 2)
      calc e ^ 2 * (9 * π ^ 2 * stretching f ^ 4) = 9 * π ^ 2 * e ^ 2 * stretching f ^ 4 := by ring
        _ ≤ gradSq f ^ 3 * lapSq f * (e * lapSq f - gradSq f ^ 2) ^ 2 := hb
        _ ≤ gradSq f ^ 3 * lapSq f * (e * lapSq f) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (pow_nonneg hG.le 3) hH0)
        _ = e ^ 2 * (gradSq f ^ 3 * lapSq f ^ 3) := by ring
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 3 * gradSq f ^ 3 / (256 * π ^ 2) := ⟨_, rfl⟩
    rw [← hbdef]
    have hb0 : 0 ≤ b := by
      rw [hbdef]
      have := pow_nonneg hG.le 3
      positivity
    have hq : 0 ≤ 27 * lapSq f ^ 2 + 14 * b * lapSq f + 3 * b ^ 2 := by positivity
    have ham : 256 * b * lapSq f ^ 3 ≤ 27 * (lapSq f + b) ^ 4 := by
      have h := mul_nonneg (sq_nonneg (lapSq f - 3 * b)) hq
      have e1 : (lapSq f - 3 * b) ^ 2 * (27 * lapSq f ^ 2 + 14 * b * lapSq f + 3 * b ^ 2)
          = 27 * (lapSq f + b) ^ 4 - 256 * b * lapSq f ^ 3 := by ring
      linarith
    have h2 : stretching f ^ 4 ≤ (lapSq f + b) ^ 4 := by
      have hpi : (0:ℝ) < 9 * π ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hpi
      have e2 : 9 * π ^ 2 * (256 * b * lapSq f ^ 3) = 27 * (gradSq f ^ 3 * lapSq f ^ 3) := by
        rw [hbdef]
        have hpi' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      have h3' := mul_le_mul_of_nonneg_left ham hpi.le
      rw [e2] at h3'
      linarith
    by_contra hcon
    have hlt : lapSq f + b < stretching f := by linarith
    have := pow_lt_pow_left₀ hlt (add_nonneg hH0 hb0) (by norm_num : (4 : ℕ) ≠ 0)
    linarith

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma energy_at (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    eng (u t) = eng u₀ - 2 * ∫ τ in (0 : ℝ)..t, gradSq (u τ) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hu0 : InHs 2 u₀ := hu.initial ▸ hu.inHs 0 h0m
  have hut : MildSolution 2 1 t u₀ u := E37P11.mild_restrict' ht.2 hu
  have h := (energy_identity ht.1 one_pos hut hd hr).2
  have hz : modeE (u t) 0 = modeE u₀ 0 := by
    unfold modeE
    rw [zero_mode_const hu ht]
  rw [eng_eq (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) (hu.inHs t ht)),
    eng_eq (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) hu0), hz]
  linarith

lemma eng_cont (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun t => eng (u t)) (Icc (0 : ℝ) T) := by
  have hgi : IntervalIntegrable (fun s => gradSq (u s)) volume 0 T :=
    (gradSq_cont hu).intervalIntegrable_of_Icc hT
  have h1 := intervalIntegral.continuousOn_primitive_interval' hgi
    (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
  rw [Set.uIcc_of_le hT] at h1
  exact (continuousOn_const.sub (continuousOn_const.mul h1)).congr
    (fun t ht => energy_at hu hd hr hT ht)

theorem product_increment (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀)
    (hT : 0 ≤ T) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    eng (u t) * gradSq (u t) - eng (u s) * gradSq (u s) =
      2 * ∫ r in s..t, (eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2) := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hs) (by rw [Set.uIcc_of_le hT]; exact ht)
  have hgi : IntervalIntegrable (fun r => gradSq (u r)) volume s t :=
    ((gradSq_cont hu).intervalIntegrable_of_Icc hT).mono_set hsub
  have hDi : IntervalIntegrable (fun r => stretching (u r) - lapSq (u r)) volume s t :=
    (E37P11.D_intervalIntegrable hu hd hr hT).mono_set hsub
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun r => eng (u s) - 2 * ∫ τ in s..r, gradSq (u τ) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun r => gradSq (u s) + 2 * ∫ τ in s..r, (stretching (u τ) - lapSq (u τ)) := ⟨_, rfl⟩
  have hIcc : ∀ r ∈ Set.uIcc s t, r ∈ Icc (0 : ℝ) T ∧ s ≤ r := by
    intro r hr'
    rw [Set.uIcc_of_le hst] at hr'
    exact ⟨⟨hs.1.trans hr'.1, hr'.2.trans ht.2⟩, hr'.1⟩
  have hEv : ∀ r ∈ Set.uIcc s t, E r = eng (u r) := by
    intro r hr'
    obtain ⟨hrI, hsr⟩ := hIcc r hr'
    have hcont := (gradSq_cont hu).intervalIntegrable_of_Icc (μ := volume) hT
    have h0r : IntervalIntegrable (fun τ => gradSq (u τ)) volume 0 r := hcont.mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hrI))
    have h0s : IntervalIntegrable (fun τ => gradSq (u τ)) volume 0 s := hcont.mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hs))
    have hsubI := intervalIntegral.integral_interval_sub_left h0r h0s
    have a := energy_at hu hd hr hT hrI
    have b := energy_at hu hd hr hT hs
    rw [hE]
    show eng (u s) - 2 * ∫ τ in s..r, gradSq (u τ) = eng (u r)
    linarith
  have hFv : ∀ r ∈ Set.uIcc s t, F r = gradSq (u r) := by
    intro r hr'
    obtain ⟨hrI, hsr⟩ := hIcc r hr'
    have h := E37P11.gradSq_increment hu hd hr hs.1 hsr hrI.2
    rw [hF]
    show gradSq (u s) + 2 * ∫ τ in s..r, (stretching (u τ) - lapSq (u τ)) = gradSq (u r)
    linarith
  have hsm : s ∈ Set.uIcc s t := Set.left_mem_uIcc
  have hEac : AbsolutelyContinuousOnInterval E s t := by
    have h1 := (hgi.absolutelyContinuousOnInterval_intervalIntegral hsm).const_mul 2
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => eng (u s)) s t :=
      (LipschitzWith.const (eng (u s))).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [hE]
    exact h2.sub h1
  have hFac : AbsolutelyContinuousOnInterval F s t := by
    have h1 := (hDi.absolutelyContinuousOnInterval_intervalIntegral hsm).const_mul 2
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => gradSq (u s)) s t :=
      (LipschitzWith.const (gradSq (u s))).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [hF]
    exact h2.add h1
  have key := hEac.integral_deriv_mul_eq_sub hFac
  have hae : ∀ᵐ x, x ∈ Set.uIoc s t → deriv E x * F x + E x * deriv F x
      = 2 * (eng (u x) * (stretching (u x) - lapSq (u x)) - gradSq (u x) ^ 2) := by
    filter_upwards [hgi.ae_hasDerivAt_integral, hDi.ae_hasDerivAt_integral] with x h1 h2 hx
    have hx' : x ∈ Set.uIcc s t := Set.uIoc_subset_uIcc hx
    have dE : HasDerivAt E (-(2 * gradSq (u x))) x := by
      rw [hE]
      exact ((h1 hx' s hsm).const_mul 2).const_sub (eng (u s))
    have dF : HasDerivAt F (2 * (stretching (u x) - lapSq (u x))) x := by
      rw [hF]
      exact ((h2 hx' s hsm).const_mul 2).const_add (gradSq (u s))
    rw [dE.deriv, dF.deriv, hEv x hx', hFv x hx']
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    hEv t Set.right_mem_uIcc, hFv t Set.right_mem_uIcc, hEv s hsm, hFv s hsm] at key
  exact key.symm

lemma field_facts (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    InHs 3 (u t) ∧ DivFree (u t) ∧ IsRealField (u t) :=
  ⟨inHs3_along hs hu t ht,
    Jacobs.Geometry.Preserve.divFree_preserved 2 1 T u₀ u hu hd t ht,
    Jacobs.Geometry.Preserve.real_preserved 2 1 T u₀ u (by norm_num) one_pos hu hr t ht⟩

lemma prod_int (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) :
    IntervalIntegrable (fun r => eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2)
      volume 0 T := by
  have hE : ContinuousOn (fun t => eng (u t)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact eng_cont hu hd hr hT
  exact ((E37P11.D_intervalIntegrable hu hd hr hT).continuousOn_mul hE).sub
    (((gradSq_cont hu).pow 2).intervalIntegrable_of_Icc hT)

theorem product_region (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) (h0 : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, eng (u t) * gradSq (u t) ≤ 144 * π ^ 2 := by
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have hE : ContinuousOn (fun t => eng (u t)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact eng_cont hu hd hr hT
  have hHi : IntervalIntegrable
      (fun r => (eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) / 2) volume 0 T :=
    (((gradient_balance hT one_pos hu hd hr).1.continuousOn_mul hE).add
      (((gradSq_cont hu).pow 2).intervalIntegrable_of_Icc hT)).div_const 2
  have key := E37P14.barrier_closed (G := fun r => eng (u r) * gradSq (u r))
    (D := fun r => eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2)
    (H := fun r => (eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) / 2)
    (T := T) (K := 1 / (144 * π ^ 2)) hT (by positivity)
    ((eng_cont hu hd hr hT).mul (gradSq_cont hu)) (prod_int hu hd hr hT) hHi
    (fun r _ => by
      have h1 := eng_nonneg (u r)
      have h2 := lapSq_nn (u r)
      positivity)
    (fun s hs' t ht hst => product_increment hu hd hr hT hs' ht hst)
    (fun r hr' => by
      obtain ⟨a, b, c⟩ := field_facts hs hu hd hr hr'
      have hf := production_any_mean a b c
      have hQ : 0 ≤ eng (u r) * lapSq (u r) + gradSq (u r) ^ 2 :=
        add_nonneg (mul_nonneg (eng_nonneg _) (lapSq_nn _)) (sq_nonneg _)
      have h := E37P19.barrier_Pderiv (e := eng (u r)) (S := stretching (u r))
        (Q := eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) (P := eng (u r) * gradSq (u r))
        (M := 144 * π ^ 2) hM (mul_nonneg (eng_nonneg _) (gradSq_nn _)) hQ hf
      have e : (1 / (144 * π ^ 2) * (eng (u r) * gradSq (u r)) - 1)
          * ((eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) / 2)
          = (eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) * (eng (u r) * gradSq (u r) - 144 * π ^ 2)
            / (2 * (144 * π ^ 2)) := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
      show 2 * (eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2)
        ≤ (1 / (144 * π ^ 2) * (eng (u r) * gradSq (u r)) - 1)
          * ((eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) / 2)
      rw [e]
      refine le_trans (le_of_eq ?_) h
      ring)
    (by
      show 1 / (144 * π ^ 2) * (eng (u 0) * gradSq (u 0)) ≤ 1
      rw [hu.initial, div_mul_eq_mul_div, one_mul, div_le_one hM]
      exact h0)
  intro t ht
  have h := key t ht
  rw [div_mul_eq_mul_div, one_mul, div_le_one hM] at h
  exact h

lemma pointwise_reserve {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : eng f * gradSq f ≤ θ ^ 4 * (144 * π ^ 2)) :
    eng f * (stretching f - lapSq f) - gradSq f ^ 2 ≤ -(2 * (1 - θ)) * gradSq f ^ 2 := by
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have hf := production_any_mean h3 hd hr
  have hGH := (field_any_mean h3 hd hr).2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = eng f * lapSq f + gradSq f ^ 2 := ⟨_, rfl⟩
  rw [← hQ] at hf
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact add_nonneg (mul_nonneg (eng_nonneg _) (lapSq_nn _)) (sq_nonneg _)
  have h1 : eng f * gradSq f / (144 * π ^ 2) ≤ θ ^ 4 := (div_le_iff₀ hM).2 hP
  have h2 : (eng f * stretching f) ^ 4 ≤ (θ * Q) ^ 4 := by
    rw [mul_pow θ]
    exact hf.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hQ0 4))
  have h3' : eng f * stretching f ≤ θ * Q := by
    by_contra hcon
    have hlt := not_le.1 hcon
    have := pow_lt_pow_left₀ hlt (mul_nonneg hθ hQ0) (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have h4 : 2 * gradSq f ^ 2 ≤ Q := by
    rw [hQ]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hθ1)
  have e : eng f * (stretching f - lapSq f) - gradSq f ^ 2 = eng f * stretching f - Q := by
    rw [hQ]
    ring
  rw [e]
  linarith

lemma reserve_along (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hP : ∀ r ∈ Icc (0 : ℝ) T, eng (u r) * gradSq (u r) ≤ θ ^ 4 * (144 * π ^ 2))
    {s t : ℝ} (hs' : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    eng (u t) * gradSq (u t) + 4 * (1 - θ) * ∫ r in s..t, gradSq (u r) ^ 2
      ≤ eng (u s) * gradSq (u s) := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hs') (by rw [Set.uIcc_of_le hT]; exact ht)
  have hi := (prod_int hu hd hr hT).mono_set hsub
  have hg : IntervalIntegrable (fun r => gradSq (u r) ^ 2) volume s t :=
    (((gradSq_cont hu).pow 2).intervalIntegrable_of_Icc hT).mono_set hsub
  have hmono : (∫ r in s..t, (eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2))
      ≤ ∫ r in s..t, -(2 * (1 - θ)) * gradSq (u r) ^ 2 := by
    refine intervalIntegral.integral_mono_on hst hi (hg.const_mul _) (fun r hr' => ?_)
    have hrI : r ∈ Icc (0 : ℝ) T := ⟨hs'.1.trans hr'.1, hr'.2.trans ht.2⟩
    obtain ⟨a, b, c⟩ := field_facts hs hu hd hr hrI
    exact pointwise_reserve a b c hθ hθ1 (hP r hrI)
  rw [intervalIntegral.integral_const_mul] at hmono
  have h := product_increment hu hd hr hT hs' ht hst
  linarith

theorem product_antitone (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) (h0 : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2)
    {s t : ℝ} (hs' : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    eng (u t) * gradSq (u t) ≤ eng (u s) * gradSq (u s) := by
  have h := reserve_along hs hu hd hr hT (θ := 1) zero_le_one le_rfl
    (fun r hr' => by
      rw [one_pow, one_mul]
      exact product_region hs hu hd hr hT h0 r hr') hs' ht hst
  simpa using h

lemma gronwall_var {g a : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (ha : ContinuousOn a (Icc 0 T)) (ha0 : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ a t)
    (h : ∀ t ∈ Icc (0:ℝ) T, g t ≤ c + ∫ s in (0:ℝ)..t, a s * g s) :
    ∀ t ∈ Icc (0:ℝ) T, g t ≤ c * Real.exp (∫ s in (0:ℝ)..t, a s) := by
  have hai : IntervalIntegrable a volume 0 T := ha.intervalIntegrable_of_Icc hT
  have hagc : ContinuousOn (fun s => a s * g s) (Icc 0 T) := ha.mul hg
  have hagi : IntervalIntegrable (fun s => a s * g s) volume 0 T := hagc.intervalIntegrable_of_Icc hT
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => ∫ s in (0:ℝ)..t, a s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun t => c + ∫ s in (0:ℝ)..t, a s * g s := ⟨_, rfl⟩
  have hAc : ContinuousOn A (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hai
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rw [Set.uIcc_of_le hT] at h1
    rw [hA]
    exact h1
  have hBc : ContinuousOn B (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hagi
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rw [Set.uIcc_of_le hT] at h1
    rw [hB]
    exact continuousOn_const.add h1
  have hΦc : ContinuousOn (fun t => B t * Real.exp (-(A t))) (Icc 0 T) := hBc.mul hAc.neg.rexp
  have hder : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt (fun t => B t * Real.exp (-(A t)))
      (a x * Real.exp (-(A x)) * (g x - B x)) x := by
    intro x hx
    have hxI : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hx
    have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hxI)
    have dA : HasDerivAt A (a x) x := by
      rw [hA]
      exact intervalIntegral.integral_hasDerivAt_right (hai.mono_set hsub)
        ((ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (ha.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have dB : HasDerivAt B (a x * g x) x := by
      rw [hB]
      exact (intervalIntegral.integral_hasDerivAt_right (hagi.mono_set hsub)
        ((hagc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hagc.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add c
    refine (dB.mul dA.neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn (fun t => B t * Real.exp (-(A t))) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦc
      (f' := fun x => a x * Real.exp (-(A x)) * (g x - B x)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hder x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxI : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hx
      have h1 : g x ≤ B x := by
        rw [hB]
        exact h x hxI
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha0 x hxI) (Real.exp_pos _).le)
        (sub_nonpos.2 h1)
  intro t ht
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have h1 := hanti h0m ht ht.1
  have hA0 : A 0 = 0 := by rw [hA]; exact intervalIntegral.integral_same
  have hB0 : B 0 = c := by
    rw [hB]
    show c + ∫ s in (0:ℝ)..0, a s * g s = c
    rw [intervalIntegral.integral_same, add_zero]
  simp only [hA0, hB0, neg_zero, Real.exp_zero, mul_one] at h1
  have h2 : B t ≤ c * Real.exp (A t) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (A t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
  have h4 : g t ≤ B t := by
    rw [hB]
    exact h t ht
  have h5 : A t = ∫ s in (0:ℝ)..t, a s := by rw [hA]
  rw [← h5]
  exact h4.trans h2

theorem gradSq_bound_strict (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (h0 : eng u₀ * gradSq u₀ ≤ θ ^ 4 * (144 * π ^ 2)) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤ gradSq u₀ *
      Real.exp (3 * (eng u₀ * gradSq u₀) / (512 * π ^ 2 * (1 - θ))) := by
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have h0' : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2 := by
    refine h0.trans ?_
    have h1 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ hθ1.le
    exact (mul_le_mul_of_nonneg_right h1 hM.le).trans_eq (one_mul _)
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have hPle : ∀ r ∈ Icc (0 : ℝ) T, eng (u r) * gradSq (u r) ≤ θ ^ 4 * (144 * π ^ 2) := by
    intro r hr'
    have h := product_antitone hs hu hd hr hT h0' h0m hr' hr'.1
    rw [hu.initial] at h
    exact h.trans h0
  have hgc := gradSq_cont hu
  have hac : ContinuousOn (fun s => 3 / (128 * π ^ 2) * gradSq (u s) ^ 2) (Icc 0 T) :=
    continuousOn_const.mul (hgc.pow 2)
  have hint : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ gradSq u₀ +
      ∫ s in (0:ℝ)..t, (3 / (128 * π ^ 2) * gradSq (u s) ^ 2) * gradSq (u s) := by
    intro t ht
    have h := E37P11.gradSq_increment hu hd hr le_rfl ht.1 ht.2
    rw [hu.initial] at h
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact ht)
    have hDi := (E37P11.D_intervalIntegrable hu hd hr hT).mono_set hsub
    have hri : IntervalIntegrable
        (fun s => (3 / (128 * π ^ 2) * gradSq (u s) ^ 2) * gradSq (u s)) volume 0 t :=
      ((hac.mul hgc).intervalIntegrable_of_Icc hT).mono_set hsub
    have hmono : (∫ s in (0:ℝ)..t, 2 * (stretching (u s) - lapSq (u s)))
        ≤ ∫ s in (0:ℝ)..t, (3 / (128 * π ^ 2) * gradSq (u s) ^ 2) * gradSq (u s) := by
      refine intervalIntegral.integral_mono_on ht.1 (hDi.const_mul 2) hri (fun s hs' => ?_)
      have hsI : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans ht.2⟩
      obtain ⟨a, b, c⟩ := field_facts hs hu hd hr hsI
      have h1 := diff_le_cubic a b c
      have e : (3 / (128 * π ^ 2) * gradSq (u s) ^ 2) * gradSq (u s)
          = 2 * (3 * gradSq (u s) ^ 3 / (256 * π ^ 2)) := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rw [e]
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  intro t ht
  have hg := gronwall_var (g := fun s => gradSq (u s))
    (a := fun s => 3 / (128 * π ^ 2) * gradSq (u s) ^ 2) hT hgc hac
    (fun s _ => by positivity) hint t ht
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gradSq_nn _))
  have hres := reserve_along hs hu hd hr hT hθ hθ1.le hPle h0m ht ht.1
  rw [hu.initial] at hres
  have hP0 : 0 ≤ eng (u t) * gradSq (u t) := mul_nonneg (eng_nonneg _) (gradSq_nn _)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hI : (∫ s in (0:ℝ)..t, gradSq (u s) ^ 2) ≤ eng u₀ * gradSq u₀ / (4 * (1 - θ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [intervalIntegral.integral_const_mul]
  have h2 := mul_le_mul_of_nonneg_left hI (show (0:ℝ) ≤ 3 / (128 * π ^ 2) by positivity)
  refine h2.trans (le_of_eq ?_)
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1θ' : (1 - θ) ≠ 0 := h1θ.ne'
  field_simp
  ring

theorem gradSq_bound_radius (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {B : ℝ} (hB : hsNormSq 1 u₀ ≤ B) (hB12 : B < 12) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      4 * π ^ 2 * B * Real.exp (3 * B ^ 2 / (512 * (1 - Real.sqrt (B / 12)))) := by
  have h2 : InHs 2 u₀ := hs 2
  have h0 : InHs 0 u₀ := hs 0
  have hsplit := (h1_split (hs 1) h0).2
  have heng := eng_eq h0
  have hmean : modeE u₀ 0 ≤ hsNormSq 0 u₀ := by
    have h := eng_nonneg u₀
    linarith
  have hmean0 : 0 ≤ modeE u₀ 0 := modeE_nn _ _
  have hg0 := gradSq_nn u₀
  have he0 := eng_nonneg u₀
  have hpi : (0:ℝ) < π ^ 2 := by positivity
  have hsum : eng u₀ + gradSq u₀ / (4 * π ^ 2) ≤ B := by linarith
  have hG4 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hg0 (by positivity)
  have hGB : gradSq u₀ ≤ 4 * π ^ 2 * B := by
    have h : gradSq u₀ / (4 * π ^ 2) ≤ B := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hB0 : 0 ≤ B := by linarith
  have hprod : eng u₀ * (gradSq u₀ / (4 * π ^ 2)) ≤ B ^ 2 / 4 := by
    have h1 : (eng u₀ + gradSq u₀ / (4 * π ^ 2)) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (add_nonneg he0 hG4) hsum 2
    nlinarith [sq_nonneg (eng u₀ - gradSq u₀ / (4 * π ^ 2))]
  have hP : eng u₀ * gradSq u₀ ≤ π ^ 2 * B ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hprod (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
    have e : 4 * π ^ 2 * (eng u₀ * (gradSq u₀ / (4 * π ^ 2))) = eng u₀ * gradSq u₀ := by
      field_simp
    rw [e] at h
    linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.sqrt (B / 12) := ⟨_, rfl⟩
  rw [← hθdef]
  have hθ0 : 0 ≤ θ := hθdef ▸ Real.sqrt_nonneg _
  have hθ1 : θ < 1 := by
    rw [hθdef, Real.sqrt_lt' one_pos]
    linarith
  have hθ2 : θ ^ 2 = B / 12 := by rw [hθdef, Real.sq_sqrt (by positivity)]
  have hθ4 : θ ^ 4 * (144 * π ^ 2) = π ^ 2 * B ^ 2 := by
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθ2]
    ring
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  intro t ht
  have h := gradSq_bound_strict hs hu hd hr hT hθ0 hθ1 (hP.trans_eq hθ4.symm) t ht
  refine h.trans (mul_le_mul hGB (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
  have h1 : 3 * (eng u₀ * gradSq u₀) / (512 * π ^ 2 * (1 - θ))
      ≤ 3 * (π ^ 2 * B ^ 2) / (512 * π ^ 2 * (1 - θ)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine h1.trans (le_of_eq ?_)
  have hpi' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1θ' : (1 - θ) ≠ 0 := h1θ.ne'
  field_simp

theorem inside_of_gradSq_lt {f : Field} (h3 : InHs 3 f) (h0 : InHs 0 f) (hlt : gradSq f < 24 * π ^ 2) :
    eng f * gradSq f < 144 * π ^ 2 := by
  have hg0 := gradSq_nn f
  have h2 : InHs 2 (noMean f) :=
    noMean_inHs (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2:ℝ) ≤ 3) h3)
  have hgap : 4 * π ^ 2 * eng f ≤ gradSq f := by
    have h := E37P16.gap_of_zero_mean h2 (noMean_zero f)
    have e : ∑' k, modeE (noMean f) k * waveSq k = gradSq (noMean f) := tsum_congr fun k => mul_comm _ _
    rw [e, gradSq_noMean] at h
    exact h
  have he0 := eng_nonneg f
  have hpi : (0:ℝ) < 4 * π ^ 2 := by positivity
  refine lt_of_mul_lt_mul_left ?_ hpi.le
  calc 4 * π ^ 2 * (eng f * gradSq f) = (4 * π ^ 2 * eng f) * gradSq f := by ring
    _ ≤ gradSq f * gradSq f := mul_le_mul_of_nonneg_right hgap hg0
    _ < (24 * π ^ 2) * (24 * π ^ 2) := mul_self_lt_mul_self hg0 hlt
    _ = 4 * π ^ 2 * (144 * π ^ 2) := by ring

end

end E37P20

#print axioms E37P20.diff_le_cubic
#print axioms E37P20.product_increment
#print axioms E37P20.product_region
#print axioms E37P20.product_antitone
#print axioms E37P20.gradSq_bound_strict
#print axioms E37P20.gradSq_bound_radius
#print axioms E37P20.inside_of_gradSq_lt
