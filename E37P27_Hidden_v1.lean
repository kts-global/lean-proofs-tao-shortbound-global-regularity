import E37P27_Envelope_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Envelope

theorem interaction_sharp {f : Field} (c : Cls f) :
    ‖fB f c.h2‖ ^ 2 ≤ Real.sqrt (gradSq f ^ 3 * lapSq f) / (3 * π) := by
  have h := E37P20.nonlin_sq_balanced c.h2 c.mean c.div
  have le := norm_fB_le f c.h2
  have N0 : 0 ≤ ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have p : (0:ℝ) < 3 * π := by positivity
  have s : 3 * π * (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) ≤ Real.sqrt (gradSq f ^ 3 * lapSq f) := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (le_of_eq ?_) h
    ring
  rw [le_div_iff₀ p]
  have := mul_le_mul_of_nonneg_right le p.le
  linarith

theorem shared_budget {f : Field} (c : Cls f) (he : 0 < total f) (hD : 0 < D f) :
    total f * stretching f ^ 2 / D f + ‖Wf f c‖ ^ 2 ≤ Real.sqrt (gradSq f ^ 3 * lapSq f) / (3 * π) := by
  have v := field_residual_variance c he.ne'
  have e : total f * stretching f ^ 2 / D f + ‖Wf f c‖ ^ 2 = ‖fB f c.h2‖ ^ 2 := by
    have := hD.ne'
    field_simp
    linarith
  rw [e]
  exact interaction_sharp c

def chi (f : Field) (c : Cls f) : ℝ := ‖Wf f c‖ ^ 2 / ‖fB f c.h2‖ ^ 2

lemma chi_nonneg (f : Field) (c : Cls f) : 0 ≤ chi f c := div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem hidden_slack {f : Field} (c : Cls f) (he : 0 < total f) (hD : 0 < D f) (hB : ‖fB f c.h2‖ ≠ 0)
    {ν b : ℝ} (hν : 0 < ν) (b0 : 0 < b) (b1 : b < 1) :
    sig b (total f * lapSq f / gradSq f ^ 2)
        + chi f c * (total f * lapSq f / gradSq f ^ 2 - b) / 3 ≤ slack b ν f := by
  obtain ⟨G0, q1, p0, _⟩ := field_point c he hν
  have H0 := lapSq_nn f
  have B0 : 0 < ‖fB f c.h2‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) hB.symm) 2
  have v := field_residual_variance c he.ne'
  have eS : total f * stretching f ^ 2 = D f * ‖fB f c.h2‖ ^ 2 * (1 - chi f c) := by
    have : D f * ‖fB f c.h2‖ ^ 2 * (1 - chi f c) = D f * ‖fB f c.h2‖ ^ 2 - D f * ‖Wf f c‖ ^ 2 := by
      unfold chi
      have := B0.ne'
      field_simp
    rw [this]
    linarith
  have chi0 := chi_nonneg f c
  have chi1 : chi f c ≤ 1 := by
    have l : 0 ≤ total f * stretching f ^ 2 := mul_nonneg he.le (sq_nonneg _)
    rw [eS] at l
    have := pos_of_mul_pos_right (show 0 < D f * ‖fB f c.h2‖ ^ 2 from mul_pos hD B0) hD.le
    by_contra h
    have h' : 1 - chi f c < 0 := by linarith [not_le.1 h]
    have := mul_neg_of_pos_of_neg (mul_pos hD B0) h'
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = total f * lapSq f / gradSq f ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = total f * gradSq f / prodP ν := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = total f * stretching f / (ν * gradSq f ^ 2) := ⟨_, rfl⟩
  rw [← hq] at q1 ⊢
  rw [← hp] at p0
  have sl : slack b ν f = mm b * p + q - b - a := by
    unfold slack; rw [← hp, ← hq, ← ha]
  rw [sl]
  have P0 := prodP_pos hν
  have Hq : lapSq f = q * gradSq f ^ 2 / total f := by
    rw [hq]
    have := G0.ne'
    have := he.ne'
    field_simp
  have Dq : D f = (q - 1) * gradSq f ^ 2 := by
    unfold D
    rw [Hq]
    have := he.ne'
    field_simp
  have Bs := interaction_sharp c
  have a2 : a ^ 2 = total f * D f * ‖fB f c.h2‖ ^ 2 * (1 - chi f c) / (ν ^ 2 * gradSq f ^ 4) := by
    have e : a ^ 2 = total f * (total f * stretching f ^ 2) / (ν ^ 2 * gradSq f ^ 4) := by
      rw [ha]
      have := G0.ne'
      have := hν.ne'
      field_simp
    rw [e, eS]
    ring
  have a4 : a ^ 4 ≤ (1 - chi f c) ^ 2 * (16 * p * q * (q - 1) ^ 2) := by
    have N0 : 0 ≤ ‖fB f c.h2‖ ^ 2 := sq_nonneg _
    have Bsq : (‖fB f c.h2‖ ^ 2) ^ 2 ≤ gradSq f ^ 3 * lapSq f / (9 * π ^ 2) := by
      have h := pow_le_pow_left₀ N0 Bs 2
      refine h.trans (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg G0.le 3) H0)]
      ring
    have e : a ^ 4 = (1 - chi f c) ^ 2 * (total f ^ 2 * D f ^ 2 / (ν ^ 4 * gradSq f ^ 8))
        * (‖fB f c.h2‖ ^ 2) ^ 2 := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [this, a2]
      have := G0.ne'
      have := hν.ne'
      field_simp
    have K0 : 0 ≤ (1 - chi f c) ^ 2 * (total f ^ 2 * D f ^ 2 / (ν ^ 4 * gradSq f ^ 8)) := by
      have := pow_pos G0 8
      have : 0 ≤ total f ^ 2 * D f ^ 2 / (ν ^ 4 * gradSq f ^ 8) := by positivity
      exact mul_nonneg (sq_nonneg _) this
    rw [e]
    refine (mul_le_mul_of_nonneg_left Bsq K0).trans (le_of_eq ?_)
    rw [Dq, Hq, hp]
    unfold prodP
    have := G0.ne'
    have := he.ne'
    have := hν.ne'
    have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  obtain ⟨s, hs⟩ : ∃ s, s = sig b q := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ sig_nonneg b0 b1 q1
  have X0 : 0 < q - b := by linarith
  have s3 : s ≤ (q - b) / 3 := by
    rw [hs]
    have id := cubic_identity b q
    have l : 0 ≤ 27 * b ^ 2 * (1 - b) * (q * (q - 1) ^ 2) := by
      have : 0 ≤ 1 - b := by linarith
      have : 0 ≤ q := by linarith
      positivity
    unfold sig
    rw [← id, div_le_iff₀ (by positivity)]
    have e : (q - b) / 3 * (12 * (q - b) ^ 2) = 4 * (q - b) ^ 3 := by ring
    linarith
  have mp0 : 0 ≤ mm b * p := mul_nonneg (mm_pos b0 b1).le p0
  obtain ⟨R, hR⟩ : ∃ R, R = mm b * p + q - b - s := ⟨_, rfl⟩
  have R23 : 2 * (q - b) / 3 ≤ R := by rw [hR]; linarith
  have R0 : 0 ≤ R := le_trans (by positivity) R23
  have main : a ≤ (1 - chi f c / 2) * R := by
    have rhs0 : 0 ≤ (1 - chi f c / 2) * R := mul_nonneg (by linarith) R0
    rcases le_total a 0 with h | h
    · exact h.trans rhs0
    rcases eq_or_lt_of_le chi1 with k | k
    · have z : a ^ 2 = 0 := by rw [a2, k]; ring
      have : a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 z
      rw [this]; exact rhs0
    obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (1 - chi f c) := ⟨_, rfl⟩
    have w0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.2 (by linarith)
    have w2 : w ^ 2 = 1 - chi f c := by rw [hw]; exact Real.sq_sqrt (by linarith)
    have a' : (a / w) ^ 4 ≤ 16 * p * q * (q - 1) ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos w0 4)]
      have e : w ^ 4 = (1 - chi f c) ^ 2 := by
        have : w ^ 4 = (w ^ 2) ^ 2 := by ring
        rw [this, w2]
      rw [e, mul_comm (16 * p * q * (q - 1) ^ 2)]
      exact a4
    have env := envelope b0 b1 p0 q1 a'
    rw [← hs] at env
    have l : a / w ≤ R := by rw [hR]; linarith
    have l' : a ≤ R * w := (div_le_iff₀ w0).1 l
    have wle : w ≤ 1 - chi f c / 2 := by
      have : w ^ 2 ≤ (1 - chi f c / 2) ^ 2 := by
        rw [w2]; nlinarith [sq_nonneg (chi f c)]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) this
    exact l'.trans (by rw [mul_comm (1 - chi f c / 2)]; exact mul_le_mul_of_nonneg_left wle R0)
  have half : chi f c * (q - b) / 3 ≤ chi f c / 2 * R := by
    have := mul_le_mul_of_nonneg_left R23 (show 0 ≤ chi f c / 2 by linarith)
    refine le_trans (le_of_eq ?_) this
    ring
  rw [← hs]
  have e : (1 - chi f c / 2) * R = R - chi f c / 2 * R := by ring
  rw [e] at main
  rw [hR] at main half
  linarith

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem psi_rate_hidden (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hDa : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) (hD : 0 < D (u t))
    (hB : ‖fB (u t) (cls_along hν hu hDa (Ioo_subset_Icc_self ht)).h2‖ ≠ 0) :
    2 * ν * total (u t) ^ (b - 1)
        * (sig b (qq u t) + chi (u t) (cls_along hν hu hDa (Ioo_subset_Icc_self ht)) * (qq u t - b) / 3)
      ≤ deriv (fun s => Psi b ν (u s)) t := by
  have tI := Ioo_subset_Icc_self ht
  have e0 := energy_never_vanishes hν hu hDa h0 t tI
  rw [(psi_deriv hν hu hDa h0 b0 b1 ht).deriv]
  exact mul_le_mul_of_nonneg_left (hidden_slack (cls_along hν hu hDa tI) e0 hD hB hν b0 b1)
    (mul_nonneg (mul_nonneg two_pos.le hν.le) (Real.rpow_nonneg e0.le _))

lemma slack_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    (b : ℝ) : ContinuousOn (fun s => slack b ν (u s)) (Icc 0 T) := by
  have eC := total_cont hν hu hD hT
  have GC := gradSq_cont hu
  have HC := lapSq_cont hu
  have SC := stretching_continuous hν hu hD hT
  have G0 : ∀ x ∈ Icc (0:ℝ) T, gradSq (u x) ≠ 0 := fun x hx => (grad_pos_along hν hu hD h0 hx).ne'
  unfold slack
  refine (((continuousOn_const.mul ((eC.mul GC).div_const _)).add
    ((eC.mul HC).div (GC.pow 2) fun x hx => pow_ne_zero 2 (G0 x hx))).sub continuousOn_const).sub
    ((eC.mul SC).div (continuousOn_const.mul (GC.pow 2)) fun x hx =>
      mul_ne_zero hν.ne' (pow_ne_zero 2 (G0 x hx)))

theorem psi_identity (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Psi b ν (u t) - Psi b ν (u s)
      = ∫ r in s..t, 2 * ν * total (u r) ^ (b - 1) * slack b ν (u r) := by
  have hT : 0 ≤ T := hs.trans (hst.trans htT)
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have eC := total_cont hν hu hD hT
  have pos : ∀ x ∈ Icc (0:ℝ) T, total (u x) ≠ 0 := fun x hx => (energy_never_vanishes hν hu hD h0 x hx).ne'
  have dC : ContinuousOn (fun r => 2 * ν * total (u r) ^ (b - 1) * slack b ν (u r)) (Icc s t) :=
    ((continuousOn_const.mul (eC.rpow_const fun x hx => Or.inl (pos x hx))).mul
      (slack_cont hν hu hD h0 hT b)).mono sub
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst ((psi_cont hν hu hD h0 hT b).mono sub)
    (fun r hr => psi_deriv hν hu hD h0 b0 b1 ⟨lt_of_le_of_lt hs hr.1, lt_of_lt_of_le hr.2 htT⟩)
    (dC.intervalIntegrable_of_Icc hst)).symm

end Jacobs.Geometry.Envelope
