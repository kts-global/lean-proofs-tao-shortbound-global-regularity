import E37P26_Rate_v3

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Envelope

def mm (b : ℝ) : ℝ := 1 / (4 * b ^ 2 * (1 - b))

def kap (b : ℝ) : ℝ := 4 * b ^ 2 * (1 - b) * (1 + b)

def prodP (ν : ℝ) : ℝ := 144 * π ^ 2 * ν ^ 4

def sig (b q : ℝ) : ℝ := ((3 * b - 2) * q - b) ^ 2 * ((3 * b + 1) * q - 4 * b) / (12 * (q - b) ^ 2)

theorem cubic_identity (b q : ℝ) :
    4 * (q - b) ^ 3 - 27 * b ^ 2 * (1 - b) * (q * (q - 1) ^ 2)
      = ((3 * b - 2) * q - b) ^ 2 * ((3 * b + 1) * q - 4 * b) := by ring

lemma sig_nonneg {b q : ℝ} (b0 : 0 < b) (b1 : b < 1) (hq : 1 ≤ q) : 0 ≤ sig b q := by
  unfold sig
  have l : 0 ≤ (3 * b + 1) * q - 4 * b := by nlinarith
  exact div_nonneg (mul_nonneg (sq_nonneg _) l) (by positivity)

lemma kap_pos {b : ℝ} (b0 : 0 < b) (b1 : b < 1) : 0 < kap b := by
  unfold kap
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 + b := by linarith
  positivity

lemma mm_pos {b : ℝ} (b0 : 0 < b) (b1 : b < 1) : 0 < mm b := by
  unfold mm
  have h1 : 0 < 1 - b := by linarith
  positivity

lemma prodP_pos {ν : ℝ} (hν : 0 < ν) : 0 < prodP ν := by
  unfold prodP
  positivity

theorem envelope {a b p q : ℝ} (b0 : 0 < b) (b1 : b < 1) (hp : 0 ≤ p) (hq : 1 ≤ q)
    (ha : a ^ 4 ≤ 16 * p * q * (q - 1) ^ 2) : a + sig b q ≤ mm b * p + q - b := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = q - b := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; linarith
  have h1b : 0 < 1 - b := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sig b q := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ sig_nonneg b0 b1 hq
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 27 * b ^ 2 * (1 - b) / 4 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have Kq : 0 ≤ K * (q * (q - 1) ^ 2) := mul_nonneg K0 (mul_nonneg (by linarith) (sq_nonneg _))
  have e3 : X ^ 3 - 3 * X ^ 2 * s = K * (q * (q - 1) ^ 2) := by
    have e : 3 * X ^ 2 * s = X ^ 3 - K * (q * (q - 1) ^ 2) := by
      rw [hs]
      unfold sig
      rw [← cubic_identity b q, ← hX, hK]
      have := X0.ne'
      field_simp
      ring
    linarith
  have sX : s ≤ X := by
    have : 3 * X ^ 2 * s ≤ X ^ 2 * X := by nlinarith
    nlinarith [pow_pos X0 2]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = X - s := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; linarith
  have Y3 : K * (q * (q - 1) ^ 2) ≤ Y ^ 3 := by
    have e : Y ^ 3 = (X ^ 3 - 3 * X ^ 2 * s) + s ^ 2 * (3 * X - s) := by rw [hY]; ring
    have : 0 ≤ s ^ 2 * (3 * X - s) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have mp0 : 0 ≤ mm b * p := mul_nonneg (mm_pos b0 b1).le hp
  have amgm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 256 * x * y ^ 3 ≤ 27 * (x + y) ^ 4 := by
    intro x y hx hy
    have hq' : 0 ≤ 3 * x ^ 2 + 14 * x * y + 27 * y ^ 2 := by positivity
    have h := mul_nonneg (sq_nonneg (3 * x - y)) hq'
    have e : (3 * x - y) ^ 2 * (3 * x ^ 2 + 14 * x * y + 27 * y ^ 2)
        = 27 * (x + y) ^ 4 - 256 * x * y ^ 3 := by ring
    linarith
  have A := amgm (mm b * p) Y mp0 Y0
  have mK : mm b * K = 27 / 16 := by
    rw [hK]
    unfold mm
    have := b0.ne'
    have := h1b.ne'
    field_simp
    ring
  have B : 16 * p * q * (q - 1) ^ 2 * 27 ≤ 27 * (mm b * p + Y) ^ 4 := by
    have c : 256 * (mm b * p) * (K * (q * (q - 1) ^ 2)) ≤ 256 * (mm b * p) * Y ^ 3 :=
      mul_le_mul_of_nonneg_left Y3 (by positivity)
    have e : 256 * (mm b * p) * (K * (q * (q - 1) ^ 2)) = 16 * p * q * (q - 1) ^ 2 * 27 := by
      have e' : 256 * (mm b * p) * (K * (q * (q - 1) ^ 2))
          = 256 * (mm b * K) * (p * (q * (q - 1) ^ 2)) := by ring
      rw [e', mK]; ring
    linarith
  have C : a ^ 4 ≤ (mm b * p + Y) ^ 4 := by linarith
  have D' : a ≤ mm b * p + Y := by
    rcases le_total a 0 with h | h
    · exact h.trans (add_nonneg mp0 Y0)
    · exact (pow_le_pow_iff_left₀ h (add_nonneg mp0 Y0) (by norm_num : (4:ℕ) ≠ 0)).1 C
  rw [← hs]
  have : Y = q - b - s := by rw [hY, hX]
  linarith

lemma field_point {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν) :
    0 < gradSq f ∧ 1 ≤ total f * lapSq f / gradSq f ^ 2 ∧ 0 ≤ total f * gradSq f / prodP ν ∧
      (total f * stretching f / (ν * gradSq f ^ 2)) ^ 4
        ≤ 16 * (total f * gradSq f / prodP ν) * (total f * lapSq f / gradSq f ^ 2)
          * (total f * lapSq f / gradSq f ^ 2 - 1) ^ 2 := by
  have G0 : 0 < gradSq f := lt_of_lt_of_le (mul_pos (by positivity) he) (total_le_grad c.h2 c.mean)
  obtain ⟨hb, hGH⟩ := E37P20.field_any_mean c.h3 c.div c.real
  rw [eng_total c.mean] at hb hGH
  have H0 := lapSq_nn f
  have P0 := prodP_pos hν
  refine ⟨G0, ?_, div_nonneg (mul_nonneg he.le G0.le) P0.le, ?_⟩
  · rw [le_div_iff₀ (pow_pos G0 2), one_mul]
    exact hGH
  · have key : 9 * π ^ 2 * total f ^ 4 * stretching f ^ 4
        ≤ total f ^ 2 * (gradSq f ^ 3 * lapSq f * (total f * lapSq f - gradSq f ^ 2) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hb (sq_nonneg (total f))
      refine le_trans (le_of_eq ?_) h
      ring
    have den : 0 < 9 * π ^ 2 * ν ^ 4 * gradSq f ^ 8 := by
      have := pow_pos G0 8
      positivity
    have l : (total f * stretching f / (ν * gradSq f ^ 2)) ^ 4
        = 9 * π ^ 2 * total f ^ 4 * stretching f ^ 4 / (9 * π ^ 2 * ν ^ 4 * gradSq f ^ 8) := by
      have := G0.ne'
      have := hν.ne'
      have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
    have r : 16 * (total f * gradSq f / prodP ν) * (total f * lapSq f / gradSq f ^ 2)
          * (total f * lapSq f / gradSq f ^ 2 - 1) ^ 2
        = total f ^ 2 * (gradSq f ^ 3 * lapSq f * (total f * lapSq f - gradSq f ^ 2) ^ 2)
          / (9 * π ^ 2 * ν ^ 4 * gradSq f ^ 8) := by
      unfold prodP
      have := G0.ne'
      have := hν.ne'
      have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [l, r]
    exact div_le_div_of_nonneg_right key den.le

theorem field_slack {f : Field} (c : Cls f) (he : 0 < total f) {ν b : ℝ} (hν : 0 < ν) (b0 : 0 < b) (b1 : b < 1) :
    total f * stretching f / (ν * gradSq f ^ 2) + sig b (total f * lapSq f / gradSq f ^ 2)
      ≤ mm b * (total f * gradSq f / prodP ν) + total f * lapSq f / gradSq f ^ 2 - b := by
  obtain ⟨_, hq, hp, ha⟩ := field_point c he hν
  exact envelope b0 b1 hp hq ha

def Psi (b ν : ℝ) (f : Field) : ℝ := total f ^ b / gradSq f - total f ^ (1 + b) / (kap b * prodP ν)

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

def qq (u : ℝ → Field) (t : ℝ) : ℝ := total (u t) * lapSq (u t) / gradSq (u t) ^ 2

def slack (b ν : ℝ) (f : Field) : ℝ :=
  mm b * (total f * gradSq f / prodP ν) + total f * lapSq f / gradSq f ^ 2 - b
    - total f * stretching f / (ν * gradSq f ^ 2)

theorem psi_deriv (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => Psi b ν (u s)) (2 * ν * total (u t) ^ (b - 1) * slack b ν (u t)) t := by
  have tI := Ioo_subset_Icc_self ht
  have e0 := energy_never_vanishes hν hu hD h0 t tI
  have G0 := grad_pos_along hν hu hD h0 tI
  have de := total_deriv hν hu hD ht
  have dG := gradSq_deriv hν hu hD ht
  have d1 := (de.rpow_const (p := b) (Or.inl e0.ne')).div dG G0.ne'
  have d2 := (de.rpow_const (p := 1 + b) (Or.inl e0.ne')).div_const (kap b * prodP ν)
  have d := d1.sub d2
  refine d.congr_deriv ?_
  have eb : total (u t) ^ b = total (u t) ^ (b - 1) * total (u t) := by
    have h := Real.rpow_add e0 (b - 1) 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have e1 : (1 + b) - 1 = b := by ring
  rw [e1, eb]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total (u t) ^ (b - 1) := ⟨_, rfl⟩
  rw [← hE]
  unfold slack kap mm
  have h1 : (1:ℝ) - b ≠ 0 := (show (0:ℝ) < 1 - b by linarith).ne'
  have h2 : (1:ℝ) + b ≠ 0 := (show (0:ℝ) < 1 + b by linarith).ne'
  have := b0.ne'
  have := hν.ne'
  have := G0.ne'
  have := (prodP_pos hν).ne'
  field_simp
  ring

lemma psi_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    (b : ℝ) : ContinuousOn (fun s => Psi b ν (u s)) (Icc 0 T) := by
  have eC := total_cont hν hu hD hT
  have pos : ∀ x ∈ Icc (0:ℝ) T, total (u x) ≠ 0 := fun x hx => (energy_never_vanishes hν hu hD h0 x hx).ne'
  have G0 : ∀ x ∈ Icc (0:ℝ) T, gradSq (u x) ≠ 0 := fun x hx => (grad_pos_along hν hu hD h0 hx).ne'
  exact ((eC.rpow_const fun x hx => Or.inl (pos x hx)).div (gradSq_cont hu) G0).sub
    ((eC.rpow_const fun x hx => Or.inl (pos x hx)).div_const _)

lemma slack_ge (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    sig b (qq u t) ≤ slack b ν (u t) ∧ 0 ≤ sig b (qq u t) ∧ 1 ≤ qq u t := by
  have c := cls_along hν hu hD ht
  have e0 := energy_never_vanishes hν hu hD h0 t ht
  have h := field_slack c e0 hν b0 b1
  have q1 := (field_point c e0 hν).2.1
  refine ⟨?_, sig_nonneg b0 b1 q1, q1⟩
  unfold slack qq
  linarith

theorem psi_monotone (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) : MonotoneOn (fun s => Psi b ν (u s)) (Icc 0 T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (psi_cont hν hu hD h0 hT b) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (psi_deriv hν hu hD h0 b0 b1 ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(psi_deriv hν hu hD h0 b0 b1 ht).deriv]
    have tI := Ioo_subset_Icc_self ht
    have s := slack_ge hν hu hD h0 b0 b1 tI
    have e0 := energy_never_vanishes hν hu hD h0 t tI
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hν.le) (Real.rpow_nonneg e0.le _))
      (s.2.1.trans s.1)

lemma sig_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) : ContinuousOn (fun s => sig b (qq u s)) (Icc 0 T) := by
  have eC := total_cont hν hu hD hT
  have G0 : ∀ x ∈ Icc (0:ℝ) T, gradSq (u x) ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (grad_pos_along hν hu hD h0 hx).ne'
  have qC : ContinuousOn (fun s => qq u s) (Icc 0 T) := (eC.mul (lapSq_cont hu)).div ((gradSq_cont hu).pow 2) G0
  unfold sig
  refine ((((continuousOn_const.mul qC).sub continuousOn_const).pow 2).mul
    ((continuousOn_const.mul qC).sub continuousOn_const)).div
    (continuousOn_const.mul ((qC.sub continuousOn_const).pow 2)) fun x hx => ?_
  have q1 := (slack_ge hν hu hD h0 b0 b1 hx).2.2
  have : (qq u x - b) ^ 2 ≠ 0 := pow_ne_zero 2 (show (0:ℝ) < qq u x - b by linarith).ne'
  exact mul_ne_zero (by norm_num) this

theorem departure_budget (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    2 * ν * total (u s) ^ (b - 1) * (∫ r in s..t, sig b (qq u r)) ≤ Psi b ν (u t) - Psi b ν (u s) := by
  have hT : 0 ≤ T := hs.trans (hst.trans htT)
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have sI : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans htT⟩
  have es := energy_never_vanishes hν hu hD h0 s sI
  have sc : ContinuousOn (fun r => 2 * ν * total (u s) ^ (b - 1) * sig b (qq u r)) (Icc s t) :=
    continuousOn_const.mul ((sig_cont hν hu hD h0 hT b0 b1).mono sub)
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    ((psi_cont hν hu hD h0 hT b).mono sub)
    (g' := fun r => 2 * ν * total (u r) ^ (b - 1) * slack b ν (u r))
    (φ := fun r => 2 * ν * total (u s) ^ (b - 1) * sig b (qq u r))
    (fun r hr => (psi_deriv hν hu hD h0 b0 b1
      ⟨lt_of_le_of_lt hs hr.1, lt_of_lt_of_le hr.2 htT⟩).hasDerivWithinAt)
    (sc.integrableOn_compact isCompact_Icc)
    (fun r hr => by
      have rI : r ∈ Icc (0:ℝ) T := ⟨hs.trans hr.1.le, hr.2.le.trans htT⟩
      have er := energy_never_vanishes hν hu hD h0 r rI
      have le : total (u r) ≤ total (u s) := by
        have hr' : MildSolution 2 ν r u₀ u := mild_horizon hu rI.2
        have a := energy_along hν hr' hD (t := r) ⟨rI.1, le_rfl⟩
        have c := energy_along hν hr' hD (t := s) ⟨hs, hr.1.le⟩
        have gi : ∀ x, 0 ≤ x → x ≤ r → IntervalIntegrable (fun τ => gradSq (u τ)) volume 0 x := fun x x0 xr =>
          ((gradSq_cont hr').mono (Icc_subset_Icc le_rfl xr)).intervalIntegrable_of_Icc x0
        have d := intervalIntegral.integral_interval_sub_left (gi r rI.1 le_rfl) (gi s hs hr.1.le)
        have n : 0 ≤ ∫ τ in s..r, gradSq (u τ) :=
          intervalIntegral.integral_nonneg hr.1.le (fun x _ => gradSq_nn _)
        have := mul_nonneg (mul_nonneg two_pos.le hν.le) n
        have e : 2 * ν * (∫ τ in (0:ℝ)..r, gradSq (u τ)) - 2 * ν * (∫ τ in (0:ℝ)..s, gradSq (u τ))
            = 2 * ν * ∫ τ in s..r, gradSq (u τ) := by rw [← mul_sub, d]
        linarith
      have pw : total (u s) ^ (b - 1) ≤ total (u r) ^ (b - 1) :=
        Real.rpow_le_rpow_of_nonpos er le (by linarith)
      have S := slack_ge hν hu hD h0 b0 b1 rI
      exact mul_le_mul (mul_le_mul_of_nonneg_left pw (mul_nonneg two_pos.le hν.le)) S.1 S.2.1
        (mul_nonneg (mul_nonneg two_pos.le hν.le) (Real.rpow_nonneg er.le _)))
  rw [intervalIntegral.integral_const_mul] at h
  exact h

theorem budget_above (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (above : kap b * prodP ν ≤ total (u t) * gradSq (u t)) :
    ∫ r in s..t, sig b (qq u r)
      ≤ total (u s) ^ 2 / (2 * ν * (kap b * prodP ν))
        * (1 - kap b * prodP ν / (total (u s) * gradSq (u s))) := by
  have sI : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans htT⟩
  have tI : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst, htT⟩
  have es := energy_never_vanishes hν hu hD h0 s sI
  have et := energy_never_vanishes hν hu hD h0 t tI
  have Gs := grad_pos_along hν hu hD h0 sI
  have Gt := grad_pos_along hν hu hD h0 tI
  have KP : 0 < kap b * prodP ν := mul_pos (kap_pos b0 b1) (prodP_pos hν)
  have ex : ∀ x : ℝ, 0 < x → x ^ (1 + b) = x ^ b * x ∧ x ^ b = x ^ (b - 1) * x := by
    intro x x0
    constructor
    · have h := Real.rpow_add x0 b 1
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    · have h := Real.rpow_add x0 (b - 1) 1
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
  have neg : Psi b ν (u t) ≤ 0 := by
    unfold Psi
    rw [(ex _ et).1, sub_nonpos, div_le_div_iff₀ Gt KP, mul_assoc]
    exact mul_le_mul_of_nonneg_left above (Real.rpow_nonneg et.le _)
  have h := departure_budget hν hu hD h0 b0 b1 hs hst htT
  have E0 : 0 < total (u s) ^ (b - 1) := Real.rpow_pos_of_pos es _
  have r : -Psi b ν (u s) = 2 * ν * total (u s) ^ (b - 1) * (total (u s) ^ 2 / (2 * ν * (kap b * prodP ν))
      * (1 - kap b * prodP ν / (total (u s) * gradSq (u s)))) := by
    unfold Psi
    rw [(ex _ es).1, (ex _ es).2]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total (u s) ^ (b - 1) := ⟨_, rfl⟩
    rw [← hE]
    have := es.ne'
    have := Gs.ne'
    have := hν.ne'
    have := (kap_pos b0 b1).ne'
    have := (prodP_pos hν).ne'
    field_simp
    ring
  have k : 0 < 2 * ν * total (u s) ^ (b - 1) := mul_pos (mul_pos two_pos hν) E0
  refine le_of_mul_le_mul_left ?_ k
  rw [← r]
  linarith

def bs : ℝ := Real.sqrt 2 / 2

lemma bs_sq : bs ^ 2 = 1 / 2 := by
  unfold bs
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma bs_pos : 0 < bs := by
  unfold bs
  positivity

lemma bs_lt : bs < 1 := by
  have h := bs_sq
  nlinarith [bs_pos]

lemma kap_bs : kap bs = 1 := by
  have e : kap bs = 4 * bs ^ 2 * (1 - bs ^ 2) := by unfold kap; ring
  rw [e, bs_sq]
  norm_num

theorem excess_antitone (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) :
    AntitoneOn (fun s => total (u s) ^ (1 + bs) * (1 - prodP ν / (total (u s) * gradSq (u s)))) (Icc 0 T) := by
  have conv : ∀ x ∈ Icc (0:ℝ) T, total (u x) ^ (1 + bs) * (1 - prodP ν / (total (u x) * gradSq (u x)))
      = -(prodP ν) * Psi bs ν (u x) := by
    intro x hx
    have ex := energy_never_vanishes hν hu hD h0 x hx
    have Gx := grad_pos_along hν hu hD h0 hx
    have e1 : total (u x) ^ (1 + bs) = total (u x) ^ bs * total (u x) := by
      have h := Real.rpow_add ex bs 1
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    unfold Psi
    rw [kap_bs, one_mul, e1]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total (u x) ^ bs := ⟨_, rfl⟩
    rw [← hE]
    have := ex.ne'
    have := Gx.ne'
    have := (prodP_pos hν).ne'
    field_simp
    ring
  intro x hx y hy hxy
  have m := psi_monotone hν hu hD h0 hT bs_pos bs_lt hx hy hxy
  simp only
  rw [conv x hx, conv y hy, neg_mul, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left m (prodP_pos hν).le)

theorem grad_decay (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {b : ℝ} (b0 : 0 < b) (b1 : b < 1) (small : total u₀ * gradSq u₀ < kap b * prodP ν) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ gradSq u₀ * (total (u t) / total u₀) ^ b / (1 - total u₀ * gradSq u₀ / (kap b * prodP ν)) := by
  have zI : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have et := energy_never_vanishes hν hu hD h0 t ht
  have Gt := grad_pos_along hν hu hD h0 ht
  have G0 : 0 < gradSq u₀ := by
    have := grad_pos_along hν hu hD h0 zI
    rwa [hu.initial] at this
  have KP : 0 < kap b * prodP ν := mul_pos (kap_pos b0 b1) (prodP_pos hν)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - total u₀ * gradSq u₀ / (kap b * prodP ν) := ⟨_, rfl⟩
  have y0 : 0 < y := by
    rw [hy, sub_pos, div_lt_one KP]
    exact small
  have m := psi_monotone hν hu hD h0 hT b0 b1 zI ht ht.1
  have ex : total u₀ ^ (1 + b) = total u₀ ^ b * total u₀ := by
    have h := Real.rpow_add h0 b 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have z : Psi b ν (u 0) = total u₀ ^ b / gradSq u₀ * y := by
    rw [hu.initial, hy]
    unfold Psi
    rw [ex]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total u₀ ^ b := ⟨_, rfl⟩
    rw [← hE]
    have := G0.ne'
    have := (kap_pos b0 b1).ne'
    have := (prodP_pos hν).ne'
    field_simp
  have up : Psi b ν (u t) ≤ total (u t) ^ b / gradSq (u t) := by
    unfold Psi
    have : 0 ≤ total (u t) ^ (1 + b) / (kap b * prodP ν) := div_nonneg (Real.rpow_nonneg et.le _) KP.le
    linarith
  have key : total u₀ ^ b / gradSq u₀ * y ≤ total (u t) ^ b / gradSq (u t) := by
    rw [← z]
    exact le_trans m up
  have E0 : 0 < total u₀ ^ b := Real.rpow_pos_of_pos h0 _
  rw [← hy, Real.div_rpow et.le h0.le, le_div_iff₀ y0, mul_div_assoc', le_div_iff₀ E0]
  have k := mul_le_mul_of_nonneg_right key (mul_nonneg G0.le Gt.le)
  have l : total u₀ ^ b / gradSq u₀ * y * (gradSq u₀ * gradSq (u t)) = gradSq (u t) * y * total u₀ ^ b := by
    have := G0.ne'
    field_simp
  have r : total (u t) ^ b / gradSq (u t) * (gradSq u₀ * gradSq (u t)) = gradSq u₀ * total (u t) ^ b := by
    have := Gt.ne'
    field_simp
  rw [l, r] at k
  exact k

theorem energy_before_growth (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) {b : ℝ} (b0 : 0 < b) (b1 : b < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    total (u t) ^ (1 + b) ≤ total u₀ ^ (1 + b) * (1 - kap b * prodP ν / (total u₀ * gradSq u₀))
      + kap b * prodP ν * total (u t) ^ b / gradSq (u t) := by
  have zI : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have G0 : 0 < gradSq u₀ := by
    have := grad_pos_along hν hu hD h0 zI
    rwa [hu.initial] at this
  have Gt := grad_pos_along hν hu hD h0 ht
  have KP : 0 < kap b * prodP ν := mul_pos (kap_pos b0 b1) (prodP_pos hν)
  have m := psi_monotone hν hu hD h0 hT b0 b1 zI ht ht.1
  simp only at m
  rw [hu.initial] at m
  unfold Psi at m
  have ex : total u₀ ^ (1 + b) = total u₀ ^ b * total u₀ := by
    have h := Real.rpow_add h0 b 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have k := mul_le_mul_of_nonneg_left m KP.le
  have l : kap b * prodP ν * (total u₀ ^ b / gradSq u₀ - total u₀ ^ (1 + b) / (kap b * prodP ν))
      = -(total u₀ ^ (1 + b) * (1 - kap b * prodP ν / (total u₀ * gradSq u₀))) := by
    rw [ex]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total u₀ ^ b := ⟨_, rfl⟩
    rw [← hE]
    have := G0.ne'
    have := h0.ne'
    have := (kap_pos b0 b1).ne'
    have := (prodP_pos hν).ne'
    field_simp
    ring
  have r : kap b * prodP ν * (total (u t) ^ b / gradSq (u t) - total (u t) ^ (1 + b) / (kap b * prodP ν))
      = kap b * prodP ν * total (u t) ^ b / gradSq (u t) - total (u t) ^ (1 + b) := by
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = total (u t) ^ b := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = total (u t) ^ (1 + b) := ⟨_, rfl⟩
    rw [← hE, ← hF]
    have := Gt.ne'
    have := (kap_pos b0 b1).ne'
    have := (prodP_pos hν).ne'
    field_simp
  rw [l, r] at k
  linarith

theorem energy_before_breakdown {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal}
    {u : ℝ → Field} (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {b : ℝ} (b0 : 0 < b) (b1 : b < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < Tstar.toReal ∧ ∀ t : ℝ, t₀ ≤ t → t < Tstar.toReal →
      total (u t) ^ (1 + b)
        ≤ total u₀ ^ (1 + b) * (1 - kap b * prodP 1 / (total u₀ * gradSq u₀)) + ε := by
  have KP : 0 < kap b * prodP 1 := mul_pos (kap_pos b0 b1) (prodP_pos one_pos)
  have E0 : 0 < total u₀ ^ b := Real.rpow_pos_of_pos h0 _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = kap b * prodP 1 * total u₀ ^ b / ε := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact div_pos (mul_pos KP E0) hε
  obtain ⟨t₀, a, c, d⟩ := lifespan_grad_top hD h0 hmax htop M
  refine ⟨t₀, a, c, fun t ht htT => ?_⟩
  have t0 : 0 ≤ t := a.trans ht
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 htT)
  have tI : t ∈ Icc (0:ℝ) t := ⟨t0, le_rfl⟩
  have h := energy_before_growth one_pos hu hD h0 t0 b0 b1 tI
  have et := energy_never_vanishes one_pos hu hD h0 t tI
  have Gt := grad_pos_along one_pos hu hD h0 tI
  have le : total (u t) ^ b ≤ total u₀ ^ b :=
    Real.rpow_le_rpow et.le (total_le one_pos hu hD tI) b0.le
  have small : kap b * prodP 1 * total (u t) ^ b / gradSq (u t) ≤ ε := by
    rw [div_le_iff₀ Gt]
    have g := d t ht htT
    have s1 : kap b * prodP 1 * total (u t) ^ b ≤ kap b * prodP 1 * total u₀ ^ b :=
      mul_le_mul_of_nonneg_left le KP.le
    have s2 : kap b * prodP 1 * total u₀ ^ b = ε * M := by
      rw [hM]
      have := hε.ne'
      field_simp
    have s3 : ε * M ≤ ε * gradSq (u t) := mul_le_mul_of_nonneg_left g.le hε.le
    linarith
  linarith

def Fq (q : ℝ) : ℝ := 16 * q * (q - 1) ^ 2 / (q + 1) ^ 4

def del (q : ℝ) : ℝ := (q ^ 2 - 6 * q + 1) / (q + 1) ^ 2

def qinv (d : ℝ) : ℝ := (3 + d + Real.sqrt (8 * (1 + d))) / (1 - d)

theorem F_add_del_sq {q : ℝ} (hq : q + 1 ≠ 0) : Fq q + del q ^ 2 = 1 := by
  unfold Fq del
  field_simp
  ring

lemma qinv_between {q r : ℝ} (hq : 1 < q) (r0 : 0 ≤ r) (r1 : r < 1) (lo : -r < del q) (hi : del q < r) :
    qinv (-r) < q ∧ q < qinv r := by
  have d2 : 0 < (q + 1) ^ 2 := by positivity
  have fac : ∀ d : ℝ, -1 ≤ d → d < 1 →
      (q - qinv d) * (q - (3 + d - Real.sqrt (8 * (1 + d))) / (1 - d)) * (1 - d)
        = (q + 1) ^ 2 * (del q - d) := by
    intro d d0 d1
    have s := Real.sq_sqrt (show 0 ≤ 8 * (1 + d) by linarith)
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt (8 * (1 + d)) := ⟨_, rfl⟩
    rw [← hw] at s
    unfold qinv del
    rw [← hw]
    have h1 : 1 - d ≠ 0 := (show (0:ℝ) < 1 - d by linarith).ne'
    have h2 : q + 1 ≠ 0 := (show (0:ℝ) < q + 1 by linarith).ne'
    field_simp
    linear_combination (-1 : ℝ) * s
  have low : ∀ d : ℝ, -1 ≤ d → d < 1 → (3 + d - Real.sqrt (8 * (1 + d))) / (1 - d) ≤ 1 := by
    intro d d0 d1
    rw [div_le_one (by linarith)]
    have s := Real.sq_sqrt (show 0 ≤ 8 * (1 + d) by linarith)
    have n := Real.sqrt_nonneg (8 * (1 + d))
    nlinarith
  constructor
  · have f := fac (-r) (by linarith) (by linarith)
    have l := low (-r) (by linarith) (by linarith)
    have pos : 0 < (q + 1) ^ 2 * (del q - -r) := mul_pos d2 (by linarith)
    rw [← f] at pos
    have a : 0 < q - (3 + -r - Real.sqrt (8 * (1 + -r))) / (1 - -r) := by linarith
    have b := pos_of_mul_pos_left pos (show (0:ℝ) ≤ 1 - -r by linarith)
    have := pos_of_mul_pos_left b a.le
    linarith
  · have f := fac r (by linarith) r1
    have l := low r (by linarith) r1
    have neg : (q + 1) ^ 2 * (del q - r) < 0 := mul_neg_of_pos_of_neg d2 (by linarith)
    rw [← f] at neg
    have a : 0 < q - (3 + r - Real.sqrt (8 * (1 + r))) / (1 - r) := by linarith
    by_contra h
    have h' := not_lt.1 h
    have : 0 ≤ (q - qinv r) * (q - (3 + r - Real.sqrt (8 * (1 + r))) / (1 - r)) * (1 - r) :=
      mul_nonneg (mul_nonneg (by linarith) a.le) (by linarith)
    linarith

theorem corridor {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * (total f * lapSq f + gradSq f ^ 2) < total f * stretching f) :
    let r := Real.sqrt (1 - prodP ν / (total f * gradSq f))
    |del (shellRatio f)| < r ∧ qinv (-r) < shellRatio f ∧ shellRatio f < qinv r := by
  intro r
  have G0 : 0 < gradSq f := lt_of_lt_of_le (mul_pos (by positivity) he) (total_le_grad c.h2 c.mean)
  have H0 : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) G0) (grad_le_lap c.h2)
  have S0 : 0 < stretching f :=
    pos_of_mul_pos_right ((mul_pos hν (add_pos (mul_pos he H0) (pow_pos G0 2))).trans hg) he.le
  have q1 : 1 < shellRatio f := by
    have D0 : 0 < D f := by
      rcases eq_or_lt_of_le (D_nn c) with h | h
      · exact absurd (field_single_shell c he.ne' h.symm) S0.ne'
      exact h
    have Ddef : D f = total f * lapSq f - gradSq f ^ 2 := rfl
    unfold shellRatio
    rw [lt_div_iff₀ (pow_pos G0 2)]
    linarith
  obtain ⟨first, big⟩ := product_growth_needs c he hν hg
  obtain ⟨q, hq⟩ : ∃ q, q = shellRatio f := ⟨_, rfl⟩
  rw [← hq] at q1 first ⊢
  have eG : 0 < total f * gradSq f := mul_pos he G0
  have P0 := prodP_pos hν
  have qm : 0 < q - 1 := by linarith
  have F0 : 0 < Fq q := by
    unfold Fq
    have : 0 < (q - 1) ^ 2 := pow_pos qm 2
    have q0 : 0 < q := by linarith
    positivity
  have PF : prodP ν < Fq q * (total f * gradSq f) := by
    have e : prodP ν = Fq q * (9 * π ^ 2 * ν ^ 4 * ((q + 1) ^ 4 / (q * (q - 1) ^ 2))) := by
      unfold prodP Fq
      have h1 : q ≠ 0 := (show (0:ℝ) < q by linarith).ne'
      have h2 : q - 1 ≠ 0 := qm.ne'
      have h3 : q + 1 ≠ 0 := (show (0:ℝ) < q + 1 by linarith).ne'
      field_simp
      ring
    rw [e]
    exact mul_lt_mul_of_pos_left first F0
  have ratio : prodP ν / (total f * gradSq f) < Fq q := (div_lt_iff₀ eG).2 PF
  have sum := F_add_del_sq (q := q) (show (0:ℝ) < q + 1 by linarith).ne'
  have d2 : del q ^ 2 < 1 - prodP ν / (total f * gradSq f) := by linarith
  have inner : 0 ≤ 1 - prodP ν / (total f * gradSq f) := (lt_of_le_of_lt (sq_nonneg _) d2).le
  have rsq : r ^ 2 = 1 - prodP ν / (total f * gradSq f) := Real.sq_sqrt inner
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r1 : r < 1 := by
    have : 0 < prodP ν / (total f * gradSq f) := div_pos P0 eG
    nlinarith
  have ab : |del q| < r := abs_lt_of_sq_lt_sq (by rw [rsq]; exact d2) r0
  obtain ⟨lo, hi⟩ := abs_lt.1 ab
  exact ⟨ab, qinv_between q1 r0 r1 lo hi⟩

end Jacobs.Geometry.Envelope
