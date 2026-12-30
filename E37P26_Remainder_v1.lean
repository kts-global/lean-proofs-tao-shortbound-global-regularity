import E37P26_Agmon_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology InnerProductSpace

namespace Jacobs.Geometry.Agmon

theorem scale_rate_exact {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u)
    (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) (he : 0 < total (u t)) :
    deriv (fun s => gradSq (u s) / total (u s)) t
      = stretching (u t) ^ 2 / (2 * ν * D (u t))
        - (total (u t) * stretching (u t) - 2 * ν * D (u t)) ^ 2 / (2 * ν * D (u t) * total (u t) ^ 2) := by
  have c := cls_along hν hu hD (Ioo_subset_Icc_self ht)
  rw [(scale_deriv hν hu hD ht he).deriv]
  have en := he.ne'
  have vn := hν.ne'
  by_cases h : D (u t) = 0
  · rw [h, field_single_shell c en h]
    simp
  field_simp
  ring

noncomputable def chi (f : Field) (c : Cls f) : ℝ := ‖Wf f c‖ ^ 2 / ‖fB f c.h2‖ ^ 2

noncomputable def shellRatio (f : Field) : ℝ := total f * lapSq f / gradSq f ^ 2

lemma growth_core {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * lapSq f < stretching f) :
    0 < gradSq f ∧ 0 < lapSq f ∧ 0 < D f ∧ 1 < shellRatio f ∧
      ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1)) < (1 - chi f c) * ‖fB f c.h2‖ ^ 2 := by
  have G0 : 0 < gradSq f := lt_of_lt_of_le (mul_pos (by positivity) he) (total_le_grad c.h2 c.mean)
  have H0 : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) G0) (grad_le_lap c.h2)
  have S0 : 0 < stretching f := lt_trans (mul_pos hν H0) hg
  have D0 : 0 < D f := by
    rcases eq_or_lt_of_le (D_nn c) with h | h
    · exact absurd (field_single_shell c he.ne' h.symm) S0.ne'
    exact h
  have Ddef : D f = total f * lapSq f - gradSq f ^ 2 := rfl
  have G2 : 0 < gradSq f ^ 2 := pow_pos G0 2
  have q1 : 1 < shellRatio f := by
    unfold shellRatio
    rw [lt_div_iff₀ G2]
    linarith
  have Bn : ‖fB f c.h2‖ ^ 2 ≠ 0 := by
    intro h
    have s := stretch_sq_le_H c
    rw [h, mul_zero] at s
    have := pow_pos S0 2
    linarith
  have v := field_residual_variance c he.ne'
  have split : (1 - chi f c) * ‖fB f c.h2‖ ^ 2 = total f * stretching f ^ 2 / D f := by
    unfold chi
    rw [sub_mul, one_mul, div_mul_cancel₀ _ Bn, eq_div_iff D0.ne']
    linarith
  have qq : shellRatio f / (shellRatio f - 1) = total f * lapSq f / D f := by
    unfold shellRatio
    have a := G2.ne'
    have b : total f * lapSq f - gradSq f ^ 2 ≠ 0 := by rw [← Ddef]; exact D0.ne'
    rw [Ddef]
    field_simp
  refine ⟨G0, H0, D0, q1, ?_⟩
  rw [split, qq]
  have s2 : (ν * lapSq f) ^ 2 < stretching f ^ 2 :=
    pow_lt_pow_left₀ hg (mul_nonneg hν.le H0.le) (by norm_num)
  have m := mul_lt_mul_of_pos_left s2 (div_pos he D0)
  have l : ν ^ 2 * lapSq f * (total f * lapSq f / D f) = total f / D f * (ν * lapSq f) ^ 2 := by ring
  have r : total f * stretching f ^ 2 / D f = total f / D f * stretching f ^ 2 := by ring
  rw [l, r]
  exact m

theorem growth_two_thirds {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * lapSq f < stretching f) :
    ν ^ 2 < (1 - chi f c) * (2 / 3 * cDir) * (1 - 1 / shellRatio f) * gradSq f := by
  obtain ⟨G0, H0, D0, q1, core⟩ := growth_core c he hν hg
  have perp := (nonlin_sq_le_perp c.h2 c.mean c.div).2
  have B : ‖fB f c.h2‖ ^ 2 ≤ 2 / 3 * cDir * lapSq f * gradSq f := (norm_fB_le f c.h2).trans perp
  have q0 : 0 < shellRatio f := lt_trans one_pos q1
  have qm : 0 < shellRatio f - 1 := by linarith
  have nn : 0 ≤ 1 - chi f c := by
    by_contra h
    have : (1 - chi f c) * ‖fB f c.h2‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h)) (sq_nonneg _)
    have : 0 < ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1)) :=
      mul_pos (mul_pos (pow_pos hν 2) H0) (div_pos q0 qm)
    linarith
  have h := lt_of_lt_of_le core (mul_le_mul_of_nonneg_left B nn)
  have k : 0 < lapSq f * (shellRatio f / (shellRatio f - 1)) := mul_pos H0 (div_pos q0 qm)
  refine lt_of_mul_lt_mul_right ?_ k.le
  have l : ν ^ 2 * (lapSq f * (shellRatio f / (shellRatio f - 1)))
      = ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1)) := by ring
  have r : (1 - chi f c) * (2 / 3 * cDir) * (1 - 1 / shellRatio f) * gradSq f
        * (lapSq f * (shellRatio f / (shellRatio f - 1)))
      = (1 - chi f c) * (2 / 3 * cDir * lapSq f * gradSq f) := by
    have a := q0.ne'
    have b := qm.ne'
    field_simp
  rw [l, r]
  exact h

lemma cube_ratio {q : ℝ} (hq : 1 < q) : 27 / 4 ≤ q ^ 3 / (q - 1) ^ 2 := by
  have h : 0 < (q - 1) ^ 2 := pow_pos (by linarith) 2
  rw [le_div_iff₀ h]
  have := mul_nonneg (sq_nonneg (q - 3)) (show (0:ℝ) ≤ 4 * q - 3 by linarith)
  nlinarith

theorem growth_product {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * lapSq f < stretching f) :
    4 * π ^ 2 * ν ^ 4 * (shellRatio f ^ 3 / (shellRatio f - 1) ^ 2)
        < (1 - chi f c) ^ 2 * (total f * gradSq f) ∧
      27 * π ^ 2 * ν ^ 4 < (1 - chi f c) ^ 2 * (total f * gradSq f) := by
  obtain ⟨G0, H0, D0, q1, core⟩ := growth_core c he hν hg
  have q0 : 0 < shellRatio f := lt_trans one_pos q1
  have qm : 0 < shellRatio f - 1 := by linarith
  have lhs0 : 0 < ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1)) :=
    mul_pos (mul_pos (pow_pos hν 2) H0) (div_pos q0 qm)
  have s1 := pow_lt_pow_left₀ core lhs0.le (two_ne_zero)
  have B := fB_sq_le c.h2 c.mean
  have B2 : (‖fB f c.h2‖ ^ 2) ^ 2 ≤ gradSq f ^ 3 * lapSq f / (4 * π ^ 2) := by
    refine (pow_le_pow_left₀ (sq_nonneg _) B 2).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg G0.le H0.le)]
    ring
  have s2 : (ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1))) ^ 2
      < (1 - chi f c) ^ 2 * (gradSq f ^ 3 * lapSq f / (4 * π ^ 2)) := by
    refine lt_of_lt_of_le s1 ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left B2 (sq_nonneg _)
  have Hq : lapSq f = shellRatio f * gradSq f ^ 2 / total f := by
    unfold shellRatio
    have a := G0.ne'
    have b := he.ne'
    field_simp
  have first : 4 * π ^ 2 * ν ^ 4 * (shellRatio f ^ 3 / (shellRatio f - 1) ^ 2)
      < (1 - chi f c) ^ 2 * (total f * gradSq f) := by
    have k : 0 < lapSq f * gradSq f ^ 2 / (4 * π ^ 2 * total f) :=
      div_pos (mul_pos H0 (pow_pos G0 2)) (mul_pos (by positivity) he)
    refine lt_of_mul_lt_mul_right ?_ k.le
    have l : 4 * π ^ 2 * ν ^ 4 * (shellRatio f ^ 3 / (shellRatio f - 1) ^ 2)
          * (lapSq f * gradSq f ^ 2 / (4 * π ^ 2 * total f))
        = (ν ^ 2 * lapSq f * (shellRatio f / (shellRatio f - 1))) ^ 2 := by
      obtain ⟨q, hq⟩ : ∃ q, q = shellRatio f := ⟨_, rfl⟩
      rw [← hq] at Hq qm ⊢
      have a := G0.ne'
      have b := he.ne'
      have d := qm.ne'
      have p : π ≠ 0 := Real.pi_ne_zero
      rw [Hq]
      field_simp
    have r : (1 - chi f c) ^ 2 * (total f * gradSq f) * (lapSq f * gradSq f ^ 2 / (4 * π ^ 2 * total f))
        = (1 - chi f c) ^ 2 * (gradSq f ^ 3 * lapSq f / (4 * π ^ 2)) := by
      have b := he.ne'
      have p : π ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [l, r]
    exact s2
  refine ⟨first, lt_of_le_of_lt ?_ first⟩
  have h := mul_le_mul_of_nonneg_left (cube_ratio q1)
    (show (0:ℝ) ≤ 4 * π ^ 2 * ν ^ 4 by positivity)
  refine le_trans (le_of_eq ?_) h
  ring

section Path

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem path_length {v v' w : ℝ → F} {L : ℝ → ℝ} {a b Q : ℝ} (hab : a ≤ b)
    (hv : ∀ t, t ∈ Icc a b → HasDerivAt v (v' t) t) (hc : Continuous v') (unit : ∀ t, ‖v t‖ = 1)
    (hLv : ∀ t ∈ Icc a b, L t = ⟪v t, w t⟫_ℝ)
    (hL : ∀ t ∈ Icc a b, HasDerivAt L (2 * ⟪w t, v' t⟫_ℝ) t)
    (pos : ∀ t ∈ Icc a b, 0 < L t) (hq : ∀ t ∈ Icc a b, ‖w t‖ ^ 2 ≤ Q * L t ^ 2) :
    |Real.log (L b) - Real.log (L a)| ≤ 2 * Real.sqrt (Q - 1) * ∫ t in a..b, ‖v' t‖ := by
  have rate : ∀ t ∈ Icc a b, |2 * ⟪w t, v' t⟫_ℝ / L t| ≤ 2 * Real.sqrt (Q - 1) * ‖v' t‖ := by
    intro t ht
    have l0 := pos t ht
    have orth : ⟪v t, v' t⟫_ℝ = 0 := by
      have d := (hv t ht).norm_sq
      have e : (fun s => ‖v s‖ ^ 2) = fun _ => (1:ℝ) := by
        funext s; rw [unit s]; norm_num
      rw [e] at d
      have := d.unique (hasDerivAt_const t (1:ℝ))
      linarith
    have sub : ⟪w t, v' t⟫_ℝ = ⟪w t - L t • v t, v' t⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, orth, mul_zero, sub_zero]
    have nsq : ‖w t - L t • v t‖ ^ 2 = ‖w t‖ ^ 2 - L t ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, unit t, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_comm, ← hLv t ht]
      ring
    have le2 : ‖w t - L t • v t‖ ^ 2 ≤ (Q - 1) * L t ^ 2 := by
      rw [nsq]
      have := hq t ht
      linarith
    have q1 : 0 ≤ Q - 1 := by
      have := le_trans (sq_nonneg _) le2
      have l2 := pow_pos l0 2
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) l2
      linarith
    have le1 : ‖w t - L t • v t‖ ≤ Real.sqrt (Q - 1) * L t := by
      have s : ‖w t - L t • v t‖ ^ 2 ≤ (Real.sqrt (Q - 1) * L t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt q1]; exact le2
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq s (mul_nonneg (Real.sqrt_nonneg _) l0.le))
    have cs : |⟪w t, v' t⟫_ℝ| ≤ Real.sqrt (Q - 1) * L t * ‖v' t‖ := by
      rw [sub]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right le1 (norm_nonneg _))
    rw [abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_pos l0, div_le_iff₀ l0]
    nlinarith
  have len : ∀ x : ℝ, HasDerivAt (fun s => 2 * Real.sqrt (Q - 1) * ∫ t in a..s, ‖v' t‖)
      (2 * Real.sqrt (Q - 1) * ‖v' x‖) x :=
    fun x => ((hc.norm.integral_hasStrictDerivAt a x).hasDerivAt).const_mul _
  have dlog : ∀ t ∈ Icc a b, HasDerivAt (fun s => Real.log (L s)) (2 * ⟪w t, v' t⟫_ℝ / L t) t :=
    fun t ht => (hL t ht).log (pos t ht).ne'
  have lc : ContinuousOn (fun s => Real.log (L s)) (Icc a b) :=
    fun t ht => (dlog t ht).continuousAt.continuousWithinAt
  have Bc : ContinuousOn (fun s => 2 * Real.sqrt (Q - 1) * ∫ t in a..s, ‖v' t‖) (Icc a b) :=
    fun t _ => (len t).continuousAt.continuousWithinAt
  have side : ∀ σ : ℝ, |σ| = 1 → σ * (Real.log (L b) - Real.log (L a))
      ≤ 2 * Real.sqrt (Q - 1) * ∫ t in a..b, ‖v' t‖ := by
    intro σ hσ
    have h := image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => σ * (Real.log (L s) - Real.log (L a)))
      (f' := fun s => σ * (2 * ⟪w s, v' s⟫_ℝ / L s)) (a := a) (b := b)
      (continuousOn_const.mul (lc.sub continuousOn_const))
      (fun x hx => (((dlog x (Ico_subset_Icc_self hx)).sub_const _).const_mul σ).hasDerivWithinAt)
      (B := fun s => 2 * Real.sqrt (Q - 1) * ∫ t in a..s, ‖v' t‖)
      (B' := fun s => 2 * Real.sqrt (Q - 1) * ‖v' s‖)
      (by simp) Bc (fun x _ => (len x).hasDerivWithinAt)
      (fun x hx => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul]
        exact rate x (Ico_subset_Icc_self hx))
    exact h ⟨hab, le_rfl⟩
  rw [abs_le]
  have p := side 1 (by simp)
  have m := side (-1) (by simp)
  constructor <;> linarith

theorem path_unbounded {v v' w : ℝ → F} {L : ℝ → ℝ} {a T Q : ℝ}
    (hv : ∀ t, t ∈ Ico a T → HasDerivAt v (v' t) t) (hc : Continuous v') (unit : ∀ t, ‖v t‖ = 1)
    (hLv : ∀ t ∈ Ico a T, L t = ⟪v t, w t⟫_ℝ)
    (hL : ∀ t ∈ Ico a T, HasDerivAt L (2 * ⟪w t, v' t⟫_ℝ) t)
    (pos : ∀ t ∈ Ico a T, 0 < L t) (hq : ∀ t ∈ Ico a T, ‖w t‖ ^ 2 ≤ Q * L t ^ 2) (Q1 : 1 < Q)
    (unb : ∀ K : ℝ, ∃ b ∈ Ico a T, K < L b) (M : ℝ) : ∃ b ∈ Ico a T, M < ∫ t in a..b, ‖v' t‖ := by
  have s0 : 0 < 2 * Real.sqrt (Q - 1) := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  obtain ⟨b, hb, big⟩ := unb (Real.exp (Real.log (L a) + 2 * Real.sqrt (Q - 1) * M))
  refine ⟨b, hb, ?_⟩
  have sub : Icc a b ⊆ Ico a T := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
  have h := path_length hb.1 (fun t ht => hv t (sub ht)) hc unit (fun t ht => hLv t (sub ht))
    (fun t ht => hL t (sub ht)) (fun t ht => pos t (sub ht)) (fun t ht => hq t (sub ht))
  have lg := Real.log_lt_log (Real.exp_pos _) big
  rw [Real.log_exp] at lg
  have h2 := (le_abs_self _).trans h
  refine lt_of_mul_lt_mul_left ?_ s0.le
  linarith

theorem path_JG020A {v v' w : ℝ → F} {a b T q : ℝ} (hab : a ≤ b) (hbT : b < T) (q1 : 1 < q)
    (hv : ∀ t, t ∈ Icc a b → HasDerivAt v (v' t) t) (hc : Continuous v') (unit : ∀ t, ‖v t‖ = 1)
    (hLv : ∀ t ∈ Icc a b, 1 / (4 * (T - t)) = ⟪v t, w t⟫_ℝ)
    (hL : ∀ t ∈ Icc a b, HasDerivAt (fun s => 1 / (4 * (T - s))) (2 * ⟪w t, v' t⟫_ℝ) t)
    (hq : ∀ t ∈ Icc a b, ‖w t‖ ^ 2 = q * (1 / (4 * (T - t))) ^ 2) :
    Real.log ((T - a) / (T - b)) / (2 * Real.sqrt (q - 1)) ≤ ∫ t in a..b, ‖v' t‖ := by
  have s0 : 0 < 2 * Real.sqrt (q - 1) := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have pos : ∀ t ∈ Icc a b, 0 < 1 / (4 * (T - t)) := fun t ht => by
    have : 0 < T - t := by linarith [ht.2]
    positivity
  have h := path_length (L := fun t => 1 / (4 * (T - t))) hab hv hc unit hLv hL pos (fun t ht => (hq t ht).le)
  have A : 0 < T - a := by linarith
  have B : 0 < T - b := by linarith
  have e : Real.log (1 / (4 * (T - b))) - Real.log (1 / (4 * (T - a))) = Real.log ((T - a) / (T - b)) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) B.ne',
      Real.log_mul (by norm_num) A.ne', Real.log_div A.ne' B.ne']
    ring
  rw [e] at h
  rw [div_le_iff₀ s0, mul_comm]
  exact (le_abs_self _).trans h

end Path

end Jacobs.Geometry.Agmon

#print axioms Jacobs.Geometry.Agmon.scale_rate_exact
#print axioms Jacobs.Geometry.Agmon.growth_two_thirds
#print axioms Jacobs.Geometry.Agmon.growth_product
#print axioms Jacobs.Geometry.Agmon.path_length
#print axioms Jacobs.Geometry.Agmon.path_unbounded
#print axioms Jacobs.Geometry.Agmon.path_JG020A
