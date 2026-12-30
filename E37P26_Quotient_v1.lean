import E37P26_Equivalence_v1
import E37P26_Remainder_v1
import E37P20_Region_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology InnerProductSpace

namespace Jacobs.Geometry.Agmon

lemma eng_total {f : Field} (h0 : f 0 = 0) : E37P20.eng f = total f := by
  have e : noMean f = f := by
    funext k a
    unfold noMean
    split_ifs with hk
    · rw [hk, h0]; rfl
    · rfl
  unfold E37P20.eng total
  rw [e]

theorem grad_growth_needs {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * lapSq f < stretching f) :
    9 * π ^ 2 * ν ^ 4 * (shellRatio f ^ 3 / (shellRatio f - 1) ^ 2) < total f * gradSq f := by
  obtain ⟨G0, H0, D0, q1, _⟩ := growth_core c he hν hg
  have h := (E37P20.field_any_mean c.h3 c.div c.real).1
  rw [eng_total c.mean] at h
  have S4 : (ν * lapSq f) ^ 4 < stretching f ^ 4 :=
    pow_lt_pow_left₀ hg (mul_nonneg hν.le H0.le) (by norm_num)
  have k : 0 < 9 * π ^ 2 * total f ^ 2 := mul_pos (by positivity) (pow_pos he 2)
  have h2 := lt_of_lt_of_le (mul_lt_mul_of_pos_left S4 k) h
  obtain ⟨q, hq⟩ : ∃ q, q = shellRatio f := ⟨_, rfl⟩
  rw [← hq] at q1 ⊢
  have H : lapSq f = q * gradSq f ^ 2 / total f := by
    rw [hq]; unfold shellRatio
    have a := G0.ne'
    have b := he.ne'
    field_simp
  have qm : 0 < q - 1 := by linarith
  have qm2 : 0 < (q - 1) ^ 2 := pow_pos qm 2
  rw [← mul_div_assoc, div_lt_iff₀ qm2]
  have P : 0 < q ^ 3 * gradSq f ^ 6 / total f := div_pos (mul_pos (pow_pos (by linarith) 3) (pow_pos G0 6)) he
  have m : 0 < gradSq f ^ 6 / total f := div_pos (pow_pos G0 6) he
  refine lt_of_mul_lt_mul_right ?_ m.le
  have l : 9 * π ^ 2 * ν ^ 4 * q ^ 3 * (gradSq f ^ 6 / total f)
      = 9 * π ^ 2 * total f ^ 2 * (ν * lapSq f) ^ 4 / lapSq f := by
    have b := he.ne'
    have a := G0.ne'
    have d : q ≠ 0 := by linarith
    rw [H]
    field_simp
  have r : total f * gradSq f * (q - 1) ^ 2 * (gradSq f ^ 6 / total f)
      = gradSq f ^ 3 * lapSq f * (total f * lapSq f - gradSq f ^ 2) ^ 2 / lapSq f := by
    have e : total f * lapSq f - gradSq f ^ 2 = (q - 1) * gradSq f ^ 2 := by
      rw [H]
      have b := he.ne'
      field_simp
    rw [e]
    have b := he.ne'
    have hl := H0.ne'
    field_simp
  rw [l, r]
  exact div_lt_div_of_pos_right h2 H0

lemma sixteen_le {q : ℝ} (hq : 1 < q) : 16 ≤ (q + 1) ^ 4 / (q * (q - 1) ^ 2) := by
  have d : 0 < q * (q - 1) ^ 2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
  rw [le_div_iff₀ d]
  have e : (q + 1) ^ 4 - 16 * (q * (q - 1) ^ 2) = (q ^ 2 - 6 * q + 1) ^ 2 := by ring
  linarith [sq_nonneg (q ^ 2 - 6 * q + 1)]

theorem product_growth_needs {f : Field} (c : Cls f) (he : 0 < total f) {ν : ℝ} (hν : 0 < ν)
    (hg : ν * (total f * lapSq f + gradSq f ^ 2) < total f * stretching f) :
    9 * π ^ 2 * ν ^ 4 * ((shellRatio f + 1) ^ 4 / (shellRatio f * (shellRatio f - 1) ^ 2))
        < total f * gradSq f ∧ 144 * π ^ 2 * ν ^ 4 < total f * gradSq f := by
  have G0 : 0 < gradSq f := lt_of_lt_of_le (mul_pos (by positivity) he) (total_le_grad c.h2 c.mean)
  have H0 : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) G0) (grad_le_lap c.h2)
  have R0 : 0 < ν * (total f * lapSq f + gradSq f ^ 2) :=
    mul_pos hν (add_pos (mul_pos he H0) (pow_pos G0 2))
  have S0 : 0 < stretching f := pos_of_mul_pos_right (R0.trans hg) he.le
  have D0 : 0 < D f := by
    rcases eq_or_lt_of_le (D_nn c) with h | h
    · exact absurd (field_single_shell c he.ne' h.symm) S0.ne'
    exact h
  have Ddef : D f = total f * lapSq f - gradSq f ^ 2 := rfl
  have q1 : 1 < shellRatio f := by
    unfold shellRatio
    rw [lt_div_iff₀ (pow_pos G0 2)]
    linarith
  have h := (E37P20.field_any_mean c.h3 c.div c.real).1
  rw [eng_total c.mean] at h
  obtain ⟨q, hq⟩ : ∃ q, q = shellRatio f := ⟨_, rfl⟩
  rw [← hq] at q1 ⊢
  have H : lapSq f = q * gradSq f ^ 2 / total f := by
    rw [hq]; unfold shellRatio
    have a := G0.ne'
    have b := he.ne'
    field_simp
  have qm : 0 < q - 1 := by linarith
  have q0 : 0 < q := by linarith
  have d : 0 < q * (q - 1) ^ 2 := mul_pos q0 (pow_pos qm 2)
  have first : 9 * π ^ 2 * ν ^ 4 * ((q + 1) ^ 4 / (q * (q - 1) ^ 2)) < total f * gradSq f := by
    rw [← mul_div_assoc, div_lt_iff₀ d]
    have P4 := pow_lt_pow_left₀ hg R0.le (show (4:ℕ) ≠ 0 by norm_num)
    have k : 0 < 9 * π ^ 2 := by positivity
    have h2 : 9 * π ^ 2 * (ν * (total f * lapSq f + gradSq f ^ 2)) ^ 4
        < total f ^ 2 * (gradSq f ^ 3 * lapSq f * (total f * lapSq f - gradSq f ^ 2) ^ 2) := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left P4 k) ?_
      have := mul_le_mul_of_nonneg_left h (sq_nonneg (total f))
      refine le_trans (le_of_eq ?_) this
      ring
    have m : 0 < gradSq f ^ 8 := pow_pos G0 8
    refine lt_of_mul_lt_mul_right ?_ m.le
    have e1 : total f * lapSq f + gradSq f ^ 2 = (q + 1) * gradSq f ^ 2 := by
      rw [H]
      have b := he.ne'
      field_simp
    have e2 : total f * lapSq f - gradSq f ^ 2 = (q - 1) * gradSq f ^ 2 := by
      rw [H]
      have b := he.ne'
      field_simp
    have l : 9 * π ^ 2 * ν ^ 4 * (q + 1) ^ 4 * gradSq f ^ 8
        = 9 * π ^ 2 * (ν * (total f * lapSq f + gradSq f ^ 2)) ^ 4 := by
      rw [e1]; ring
    have r : total f * gradSq f * (q * (q - 1) ^ 2) * gradSq f ^ 8
        = total f ^ 2 * (gradSq f ^ 3 * lapSq f * (total f * lapSq f - gradSq f ^ 2) ^ 2) := by
      rw [e2, H]
      have b := he.ne'
      field_simp
    rw [l, r]
    exact h2
  refine ⟨first, lt_of_le_of_lt ?_ first⟩
  have h16 := mul_le_mul_of_nonneg_left (sixteen_le q1) (show (0:ℝ) ≤ 9 * π ^ 2 * ν ^ 4 by positivity)
  refine le_trans (le_of_eq ?_) h16
  ring

noncomputable def Acc (M e ν : ℝ) : ℝ := e / (2 * ν) + (M + 27 / (64 * π ^ 2 * ν ^ 3) * (M ^ 2 * (e / (2 * ν)))) / ν

noncomputable def Cnd (M e ν : ℝ) : ℝ := Real.exp (Acc M e ν / (8 * π * ν)) * (Acc M e ν / (4 * π))

lemma Acc_nn {M e ν : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (hν : 0 < ν) : 0 ≤ Acc M e ν := by
  unfold Acc; positivity

lemma Cnd_nn {M e ν : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (hν : 0 < ν) : 0 ≤ Cnd M e ν := by
  unfold Cnd
  have := Acc_nn hM he hν
  positivity

lemma Cnd_mono {M M' e e' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M') (he : 0 ≤ e) (hee : e ≤ e') :
    Cnd M e 1 ≤ Cnd M' e' 1 := by
  have hM' : 0 ≤ M' := hM.trans hMM
  have he' : 0 ≤ e' := he.trans hee
  have A : Acc M e 1 ≤ Acc M' e' 1 := by unfold Acc; gcongr
  have A0 := Acc_nn hM he (ν := 1) one_pos
  unfold Cnd
  refine mul_le_mul (Real.exp_le_exp.2 (div_le_div_of_nonneg_right A (by positivity)))
    (div_le_div_of_nonneg_right A (by positivity)) (div_nonneg A0 (by positivity)) (Real.exp_nonneg _)

section Solution

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma sq_div_le {f : Field} (c : Cls f) (he : 0 < total f) :
    stretching f ^ 2 / D f ≤ gradSq f / total f * (Real.sqrt (gradSq f * lapSq f) / (2 * π)) := by
  have w := (wN_le c).trans (fB_sq_le c.h2 c.mean)
  unfold wN at w
  have e : gradSq f / total f * (Real.sqrt (gradSq f * lapSq f) / (2 * π))
      = (gradSq f * Real.sqrt (gradSq f * lapSq f) / (2 * π)) / total f := by ring
  rw [e, le_div_iff₀ he, mul_comm]
  exact w

lemma rate_cont (hu : MildSolution 2 ν T u₀ u) :
    ContinuousOn (fun s => Real.sqrt (gradSq (u s) * lapSq (u s))) (Icc 0 T) :=
  ((gradSq_cont hu).mul (lapSq_cont hu)).sqrt

lemma int_rate (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) :
    ∫ s in (0:ℝ)..T, Real.sqrt (gradSq (u s) * lapSq (u s)) ≤ Acc M (total u₀) ν / 2 := by
  obtain ⟨iH, _, _⟩ := gradient_balance hT hν hu hD.div hD.real
  have iG := (gradSq_cont hu).intervalIntegrable_of_Icc (μ := volume) hT
  have ik := (rate_cont hu).intervalIntegrable_of_Icc (μ := volume) hT
  have le := intervalIntegral.integral_mono_on hT ik ((iG.add iH).div_const 2) (fun s hs => by
    have G0 := gradSq_nn (u s)
    have H0 : 0 ≤ lapSq (u s) := by
      have c := cls_along hν hu hD hs
      rw [← norm_fW (u s) c.h2]; exact sq_nonneg _
    have s2 : Real.sqrt (gradSq (u s) * lapSq (u s)) ^ 2 ≤ ((gradSq (u s) + lapSq (u s)) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg G0 H0)]
      nlinarith [sq_nonneg (gradSq (u s) - lapSq (u s))]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq s2 (by positivity)))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add iG iH] at le
  refine le.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  unfold Acc
  exact add_le_add (int_grad hν hu hD hT) (int_lap hν hu hD hT hM)

theorem quotient_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) / total (u t) ≤ gradSq u₀ / total u₀
      * Real.exp ((∫ s in (0:ℝ)..t, Real.sqrt (gradSq (u s) * lapSq (u s))) / (4 * π * ν)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun s => Real.sqrt (gradSq (u (max 0 (min s T))) * lapSq (u (max 0 (min s T))))
      / (4 * π * ν) := ⟨_, rfl⟩
  have clamp : ∀ s : ℝ, max 0 (min s T) ∈ Icc (0:ℝ) T :=
    fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have kc : Continuous k := by
    rw [hk]
    exact ((rate_cont hu).comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clamp).div_const _
  have same : ∀ s ∈ Icc (0:ℝ) T, k s = Real.sqrt (gradSq (u s) * lapSq (u s)) / (4 * π * ν) := by
    intro s hs
    have e : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
    rw [hk]
    simp only [e]
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun s => ∫ r in (0:ℝ)..s, k r := ⟨_, rfl⟩
  have Kd : ∀ x, HasDerivAt K (k x) x := fun x => by
    rw [hK]; exact (kc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have ep := energy_never_vanishes hν hu hD h0
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => gradSq (u s) / total (u s) * Real.exp (-K s) := ⟨_, rfl⟩
  have Lc : ContinuousOn (fun s => gradSq (u s) / total (u s)) (Icc 0 T) :=
    (gradSq_cont hu).div (total_cont hν hu hD hT) (fun s hs => (ep s hs).ne')
  have Kcont : Continuous K := continuous_iff_continuousAt.2 fun x => (Kd x).continuousAt
  have φc : ContinuousOn φ (Icc 0 T) := by
    rw [hφ]; exact Lc.mul (Real.continuous_exp.comp Kcont.neg).continuousOn
  have anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) φc
      (f' := fun s => Real.exp (-K s) * (deriv (fun r => gradSq (u r) / total (u r)) s
        - gradSq (u s) / total (u s) * k s)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have xI := Ioo_subset_Icc_self hx
      have d := scale_deriv hν hu hD hx (ep x xI)
      have m := d.mul (Kd x).neg.exp
      rw [hφ]
      refine (m.congr_deriv ?_).hasDerivWithinAt
      rw [d.deriv]
      simp only [Pi.neg_apply]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have xI := Ioo_subset_Icc_self hx
      have c := cls_along hν hu hD xI
      have es := ep x xI
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.2 ?_)
      have rate := scale_rate_exact hν hu hD hx es
      have drop : 0 ≤ (total (u x) * stretching (u x) - 2 * ν * D (u x)) ^ 2 / (2 * ν * D (u x) * total (u x) ^ 2) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (D_nn c)) (sq_nonneg _))
      have up : deriv (fun r => gradSq (u r) / total (u r)) x ≤ stretching (u x) ^ 2 / (2 * ν * D (u x)) := by
        linarith
      refine up.trans ?_
      have s := div_le_div_of_nonneg_right (sq_div_le c es) (show (0:ℝ) ≤ 2 * ν by positivity)
      have l : stretching (u x) ^ 2 / (2 * ν * D (u x)) = stretching (u x) ^ 2 / D (u x) / (2 * ν) := by
        rw [div_div, mul_comm (D (u x))]
      rw [l, same x xI]
      refine s.trans (le_of_eq ?_)
      have p : π ≠ 0 := Real.pi_ne_zero
      have n := hν.ne'
      have b := es.ne'
      field_simp
      ring
  have a := anti ⟨le_rfl, hT⟩ ht ht.1
  have K0 : K 0 = 0 := by rw [hK]; simp
  have Kt : K t = (∫ s in (0:ℝ)..t, Real.sqrt (gradSq (u s) * lapSq (u s))) / (4 * π * ν) := by
    rw [hK, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact same s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hφ] at a
  simp only at a
  rw [K0, neg_zero, Real.exp_zero, mul_one, hu.initial] at a
  have m := mul_le_mul_of_nonneg_right a (Real.exp_nonneg (K t))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at m
  rw [← Kt]
  exact m

theorem dataAligned_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {M : ℝ} (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) :
    total u₀ * ∫ s in (0:ℝ)..T, stretching (u s) ^ 2 / D (u s) ≤ gradSq u₀ * Cnd M (total u₀) ν := by
  have M0 : 0 ≤ M := (gradSq_nn _).trans (hM 0 ⟨le_rfl, hT⟩)
  have A0 := Acc_nn M0 h0.le hν
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (Acc M (total u₀) ν / (8 * π * ν)) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; exact Real.exp_nonneg _
  have L0 : 0 ≤ gradSq u₀ / total u₀ := div_nonneg (gradSq_nn _) h0.le
  have ik := (rate_cont hu).intervalIntegrable_of_Icc (μ := volume) hT
  have whole := int_rate hν hu hD hT hM
  have ep := energy_never_vanishes hν hu hD h0
  have pt : ∀ s ∈ Icc (0:ℝ) T, stretching (u s) ^ 2 / D (u s)
      ≤ gradSq u₀ / total u₀ * E / (2 * π) * Real.sqrt (gradSq (u s) * lapSq (u s)) := by
    intro s hs
    have c := cls_along hν hu hD hs
    have part : ∫ r in (0:ℝ)..s, Real.sqrt (gradSq (u r) * lapSq (u r))
        ≤ ∫ r in (0:ℝ)..T, Real.sqrt (gradSq (u r) * lapSq (u r)) :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun r => Real.sqrt_nonneg _) ik
    have q := quotient_le hν hu hD h0 hT hs
    have ex : Real.exp ((∫ r in (0:ℝ)..s, Real.sqrt (gradSq (u r) * lapSq (u r))) / (4 * π * ν)) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 ?_
      have := div_le_div_of_nonneg_right (part.trans whole) (show (0:ℝ) ≤ 4 * π * ν by positivity)
      refine this.trans (le_of_eq ?_)
      ring
    have Lb : gradSq (u s) / total (u s) ≤ gradSq u₀ / total u₀ * E :=
      q.trans (mul_le_mul_of_nonneg_left ex L0)
    refine (sq_div_le c (ep s hs)).trans ?_
    have r0 : 0 ≤ Real.sqrt (gradSq (u s) * lapSq (u s)) / (2 * π) :=
      div_nonneg (Real.sqrt_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right Lb r0).trans (le_of_eq ?_)
    ring
  have le := intervalIntegral.integral_mono_on hT (aligned_integrable hν hu hD h0 hT) (ik.const_mul _) pt
  rw [intervalIntegral.integral_const_mul] at le
  have K : 0 ≤ gradSq u₀ / total u₀ * E / (2 * π) := div_nonneg (mul_nonneg L0 E0) (by positivity)
  have le2 := le.trans (mul_le_mul_of_nonneg_left whole K)
  have m := mul_le_mul_of_nonneg_left le2 h0.le
  refine m.trans (le_of_eq ?_)
  unfold Cnd
  rw [← hE]
  have b := h0.ne'
  have p : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Solution

def DataAlignedBound : Prop :=
  ∃ Φ : ℝ → ℝ, Monotone Φ ∧ ∀ u₀ : Field, (∀ r : ℝ, InHs r u₀) → DivFree u₀ → IsRealField u₀ → u₀ 0 = 0 →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      total u₀ * ∫ t in (0:ℝ)..T, stretching (u t) ^ 2 / D (u t) ≤ Φ (hsNorm 1 u₀)

def RawAlignedBound : Prop :=
  ∃ Φ : ℝ → ℝ, Monotone Φ ∧ ∀ u₀ : Field, (∀ r : ℝ, InHs r u₀) → DivFree u₀ → IsRealField u₀ → u₀ 0 = 0 →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      ∫ t in (0:ℝ)..T, stretching (u t) ^ 2 / D (u t) ≤ Φ (hsNorm 1 u₀)

lemma norm_split {u₀ : Field} (hs : ∀ r : ℝ, InHs r u₀) (h0 : u₀ 0 = 0) :
    total u₀ ≤ hsNorm 1 u₀ ^ 2 ∧ gradSq u₀ ≤ 4 * π ^ 2 * hsNorm 1 u₀ ^ 2 := by
  have P : (0:ℝ) < 4 * π ^ 2 := by positivity
  have sp := h1_eq (hs 2) h0
  rw [← norm1_sq] at sp
  have q0 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn _) P.le
  refine ⟨by linarith, ?_⟩
  have : gradSq u₀ / (4 * π ^ 2) ≤ hsNorm 1 u₀ ^ 2 := by linarith [total_nn u₀]
  rw [div_le_iff₀ P] at this
  linarith

theorem shortBound_iff_dataAligned : OpenObligations.Torus.Tao.ShortBound ↔ DataAlignedBound := by
  rw [shortBound_iff_weightedAligned]
  constructor
  · rintro ⟨Φ, hΦ, hb⟩
    obtain ⟨M, hMd⟩ : ∃ M : ℝ → ℝ, M = fun R => 4 * π ^ 2 * max R 0 ^ 2 + max (Φ R) 0 / 2 := ⟨_, rfl⟩
    have P : (0:ℝ) < 4 * π ^ 2 := by positivity
    have M0 : ∀ R, 0 ≤ M R := fun R => by rw [hMd]; positivity
    have sqm : Monotone fun R : ℝ => max R 0 ^ 2 := fun a b h =>
      pow_le_pow_left₀ (le_max_right a 0) (max_le_max h le_rfl) 2
    have Mm : Monotone M := fun a b h => by
      rw [hMd]
      exact add_le_add (mul_le_mul_of_nonneg_left (sqm h) P.le)
        (div_le_div_of_nonneg_right (max_le_max (hΦ h) le_rfl) (by norm_num))
    refine ⟨fun R => 4 * π ^ 2 * max R 0 ^ 2 * Cnd (M R) (max R 0 ^ 2) 1, ?_, ?_⟩
    · intro a b h
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sqm h) P.le)
        (Cnd_mono (M0 a) (Mm h) (sq_nonneg _) (sqm h)) (Cnd_nn (M0 a) (sq_nonneg _) one_pos)
        (mul_nonneg P.le (sq_nonneg _))
    intro u₀ hs hd hr h0 T T0 T1 u hu
    have hD : Data u₀ := ⟨hs, hd, hr, h0⟩
    have R0 : 0 ≤ hsNorm 1 u₀ := Real.sqrt_nonneg _
    have mx : max (hsNorm 1 u₀) 0 = hsNorm 1 u₀ := max_eq_left R0
    obtain ⟨eR, G0R⟩ := norm_split hs h0
    show total u₀ * ∫ t in (0:ℝ)..T, stretching (u t) ^ 2 / D (u t)
      ≤ 4 * π ^ 2 * max (hsNorm 1 u₀) 0 ^ 2 * Cnd (M (hsNorm 1 u₀)) (max (hsNorm 1 u₀) 0 ^ 2) 1
    have nn : 0 ≤ 4 * π ^ 2 * max (hsNorm 1 u₀) 0 ^ 2 * Cnd (M (hsNorm 1 u₀)) (max (hsNorm 1 u₀) 0 ^ 2) 1 :=
      mul_nonneg (mul_nonneg P.le (sq_nonneg _)) (Cnd_nn (M0 _) (sq_nonneg _) one_pos)
    rcases eq_or_lt_of_le (total_nn u₀) with h | h
    · rw [← h, zero_mul]; exact nn
    have bound : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M (hsNorm 1 u₀) := by
      intro t ht
      have z : 0 ≤ max (Φ (hsNorm 1 u₀)) 0 := le_max_right _ _
      rw [hMd]
      show gradSq (u t) ≤ 4 * π ^ 2 * max (hsNorm 1 u₀) 0 ^ 2 + max (Φ (hsNorm 1 u₀)) 0 / 2
      rw [mx]
      rcases eq_or_lt_of_le ht.1 with a | a
      · rw [← a, hu.initial]; linarith
      have d := grad_le_weighted one_pos (mild_horizon hu ht.2) hD h a.le
      have b := hb u₀ hs hd hr h0 t a (ht.2.trans T1) u (mild_horizon hu ht.2)
      have := b.trans (le_max_left (Φ (hsNorm 1 u₀)) 0)
      linarith
    refine (dataAligned_le one_pos hu hD h T0.le bound).trans ?_
    rw [mx]
    exact mul_le_mul G0R (Cnd_mono (M0 _) le_rfl (total_nn _) eR) (Cnd_nn (M0 _) (total_nn _) one_pos)
      (mul_nonneg P.le (sq_nonneg _))
  · rintro ⟨Φ, hΦ, hb⟩
    refine ⟨Φ, hΦ, ?_⟩
    intro u₀ hs hd hr h0 T T0 T1 u hu
    have hD : Data u₀ := ⟨hs, hd, hr, h0⟩
    have b := hb u₀ hs hd hr h0 T T0 T1 u hu
    rcases eq_or_lt_of_le (total_nn u₀) with h | h
    · have z : ∫ t in (0:ℝ)..T, wN (u t) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
        · simp
        intro s hs'
        rw [Set.uIcc_of_le T0.le] at hs'
        have v := (vanishes_of_zero one_pos hu hD h.symm hs').1
        show wN (u s) = 0
        unfold wN
        rw [v, zero_mul]
      rw [z]
      rw [← h, zero_mul] at b
      exact b
    refine le_trans ?_ b
    have le := intervalIntegral.integral_mono_on T0.le (wN_integrable one_pos hu hD h T0.le)
      ((aligned_integrable one_pos hu hD h T0.le).const_mul (total u₀)) (fun s hs' => by
        have c := cls_along one_pos hu hD hs'
        unfold wN
        exact mul_le_mul_of_nonneg_right (total_le one_pos hu hD hs') (div_nonneg (sq_nonneg _) (D_nn c)))
    rwa [intervalIntegral.integral_const_mul] at le

theorem shortBound_of_rawAligned (h : RawAlignedBound) : OpenObligations.Torus.Tao.ShortBound := by
  refine shortBound_iff_dataAligned.2 ?_
  obtain ⟨Φ, hΦ, hb⟩ := h
  refine ⟨fun R => max R 0 ^ 2 * max (Φ R) 0, ?_, ?_⟩
  · intro a b h
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right a 0) (max_le_max h le_rfl) 2) (max_le_max (hΦ h) le_rfl)
      (le_max_right _ _) (sq_nonneg _)
  intro u₀ hs hd hr h0 T T0 T1 u hu
  have hD : Data u₀ := ⟨hs, hd, hr, h0⟩
  have mx : max (hsNorm 1 u₀) 0 = hsNorm 1 u₀ := max_eq_left (Real.sqrt_nonneg _)
  have b := (hb u₀ hs hd hr h0 T T0 T1 u hu).trans (le_max_left (Φ (hsNorm 1 u₀)) 0)
  show _ ≤ max (hsNorm 1 u₀) 0 ^ 2 * max (Φ (hsNorm 1 u₀)) 0
  rw [mx]
  refine (mul_le_mul_of_nonneg_left b (total_nn _)).trans ?_
  exact mul_le_mul_of_nonneg_right (norm_split hs h0).1 (le_max_right _ _)

end Jacobs.Geometry.Agmon

#print axioms Jacobs.Geometry.Agmon.grad_growth_needs
#print axioms Jacobs.Geometry.Agmon.product_growth_needs
#print axioms Jacobs.Geometry.Agmon.quotient_le
#print axioms Jacobs.Geometry.Agmon.shortBound_iff_dataAligned
#print axioms Jacobs.Geometry.Agmon.shortBound_of_rawAligned
