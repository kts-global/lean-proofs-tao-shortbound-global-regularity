import E37P32_Model_v2

open Set MeasureTheory Filter intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Transfer (total)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Discrim

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma total_nn0 (f : Field) : 0 ≤ total f := tsum_nonneg fun k => modeE_nn f k

lemma Phi_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun s => Phi ν (u s)) (Icc 0 T) :=
  (stretching_cont hν hu hD hT).sub
    (continuousOn_const.mul (Jacobs.Geometry.Moments.mom_cont hν hu hD 2))

lemma grad_hasDerivAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => gradSq (u s)) (2 * Phi ν (u t) + ν * lapSq (u t)) t := by
  have h := ((Jacobs.Geometry.Moments.balances hν hu hD (Ioo_subset_Icc_self ht)).2.1).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  refine h.congr_deriv ?_
  unfold Phi; ring

lemma grad_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) :
    ContinuousOn (fun s => gradSq (u s)) (Icc 0 T) := fun t ht =>
  ((Jacobs.Geometry.Moments.balances hν hu hD ht).2.1).continuousWithinAt

lemma total_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) :
    ContinuousOn (fun s => total (u s)) (Icc 0 T) := fun t ht =>
  ((Jacobs.Geometry.Moments.balances hν hu hD ht).1).continuousWithinAt

theorem Phi_increment (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Phi ν (u t) - Phi ν u₀ = ∫ s in (0:ℝ)..t, 3 * ip (gM (u s) + gD ν (u s)) (vel ν (u s)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  set g : ℝ → ℝ := fun s => stretchD (u s) (vel ν (u s))
    - (3/2) * ν * (-(2 * ν) * Jacobs.Geometry.Moments.mom 3 (u s) - 2 * Jacobs.Geometry.Moments.tmom 2 (u s)) with hg
  have gc : ContinuousOn g (Icc 0 T) :=
    (stretchD_cont hν hu hD hT).sub (continuousOn_const.mul
      ((continuousOn_const.mul (Jacobs.Geometry.Moments.mom_cont hν hu hD 3)).sub
        (continuousOn_const.mul (Jacobs.Geometry.Moments.tmom_cont hν hu hD 2))))
  have dg : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (fun s => Phi ν (u s)) (g s) s := fun s hs => by
    have d1 := stretching_hasDerivAt hν hu hD hs
    have d2 : HasDerivAt (fun s => lapSq (u s)) (-(2 * ν) * Jacobs.Geometry.Moments.mom 3 (u s)
        - 2 * Jacobs.Geometry.Moments.tmom 2 (u s)) s :=
      (Jacobs.Geometry.Moments.mom_hasDerivWithinAt hν hu hD 2 (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    exact d1.sub (d2.const_mul ((3/2) * ν))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Phi ν (u s)) (f' := g) ht.1
    ((Phi_cont hν hu hD hT).mono sub) (fun s hs => dg s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((gc.mono sub).intervalIntegrable_of_Icc ht.1)
  rw [hu.initial] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume T] with s hsT hs
  rw [uIoc_of_le ht.1] at hs
  have hs' : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_le_of_ne (hs.2.trans ht.2) hsT⟩
  exact (dg s hs').unique (Phi_hasDerivAt hν hu hD hs')

theorem grad_increment (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) - gradSq u₀ = ∫ s in (0:ℝ)..t, (2 * Phi ν (u s) + ν * lapSq (u s)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have gc : ContinuousOn (fun s => 2 * Phi ν (u s) + ν * lapSq (u s)) (Icc 0 T) :=
    (continuousOn_const.mul (Phi_cont hν hu hD hT)).add
      (continuousOn_const.mul (Jacobs.Geometry.Moments.mom_cont hν hu hD 2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => gradSq (u s))
    (f' := fun s => 2 * Phi ν (u s) + ν * lapSq (u s)) ht.1 ((grad_cont hν hu hD).mono sub)
    (fun s hs => grad_hasDerivAt hν hu hD ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((gc.mono sub).intervalIntegrable_of_Icc ht.1)
  rw [hu.initial] at h
  exact h.symm

theorem grad_le_iff (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t K : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ K ↔
      (∫ s in (0:ℝ)..t, (2 * (Phi ν u₀ + ∫ r in (0:ℝ)..s, 3 * ip (gM (u r) + gD ν (u r)) (vel ν (u r)))
        + ν * lapSq (u s))) ≤ K - gradSq u₀ := by
  have e : (∫ s in (0:ℝ)..t, (2 * (Phi ν u₀ + ∫ r in (0:ℝ)..s, 3 * ip (gM (u r) + gD ν (u r)) (vel ν (u r)))
        + ν * lapSq (u s))) = gradSq (u t) - gradSq u₀ := by
    rw [grad_increment hν hu hD ht]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have h := Phi_increment hν hu hD (t := s) ⟨hs.1, hs.2.trans ht.2⟩
    show 2 * (Phi ν u₀ + ∫ r in (0:ℝ)..s, 3 * ip (gM (u r) + gD ν (u r)) (vel ν (u r))) + ν * lapSq (u s) = _
    rw [← h]; ring
  rw [e]
  constructor <;> intro h <;> linarith

theorem Phi_energy (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {φ0 : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) T, φ0 ≤ Phi ν (u t)) :
    2 * ν * (gradSq u₀ * T + φ0 * T ^ 2) ≤ total u₀ := by
  have int : interior (Icc (0:ℝ) T) = Ioo 0 T := interior_Icc
  have mono : MonotoneOn (fun s => gradSq (u s) - 2 * φ0 * s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 2 * Phi ν (u s) + ν * lapSq (u s) - 2 * φ0)
      (convex_Icc _ _) ((grad_cont hν hu hD).sub (continuousOn_const.mul continuousOn_id)) (fun s hs => ?_)
      (fun s hs => ?_)
    · rw [int] at hs ⊢
      have d := (grad_hasDerivAt hν hu hD hs).sub ((hasDerivAt_id' s).const_mul (2 * φ0))
      exact (d.congr_deriv (by ring)).hasDerivWithinAt
    · rw [int] at hs
      have h1 := h s (Ioo_subset_Icc_self hs)
      have h2 : 0 ≤ ν * lapSq (u s) := mul_nonneg hν.le (lapSq_nn _)
      linarith
  have lower : ∀ s ∈ Icc (0:ℝ) T, gradSq u₀ + 2 * φ0 * s ≤ gradSq (u s) := by
    intro s hs
    have m := mono (left_mem_Icc.2 hT) hs hs.1
    simp only [hu.initial, mul_zero, sub_zero] at m
    linarith
  have anti : AntitoneOn (fun s => total (u s) + 2 * ν * (gradSq u₀ * s + φ0 * s ^ 2)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => -(2 * ν * gradSq (u s)) + 2 * ν * (gradSq u₀ + 2 * φ0 * s)) (convex_Icc _ _)
      ((total_cont hν hu hD).add (by fun_prop)) (fun s hs => ?_) (fun s hs => ?_)
    · rw [int] at hs ⊢
      have d1 := ((Jacobs.Geometry.Moments.balances hν hu hD (Ioo_subset_Icc_self hs)).1).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      have d2 := (((hasDerivAt_id' s).const_mul (gradSq u₀)).add ((hasDerivAt_pow 2 s).const_mul φ0)).const_mul (2 * ν)
      exact ((d1.add d2).congr_deriv (by push_cast; ring)).hasDerivWithinAt
    · rw [int] at hs
      have h1 := lower s (Ioo_subset_Icc_self hs)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ν by linarith)
      linarith
  have m := anti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [hu.initial] at m
  have h0 := total_nn0 (u T)
  have z : gradSq u₀ * 0 + φ0 * 0 ^ 2 = 0 := by ring
  rw [z] at m
  linarith

theorem condition_fails (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T)
    (h : total u₀ < 2 * ν * (gradSq u₀ * T + Phi ν u₀ * T ^ 2)) :
    ∃ c ∈ Ioo (0:ℝ) T, ip (gM (u c) + gD ν (u c)) (vel ν (u c)) < 0 := by
  have ex : ∃ t ∈ Icc (0:ℝ) T, Phi ν (u t) < Phi ν u₀ := by
    by_contra hn
    push_neg at hn
    exact absurd (Phi_energy hν hu hD hT hn) (not_le.2 h)
  obtain ⟨t, ht, lt⟩ := ex
  have t0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hu.initial] at lt; exact absurd lt (lt_irrefl _)
    · exact h0
  obtain ⟨c, hc, slope⟩ := exists_hasDerivAt_eq_slope (fun s => Phi ν (u s))
    (fun s => 3 * ip (gM (u s) + gD ν (u s)) (vel ν (u s))) t0
    ((Phi_cont hν hu hD hT).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => Phi_hasDerivAt hν hu hD ⟨hs.1, hs.2.trans_le ht.2⟩)
  refine ⟨c, ⟨hc.1, hc.2.trans_le ht.2⟩, ?_⟩
  have neg : (Phi ν (u t) - Phi ν (u 0)) / (t - 0) < 0 := by
    rw [hu.initial]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← slope] at neg
  linarith

lemma triad_total (A : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : total (triad A c) = 6 * A ^ 2 := by
  unfold total
  rw [tsum_eq_sum (s := six) (fun k h => by simp [modeE, triad_off h]), sum_six]
  simp [modeE, triad, Fin.sum_univ_three, hc]
  ring

lemma triad_grad (A : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : gradSq (triad A c) = 32 * π ^ 2 * A ^ 2 := by
  unfold gradSq
  rw [tsum_eq_sum (s := six) (fun k h => by simp [modeE, triad_off h]), sum_six]
  simp [modeE, triad, waveSq, modeSq, Fin.sum_univ_three, hc]
  ring

lemma triad_data (A : ℝ) (c : ℂ) : Data (triad A c) :=
  ⟨(triad_smooth A c).1, triad_div A c, triad_real A c, (triad_smooth A c).2.1⟩

lemma triad_Phi (ν A : ℝ) : Phi ν (triad A (-Complex.I)) = 16 * π ^ 3 * A ^ 3 - 288 * π ^ 4 * ν * A ^ 2 := by
  unfold Phi
  rw [triad_stretching, triad_laplacian A (show ‖(-Complex.I)‖ = 1 by simp)]
  simp only [Complex.neg_im, Complex.I_im]
  ring

theorem triad_in_set {ν A : ℝ} (hν : 0 ≤ ν) (hA : 18 * π * ν < A) : 0 < Phi ν (triad A (-Complex.I)) := by
  have A0 : 0 < A := lt_of_le_of_lt (by positivity) hA
  rw [triad_Phi]
  have e : 16 * π ^ 3 * A ^ 3 - 288 * π ^ 4 * ν * A ^ 2 = 16 * π ^ 3 * A ^ 2 * (A - 18 * π * ν) := by ring
  rw [e]
  exact mul_pos (mul_pos (by positivity) (pow_pos A0 2)) (by linarith)

theorem triad_condition_fails {ν T A : ℝ} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T (triad A (-Complex.I)) u)
    (hT : 0 ≤ T) (h : 6 * A ^ 2 < 2 * ν * (32 * π ^ 2 * A ^ 2 * T
      + (16 * π ^ 3 * A ^ 3 - 288 * π ^ 4 * ν * A ^ 2) * T ^ 2)) :
    ∃ c ∈ Ioo (0:ℝ) T, ip (gM (u c) + gD ν (u c)) (vel ν (u c)) < 0 := by
  refine condition_fails hν hu (triad_data A _) hT ?_
  rw [triad_total A (show ‖(-Complex.I)‖ = 1 by simp), triad_grad A (show ‖(-Complex.I)‖ = 1 by simp), triad_Phi]
  exact h

end Jacobs.Geometry.Discrim

end
