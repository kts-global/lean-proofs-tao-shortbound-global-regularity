import E37P29_Centred_v1
import E37P20_Physical_v1
import E37P26_Rate_v3
import E37P8_Out_v1

set_option autoImplicit false

open Set MeasureTheory Filter intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Centred

open E37P20

def P1 (ν : ℝ) : ℝ := 512 / 3 * π ^ 2 * ν ^ 4

lemma P1_pos {ν : ℝ} (hν : 0 < ν) : 0 < P1 ν := by unfold P1; positivity

lemma pairing_sq {f : Field} (c : Cls f) (he : 0 < total f) :
    total f * stretching f ^ 2
      ≤ (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) * (total f * lapSq f - gradSq f ^ 2) := by
  have h3 := c.h3
  have hd := c.div
  have hr := c.real
  have h0 := c.mean
  have h2 : InHs 2 f := c.h2
  have hm : Summable (modeE f) :=
    (hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 3) h3)).summable
  have hn : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable h2 h0
  have hlm : Summable (fun k => modeE f k * waveSq k) :=
    (gradSum_summable h2).congr fun k => mul_comm _ _
  have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
    (lap_split h2).summable.congr fun k => mul_comm _ _
  have htt0 : HasSum (transfer f) 0 := transfer_cancels h2 hd hr
  have htt : Summable (fun k => -transfer f k) := htt0.summable.neg
  have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) := stretching_survives h3 hd hr
  have hlt : Summable (fun k => waveSq k * -transfer f k) :=
    (hss.summable.neg).congr fun k => by ring
  have hz : ∑' k, -transfer f k = 0 := by rw [tsum_neg, htt0.tsum_eq, neg_zero]
  have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
    have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [this, hss.tsum_eq, neg_neg]
  have hG : ∑' k, modeE f k * waveSq k = gradSq f := tsum_congr fun k => mul_comm _ _
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  have et : ∑' k, modeE f k = total f := rfl
  have key := E37P16.spread_G (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
    (w := waveSq) (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k)
    (fun k => by simpa using E37P16.transfer_sq_le f k) hn hm hlm hllm htt hlt hz (et ▸ he)
  rw [hS, hH, hG, et] at key
  have hNN : ∑' k, modeE (nonlin f) k = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := rfl
  rw [hNN] at key
  have h := mul_le_mul_of_nonneg_left key he.le
  refine h.trans (le_of_eq ?_)
  have := he.ne'
  field_simp

set_option maxHeartbeats 3200000 in

theorem production {f : Field} (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) {ν θ : ℝ} (hν : 0 < ν)
    (hθ : 0 < θ) (h : total f * gradSq f ≤ θ ^ 4 * P1 ν) :
    |total f * stretching f| < θ * ν * (total f * lapSq f + gradSq f ^ 2) := by
  obtain ⟨e, hed⟩ : ∃ e : ℝ, e = total f := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = gradSq f := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = lapSq f := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = stretching f := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hNd]; exact tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have e0 : 0 < e := by rw [hed]; exact he
  have G0 : 0 < G := by rw [hGd]; exact hG
  have pair : e * S ^ 2 ≤ N * (e * H - G ^ 2) := by
    rw [hed, hSd, hNd, hHd, hGd]; exact pairing_sq c he
  have cs : G ^ 2 ≤ e * H := by
    have h := E37P20.field_balanced c.h3 c.div c.real c.mean
    have h2 := h.2
    rw [hed, hGd, hHd]
    exact h2
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = e * H / G ^ 2 - 1 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by
    rw [hy, le_sub_iff_add_le, le_div_iff₀ (pow_pos G0 2)]
    linarith
  have eH : e * H = (y + 1) * G ^ 2 := by
    rw [hy]
    have := G0.ne'
    field_simp
    ring
  have eD : e * H - G ^ 2 = y * G ^ 2 := by rw [eH]; ring
  have eR : e * H + G ^ 2 = (y + 2) * G ^ 2 := by rw [eH]; ring
  have eG : e * G ≤ θ ^ 4 * (512 / 3 * π ^ 2 * ν ^ 4) := by rw [hed, hGd]; exact h
  have pi0 := Real.pi_pos
  have pair' : e * S ^ 2 ≤ N * (y * G ^ 2) := eD ▸ pair
  have sq4 : e ^ 3 * (e * S ^ 2) ^ 2 ≤ e ^ 3 * (N * (y * G ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg e0.le (sq_nonneg _)) pair' 2) (pow_nonneg e0.le 3)
  have main : (e * S) ^ 4 < (θ * ν * (e * H + G ^ 2)) ^ 4 := by
    have lhs : (e * S) ^ 4 = e * (e * (e * S ^ 2) ^ 2) := by ring
    have rhs : (θ * ν * (e * H + G ^ 2)) ^ 4 = θ ^ 4 * ν ^ 4 * G ^ 8 * (y + 2) ^ 4 := by
      rw [eR]; ring
    have T0 : 0 < θ ^ 4 * ν ^ 4 * G ^ 8 := mul_pos (mul_pos (pow_pos hθ 4) (pow_pos hν 4)) (pow_pos G0 8)
    by_cases hc : 4 ≤ y
    · have nb : 9 * π ^ 2 * e * N ^ 2 < G ^ 3 * (e * H - G ^ 2) := by
        rw [hed, hNd, hGd, hHd]
        refine centred_spread c he hG ?_
        have h5 : 5 * G ^ 2 ≤ e * H := by
          rw [eH]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        rw [← hed, ← hHd, ← hGd]; exact h5
      rw [eD] at nb
      have yp : 0 < y := by linarith
      have a1 : 9 * π ^ 2 * (e * S) ^ 4 < (e * G) * (G ^ 8 * y ^ 3) := by
        have b1 : 9 * π ^ 2 * (e ^ 3 * (e * S ^ 2) ^ 2) ≤ (9 * π ^ 2 * e * N ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2) := by
          refine (mul_le_mul_of_nonneg_left sq4 (by positivity)).trans (le_of_eq ?_)
          ring
        have b2 : (9 * π ^ 2 * e * N ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2)
            < (G ^ 3 * (y * G ^ 2)) * (e ^ 2 * (y * G ^ 2) ^ 2) :=
          mul_lt_mul_of_pos_right nb (mul_pos (pow_pos e0 2) (pow_pos (mul_pos yp (pow_pos G0 2)) 2))
        have c1 : 9 * π ^ 2 * (e * S) ^ 4 = e * (9 * π ^ 2 * (e ^ 3 * S ^ 4)) := by ring
        have c2 : 9 * π ^ 2 * (e ^ 3 * (e * S ^ 2) ^ 2) = e ^ 2 * (9 * π ^ 2 * (e ^ 3 * S ^ 4)) := by ring
        have c3 : (G ^ 3 * (y * G ^ 2)) * (e ^ 2 * (y * G ^ 2) ^ 2) = e ^ 2 * (G ^ 9 * y ^ 3) := by ring
        have d : e ^ 2 * (9 * π ^ 2 * (e ^ 3 * S ^ 4)) < e ^ 2 * (G ^ 9 * y ^ 3) := by
          rw [← c2, ← c3]; exact lt_of_le_of_lt b1 b2
        have d' := lt_of_mul_lt_mul_left d (sq_nonneg e)
        rw [c1]
        refine lt_of_lt_of_le (mul_lt_mul_of_pos_left d' e0) (le_of_eq ?_)
        ring
      have a2 : (e * G) * (G ^ 8 * y ^ 3)
          ≤ (θ ^ 4 * (512 / 3 * π ^ 2 * ν ^ 4)) * (G ^ 8 * y ^ 3) :=
        mul_le_mul_of_nonneg_right eG (mul_nonneg (pow_nonneg G0.le 8) (pow_nonneg y0 3))
      have cert : 512 * y ^ 3 ≤ 27 * (y + 2) ^ 4 := by
        have h1 : 0 ≤ (y - 6) ^ 2 * (27 * y ^ 2 + 28 * y + 12) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        have e1 : (y - 6) ^ 2 * (27 * y ^ 2 + 28 * y + 12) = 27 * (y + 2) ^ 4 - 512 * y ^ 3 := by ring
        linarith
      have a3 : 9 * π ^ 2 * (e * S) ^ 4 < 9 * π ^ 2 * (θ * ν * (e * H + G ^ 2)) ^ 4 := by
        refine lt_of_lt_of_le a1 (a2.trans ?_)
        rw [rhs]
        have m := mul_le_mul_of_nonneg_left cert (show 0 ≤ π ^ 2 / 3 * (θ ^ 4 * ν ^ 4 * G ^ 8) by
          have := T0.le; positivity)
        have l : (θ ^ 4 * (512 / 3 * π ^ 2 * ν ^ 4)) * (G ^ 8 * y ^ 3)
            = π ^ 2 / 3 * (θ ^ 4 * ν ^ 4 * G ^ 8) * (512 * y ^ 3) := by ring
        have r : π ^ 2 / 3 * (θ ^ 4 * ν ^ 4 * G ^ 8) * (27 * (y + 2) ^ 4)
            = 9 * π ^ 2 * (θ ^ 4 * ν ^ 4 * G ^ 8 * (y + 2) ^ 4) := by ring
        rw [l, ← r]; exact m
      exact lt_of_mul_lt_mul_left a3 (by positivity)
    · have hc' : y ≤ 4 := (not_le.1 hc).le
      have nb : 144 * π ^ 2 * e * N ^ 2 < G * (e * H + 3 * G ^ 2) ^ 2 := by
        rw [hed, hNd, hGd, hHd]; exact centred_double c he hG
      have eX : e * H + 3 * G ^ 2 = (y + 4) * G ^ 2 := by rw [eH]; ring
      rw [eX] at nb
      have a1 : 144 * π ^ 2 * (e * S) ^ 4 ≤ (e * G) * (G ^ 8 * (y ^ 2 * (y + 4) ^ 2)) := by
        have b1 : 144 * π ^ 2 * (e ^ 3 * (e * S ^ 2) ^ 2)
            ≤ (144 * π ^ 2 * e * N ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2) := by
          refine (mul_le_mul_of_nonneg_left sq4 (by positivity)).trans (le_of_eq ?_)
          ring
        have b2 : (144 * π ^ 2 * e * N ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2)
            ≤ (G * ((y + 4) * G ^ 2) ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right nb.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have c2 : 144 * π ^ 2 * (e ^ 3 * (e * S ^ 2) ^ 2) = e ^ 2 * (144 * π ^ 2 * (e ^ 3 * S ^ 4)) := by ring
        have c3 : (G * ((y + 4) * G ^ 2) ^ 2) * (e ^ 2 * (y * G ^ 2) ^ 2)
            = e ^ 2 * (G ^ 9 * (y ^ 2 * (y + 4) ^ 2)) := by ring
        have d : e ^ 2 * (144 * π ^ 2 * (e ^ 3 * S ^ 4)) ≤ e ^ 2 * (G ^ 9 * (y ^ 2 * (y + 4) ^ 2)) := by
          rw [← c2, ← c3]; exact b1.trans b2
        have d' := le_of_mul_le_mul_left d (pow_pos e0 2)
        have c1 : 144 * π ^ 2 * (e * S) ^ 4 = e * (144 * π ^ 2 * (e ^ 3 * S ^ 4)) := by ring
        rw [c1]
        refine (mul_le_mul_of_nonneg_left d' e0.le).trans (le_of_eq ?_)
        ring
      have a2 : (e * G) * (G ^ 8 * (y ^ 2 * (y + 4) ^ 2))
          ≤ (θ ^ 4 * (512 / 3 * π ^ 2 * ν ^ 4)) * (G ^ 8 * (y ^ 2 * (y + 4) ^ 2)) :=
        mul_le_mul_of_nonneg_right eG
          (mul_nonneg (pow_nonneg G0.le 8) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      have cert : 32 * (y ^ 2 * (y + 4) ^ 2) < 27 * (y + 2) ^ 4 := by
        obtain ⟨u, hu⟩ : ∃ u : ℝ, u = y * (y + 4) := ⟨_, rfl⟩
        have u0 : 0 ≤ u := by rw [hu]; exact mul_nonneg y0 (by linarith)
        have u1 : u ≤ 32 := by rw [hu]; nlinarith
        have e1 : y ^ 2 * (y + 4) ^ 2 = u ^ 2 := by rw [hu]; ring
        have e2 : (y + 2) ^ 4 = (u + 4) ^ 2 := by rw [hu]; ring
        rw [e1, e2]
        nlinarith
      have a3 : 144 * π ^ 2 * (e * S) ^ 4 < 144 * π ^ 2 * (θ * ν * (e * H + G ^ 2)) ^ 4 := by
        refine lt_of_le_of_lt (a1.trans a2) ?_
        rw [rhs]
        have m := mul_lt_mul_of_pos_left cert (show 0 < 16 / 3 * π ^ 2 * (θ ^ 4 * ν ^ 4 * G ^ 8) by
          have := T0; positivity)
        have l : (θ ^ 4 * (512 / 3 * π ^ 2 * ν ^ 4)) * (G ^ 8 * (y ^ 2 * (y + 4) ^ 2))
            = 16 / 3 * π ^ 2 * (θ ^ 4 * ν ^ 4 * G ^ 8) * (32 * (y ^ 2 * (y + 4) ^ 2)) := by ring
        have r : 16 / 3 * π ^ 2 * (θ ^ 4 * ν ^ 4 * G ^ 8) * (27 * (y + 2) ^ 4)
            = 144 * π ^ 2 * (θ ^ 4 * ν ^ 4 * G ^ 8 * (y + 2) ^ 4) := by ring
        rw [l, ← r]; exact m
      exact lt_of_mul_lt_mul_left a3 (by positivity)
  have pos : 0 ≤ θ * ν * (e * H + G ^ 2) := by
    rw [eR]
    exact mul_nonneg (mul_nonneg hθ.le hν.le) (mul_nonneg (by linarith) (sq_nonneg _))
  have a : |e * S| ^ 4 = (e * S) ^ 4 := by
    rw [show |e * S| ^ 4 = (|e * S| ^ 2) ^ 2 by ring, sq_abs]; ring
  have r := (pow_lt_pow_iff_left₀ (abs_nonneg (e * S)) pos (by norm_num : (4:ℕ) ≠ 0)).1 (a ▸ main)
  rw [hed, hSd, hHd, hGd] at r
  exact r

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma ftc_right {g : ℝ → ℝ} {T x : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hx : x ∈ Ico (0:ℝ) T) :
    HasDerivWithinAt (fun s => ∫ τ in (0:ℝ)..s, g τ) (g x) (Ici x) x := by
  have hT : 0 ≤ T := hx.1.trans hx.2.le
  obtain ⟨gb, hgb⟩ : ∃ gb : ℝ → ℝ, gb = fun τ => g (max 0 (min τ T)) := ⟨_, rfl⟩
  have maps : ∀ τ : ℝ, max 0 (min τ T) ∈ Icc (0:ℝ) T := fun τ =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have cont : Continuous gb := by
    rw [hgb]
    exact hg.comp_continuous (by fun_prop) maps
  have same : ∀ τ ∈ Icc (0:ℝ) T, gb τ = g τ := by
    intro τ hτ
    rw [hgb]
    show g (max 0 (min τ T)) = g τ
    rw [min_eq_left hτ.2, max_eq_right hτ.1]
  have d := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 x)
    (cont.stronglyMeasurableAtFilter volume (𝓝 x)) cont.continuousAt
  have eq : ∀ s ∈ Icc (0:ℝ) T, (∫ τ in (0:ℝ)..s, g τ) = ∫ τ in (0:ℝ)..s, gb τ := by
    intro s hs
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs.1] at hτ
    exact (same τ ⟨hτ.1, hτ.2.trans hs.2⟩).symm
  have xI : x ∈ Icc (0:ℝ) T := ⟨hx.1, hx.2.le⟩
  rw [← same x xI]
  refine d.hasDerivWithinAt.congr_of_eventuallyEq ?_ (eq x xI)
  filter_upwards [Ico_mem_nhdsGE hx.2] with s hs
  exact eq s ⟨hx.1.trans hs.1, hs.2.le⟩

lemma total_right (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {x : ℝ} (hx : x ∈ Ico (0:ℝ) T) :
    HasDerivWithinAt (fun s => total (u s)) (-(2 * ν * gradSq (u x))) (Ici x) x := by
  have d := ((ftc_right (gradSq_cont hu) hx).const_mul (2 * ν)).const_sub (total u₀)
  refine d.congr_of_eventuallyEq ?_ (energy_along hν hu hD ⟨hx.1, hx.2.le⟩)
  filter_upwards [Ico_mem_nhdsGE hx.2] with s hs
  exact energy_along hν hu hD ⟨hx.1.trans hs.1, hs.2.le⟩

lemma grad_right (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {x : ℝ} (hx : x ∈ Ico (0:ℝ) T) :
    HasDerivWithinAt (fun s => gradSq (u s)) (2 * stretching (u x) - 2 * ν * lapSq (u x)) (Ici x) x := by
  have hT : 0 ≤ T := hx.1.trans hx.2.le
  have d := (((ftc_right (stretching_continuous hν hu hD hT) hx).const_mul 2).const_add (gradSq u₀)).sub
    ((ftc_right (lapSq_cont hu) hx).const_mul (2 * ν))
  have eq : ∀ s ∈ Icc (0:ℝ) T, gradSq (u s)
      = (gradSq u₀ + 2 * ∫ τ in (0:ℝ)..s, stretching (u τ)) - 2 * ν * ∫ τ in (0:ℝ)..s, lapSq (u τ) := by
    intro s hs
    have b := (gradient_balance hs.1 hν (mild_horizon hu hs.2) hD.div hD.real).2.2
    linarith
  refine d.congr_of_eventuallyEq ?_ (eq x ⟨hx.1, hx.2.le⟩)
  filter_upwards [Ico_mem_nhdsGE hx.2] with s hs
  exact eq s ⟨hx.1.trans hs.1, hs.2.le⟩

lemma prod_right (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {x : ℝ} (hx : x ∈ Ico (0:ℝ) T) :
    HasDerivWithinAt (fun s => total (u s) * gradSq (u s))
      (2 * (total (u x) * stretching (u x) - ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2)))
      (Ici x) x := by
  refine ((total_right hν hu hD hx).mul (grad_right hν hu hD hx)).congr_deriv ?_
  ring

lemma prod_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun s => total (u s) * gradSq (u s)) (Icc 0 T) :=
  (total_cont hν hu hD hT).mul (gradSq_cont hu)

lemma pos_along (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) : 0 < total (u t) ∧ 0 < gradSq (u t) :=
  ⟨energy_never_vanishes hν hu hD h0 t ht, Jacobs.Geometry.Agmon.grad_pos_along hν hu hD h0 ht⟩

lemma prod_rate (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t θ : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) (hθ : 0 < θ) (h : total (u t) * gradSq (u t) ≤ θ ^ 4 * P1 ν) :
    total (u t) * stretching (u t) - ν * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2)
      < -((1 - θ) * ν * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2)) := by
  have c := cls_along hν hu hD ht
  have p := pos_along hν hu hD h0 ht
  have q := lt_of_le_of_lt (le_abs_self _) (production c p.1 p.2 hν hθ h)
  linarith

theorem product_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a θ : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : total (u a) * gradSq (u a) ≤ θ ^ 4 * P1 ν) :
    ∀ t ∈ Icc a T, total (u t) * gradSq (u t) ≤ θ ^ 4 * P1 ν := by
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have xI : ∀ x ∈ Ico a T, x ∈ Ico (0:ℝ) T := fun x hx => ⟨ha.1.trans hx.1, hx.2⟩
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => total (u s) * gradSq (u s))
    (f' := fun x => 2 * (total (u x) * stretching (u x) - ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2)))
    (a := a) (b := T) (B := fun _ => θ ^ 4 * P1 ν) (B' := fun _ => 0)
    ((prod_cont hν hu hD hT).mono sub) (fun x hx => prod_right hν hu hD (xI x hx)) h continuousOn_const
    (fun x _ => hasDerivWithinAt_const x (Ici x) (θ ^ 4 * P1 ν)) (by
      intro x hx hxe
      have xc : x ∈ Icc (0:ℝ) T := ⟨(xI x hx).1, hx.2.le⟩
      have r := prod_rate hν hu hD h0 xc hθ (le_of_eq hxe)
      have p := pos_along hν hu hD h0 xc
      have nn : 0 ≤ (1 - θ) * ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) hν.le)
          (add_nonneg (mul_nonneg p.1.le (lapSq_nn _)) (sq_nonneg _))
      show 2 * (total (u x) * stretching (u x)
        - ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2)) < 0
      linarith)
  exact fun t ht => key ht

theorem product_strictAnti (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) (h : total u₀ * gradSq u₀ ≤ P1 ν) :
    StrictAntiOn (fun s => total (u s) * gradSq (u s)) (Icc 0 T) := by
  have zI : (0:ℝ) ∈ Icc (0:ℝ) T := left_mem_Icc.2 hT
  have inv := product_le hν hu hD h0 hT zI one_pos le_rfl (by rw [hu.initial, one_pow, one_mul]; exact h)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) (prod_cont hν hu hD hT) fun t ht => ?_
  rw [interior_Icc] at ht
  have tI := Ioo_subset_Icc_self ht
  have d := (total_deriv hν hu hD ht).mul (gradSq_deriv hν hu hD ht)
  have d' : HasDerivAt (fun s => total (u s) * gradSq (u s))
      (2 * (total (u t) * stretching (u t) - ν * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2))) t := by
    refine d.congr_deriv ?_
    ring
  rw [d'.deriv]
  have r := prod_rate hν hu hD h0 tI one_pos (inv t tI)
  rw [sub_self, zero_mul, zero_mul, neg_zero] at r
  linarith

theorem product_antitone_from (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) {a θ : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : total (u a) * gradSq (u a) ≤ θ ^ 4 * P1 ν) :
    AntitoneOn (fun s => total (u s) * gradSq (u s)) (Icc a T) := by
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have inv := product_le hν hu hD h0 hT ha hθ hθ1 h
  refine antitoneOn_of_deriv_nonpos (convex_Icc a T) ((prod_cont hν hu hD hT).mono sub) (fun t ht => ?_)
    (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    exact ((total_deriv hν hu hD tI).mul (gradSq_deriv hν hu hD tI)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    have tc := Ioo_subset_Icc_self tI
    have d' : HasDerivAt (fun s => total (u s) * gradSq (u s))
        (2 * (total (u t) * stretching (u t) - ν * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2))) t := by
      refine ((total_deriv hν hu hD tI).mul (gradSq_deriv hν hu hD tI)).congr_deriv ?_
      ring
    rw [d'.deriv]
    have i := inv t (Ioo_subset_Icc_self ht)
    have r := prod_rate hν hu hD h0 tc hθ i
    have p := pos_along hν hu hD h0 tc
    have nn : 0 ≤ (1 - θ) * ν * (total (u t) * lapSq (u t) + gradSq (u t) ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hν.le)
        (add_nonneg (mul_nonneg p.1.le (lapSq_nn _)) (sq_nonneg _))
    linarith

def Gb (θ : ℝ) : ℝ := max 1 ((16 * θ ^ 4) ^ (1 / (2 * (1 - θ))))

lemma one_le_Gb (θ : ℝ) : 1 ≤ Gb θ := le_max_left _ _

lemma grad_antitone (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (h : total (u a) * gradSq (u a) ≤ (1/2) ^ 4 * P1 ν) :
    AntitoneOn (fun s => gradSq (u s)) (Icc a T) := by
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have inv := product_le hν hu hD h0 hT ha (by norm_num : (0:ℝ) < 1/2) (by norm_num) h
  refine antitoneOn_of_deriv_nonpos (convex_Icc a T) ((gradSq_cont hu).mono sub) (fun t ht => ?_)
    (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    exact (gradSq_deriv hν hu hD tI).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    have tc := Ioo_subset_Icc_self tI
    rw [(gradSq_deriv hν hu hD tI).deriv]
    have p := pos_along hν hu hD h0 tc
    have c := cls_along hν hu hD tc
    have q := lt_of_le_of_lt (le_abs_self _)
      (production c p.1 p.2 hν (by norm_num : (0:ℝ) < 1/2) (inv t (Ioo_subset_Icc_self ht)))
    have cs : gradSq (u t) ^ 2 ≤ total (u t) * lapSq (u t) :=
      (E37P20.field_balanced c.h3 c.div c.real c.mean).2
    have m := mul_le_mul_of_nonneg_left cs (show 0 ≤ ν / 2 by linarith)
    have : total (u t) * stretching (u t) ≤ total (u t) * (ν * lapSq (u t)) := by
      nlinarith
    have := le_of_mul_le_mul_left this p.1
    linarith

theorem grad_bound (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a θ : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hθ : 0 < θ) (hθ1 : θ < 1)
    (h : total (u a) * gradSq (u a) ≤ θ ^ 4 * P1 ν) :
    ∀ t ∈ Icc a T, gradSq (u t) ≤ gradSq (u a) * Gb θ := by
  intro t ht
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have tI := sub ht
  have pa := pos_along hν hu hD h0 ha
  have G0 := pa.2.le
  by_cases hs : θ ≤ 1/2
  · have h' : total (u a) * gradSq (u a) ≤ (1/2) ^ 4 * P1 ν :=
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le hs 4) (P1_pos hν).le)
    have m := grad_antitone hν hu hD h0 hT ha h' (left_mem_Icc.2 ha.2) ht ht.1
    exact m.trans (le_mul_of_one_le_right G0 (one_le_Gb θ))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * (1 - θ) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have big : 1 ≤ 16 * θ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (not_le.1 hs).le 4
    norm_num at this
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (16 * θ ^ 4) ^ (1 / κ) := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; exact Real.one_le_rpow big (by positivity)
  have M0 : 0 < M := lt_of_lt_of_le one_pos M1
  have MGb : M ≤ Gb θ := by
    unfold Gb
    rw [hM, hκ]
    exact le_max_right _ _
  have inv := product_le hν hu hD h0 hT ha hθ hθ1.le h

  have eC := total_cont hν hu hD hT
  have epos : ∀ x ∈ Icc a T, 0 < total (u x) := fun x hx => (pos_along hν hu hD h0 (sub hx)).1
  have anti : AntitoneOn (fun s => total (u s) * gradSq (u s) * total (u s) ^ (-κ)) (Icc a T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a T)
      (((prod_cont hν hu hD hT).mono sub).mul
        ((eC.mono sub).rpow_const fun x hx => Or.inl (epos x hx).ne')) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have xI : x ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 hx.1, hx.2⟩
      have d := ((total_deriv hν hu hD xI).mul (gradSq_deriv hν hu hD xI)).mul
        ((total_deriv hν hu hD xI).rpow_const (p := -κ) (Or.inl (epos x (Ioo_subset_Icc_self hx)).ne'))
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have xI : x ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 hx.1, hx.2⟩
      have xc := Ioo_subset_Icc_self hx
      have ex := epos x xc
      have d := ((total_deriv hν hu hD xI).mul (gradSq_deriv hν hu hD xI)).mul
        ((total_deriv hν hu hD xI).rpow_const (p := -κ) (Or.inl ex.ne'))
      have d' : HasDerivAt (fun s => total (u s) * gradSq (u s) * total (u s) ^ (-κ))
          (2 * total (u x) ^ (-κ - 1) * (total (u x) * (total (u x) * stretching (u x)
              - ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2))
            + κ * ν * (total (u x) * gradSq (u x) ^ 2))) x := by
        refine d.congr_deriv ?_
        have ep : total (u x) ^ (-κ) = total (u x) ^ (-κ - 1) * total (u x) := by
          have h := Real.rpow_add ex (-κ - 1) 1
          rw [Real.rpow_one] at h
          rw [← h]; congr 1; ring
        simp only [Pi.mul_apply]
        rw [ep]
        ring
      rw [d'.deriv]
      have r := prod_rate hν hu hD h0 (sub xc) hθ (inv x xc)
      have c := cls_along hν hu hD (sub xc)
      have cs : gradSq (u x) ^ 2 ≤ total (u x) * lapSq (u x) :=
        (E37P20.field_balanced c.h3 c.div c.real c.mean).2
      have w : (1 - θ) * ν * (2 * gradSq (u x) ^ 2)
          ≤ (1 - θ) * ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hν.le)
      have X : total (u x) * stretching (u x) - ν * (total (u x) * lapSq (u x) + gradSq (u x) ^ 2)
          ≤ -(κ * ν * gradSq (u x) ^ 2) := by
        have e : (1 - θ) * ν * (2 * gradSq (u x) ^ 2) = κ * ν * gradSq (u x) ^ 2 := by rw [hκ]; ring
        linarith
      have Y := mul_le_mul_of_nonneg_left X ex.le
      refine mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le (Real.rpow_nonneg ex.le _)) ?_
      have e : total (u x) * -(κ * ν * gradSq (u x) ^ 2) = -(κ * ν * (total (u x) * gradSq (u x) ^ 2)) := by
        ring
      linarith
  have ea := pa.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = total (u a) / M := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact div_pos ea M0
  have before : ∀ s ∈ Icc a T, c ≤ total (u s) → gradSq (u s) ≤ gradSq (u a) * M := by
    intro s hs hcs
    have am : total (u s) * gradSq (u s) ≤ total (u a) * gradSq (u a) :=
      product_antitone_from hν hu hD h0 hT ha hθ hθ1.le h (left_mem_Icc.2 ha.2) hs hs.1
    have es := epos s hs
    have l : c * gradSq (u s) ≤ total (u a) * gradSq (u a) :=
      (mul_le_mul_of_nonneg_right hcs (pos_along hν hu hD h0 (sub hs)).2.le).trans am
    have e : total (u a) * gradSq (u a) = c * (gradSq (u a) * M) := by
      rw [hc]
      have := M0.ne'
      field_simp
    rw [e] at l
    exact le_of_mul_le_mul_left l c0
  have cle : c ≤ total (u a) := by
    rw [hc]; exact div_le_self ea.le M1
  by_cases hct : c ≤ total (u t)
  · exact (before t ht hct).trans (mul_le_mul_of_nonneg_left MGb G0)
  have sub2 : Icc a t ⊆ Icc a T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨t2, ht2, e2⟩ : c ∈ (fun s => total (u s)) '' Icc a t :=
    intermediate_value_Icc' ht.1 (eC.mono (sub2.trans sub)) ⟨(not_le.1 hct).le, cle⟩
  have t2T : t2 ∈ Icc a T := sub2 ht2
  replace e2 : total (u t2) = c := e2
  have a2 := anti (left_mem_Icc.2 ha.2) t2T t2T.1
  simp only at a2
  rw [e2] at a2
  have ratio : c ^ (-κ) = total (u a) ^ (-κ) * (16 * θ ^ 4) := by
    have Mk : M ^ κ = 16 * θ ^ 4 := by
      rw [hM, ← Real.rpow_mul (le_trans zero_le_one big), one_div_mul_cancel κ0.ne', Real.rpow_one]
    rw [hc, Real.div_rpow ea.le M0.le, Real.rpow_neg M0.le, Mk, div_eq_mul_inv, inv_inv]
  have small : total (u t2) * gradSq (u t2) ≤ (1/2) ^ 4 * P1 ν := by
    rw [e2]
    rw [ratio] at a2
    have ak : 0 < total (u a) ^ (-κ) := Real.rpow_pos_of_pos ea _
    have b : (c * gradSq (u t2) * (16 * θ ^ 4)) * total (u a) ^ (-κ)
        ≤ (total (u a) * gradSq (u a)) * total (u a) ^ (-κ) := by
      refine le_trans (le_of_eq ?_) a2
      ring
    have d := (le_of_mul_le_mul_right b ak).trans h
    have q4 : 0 < θ ^ 4 := pow_pos hθ 4
    have d' : (c * gradSq (u t2) * 16) * θ ^ 4 ≤ P1 ν * θ ^ 4 := by
      refine le_trans (le_of_eq ?_) (d.trans (le_of_eq (mul_comm _ _)))
      ring
    have := le_of_mul_le_mul_right d' q4
    norm_num
    linarith
  have m := grad_antitone hν hu hD h0 hT (sub t2T) small (left_mem_Icc.2 t2T.2) ⟨ht2.2, ht.2⟩ ht2.2
  have b := before t2 t2T (le_of_eq e2.symm)
  exact (m.trans b).trans (mul_le_mul_of_nonneg_left MGb G0)

end Jacobs.Geometry.Centred

#print axioms Jacobs.Geometry.Centred.production
#print axioms Jacobs.Geometry.Centred.product_strictAnti
#print axioms Jacobs.Geometry.Centred.grad_bound
