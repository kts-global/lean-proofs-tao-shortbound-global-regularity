import E37P35_Near_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.Duration (Planar pj sol_planar mild_pj)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Near

variable {ν T : ℝ} {u₀ a f g : Field} {u U : ℝ → Field}

def Msp (ν : ℝ) (a : Field) : ℝ :=
  gradSq (pj a) + gradSq (wp a) * Real.exp (gradSq (pj a) / (8 * π ^ 2 * ν ^ 2))

lemma Msp_nonneg (ν : ℝ) (a : Field) : 0 ≤ Msp ν a :=
  add_nonneg (gradSq_nonneg' _) (mul_nonneg (gradSq_nonneg' _) (Real.exp_pos _).le)

theorem planar_split (hν : 0 < ν) (D : Data a) (pl : Planar a) (hu : MildSolution 2 ν T a u)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) + ν * (∫ s in (0:ℝ)..t, lapSq (u s)) ≤ Msp ν a := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have π0 := Real.pi_pos
  set κ : ℝ := 1 / (8 * π ^ 2 * ν ^ 2) with hκ
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hp : MildSolution 2 ν T (pj a) (fun s => pj (u s)) :=
    mild_pj (by norm_num) hu (sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu pl)
  have Dp := data_pj D pl
  set G : ℝ → ℝ := fun s => gradSq (u s) with hG
  set Gh : ℝ → ℝ := fun s => gradSq (pj (u s)) with hGh
  set H : ℝ → ℝ := fun s => lapSq (u s) with hH
  have cG : ContinuousOn G (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont hν hu D
  have cGh : ContinuousOn Gh (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont hν hp Dp
  have cH : ContinuousOn H (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hu D 2
  have hHint : ∀ s ∈ Icc (0:ℝ) T, IntervalIntegrable H volume 0 s := fun s hs =>
    (cH.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have cI : ContinuousOn (fun s => ∫ r in (0:ℝ)..s, H r) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hHint T (right_mem_Icc.2 hT))
      (left_mem_uIcc)
    rwa [uIcc_of_le hT] at this
  set Ψ : ℝ → ℝ := fun s => (G s - Gh s) * Real.exp (κ * Gh s) + Gh s + ν * ∫ r in (0:ℝ)..s, H r with hΨ
  have anti : AntitoneOn Ψ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => ((2 * stretching (u s) - 2 * ν * lapSq (u s)) - (-(2 * ν * lapSq (pj (u s))))) *
            Real.exp (κ * Gh s)
          + (G s - Gh s) * (Real.exp (κ * Gh s) * (κ * (-(2 * ν * lapSq (pj (u s))))))
          + (-(2 * ν * lapSq (pj (u s)))) + ν * H s)
      (convex_Icc _ _)
      (((cG.sub cGh).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul cGh))).add cGh |>.add
        (continuousOn_const.mul cI)) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs ⊢
      have hs' := Ioo_subset_Icc_self hs
      have d1 : HasDerivAt G (2 * stretching (u s) - 2 * ν * lapSq (u s)) s :=
        ((Jacobs.Geometry.Moments.balances hν hu D hs').2.1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have d2 : HasDerivAt Gh (-(2 * ν * lapSq (pj (u s)))) s := by
        have q := ((Jacobs.Geometry.Moments.balances hν hp Dp hs').2.1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have z : stretching (pj (u s)) = 0 :=
          stretch_2D (sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu pl s hs')
        rw [z] at q
        refine q.congr_deriv (by ring)
      have d3 : HasDerivAt (fun r => ∫ x in (0:ℝ)..r, H x) (H s) s :=
        intervalIntegral.integral_hasDerivAt_right (hHint s hs')
          ((cH.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (cH.continuousAt (Icc_mem_nhds hs.1 hs.2))
      exact ((((d1.sub d2).mul (d2.const_mul κ).exp).add d2).add (d3.const_mul ν)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs' := Ioo_subset_Icc_self hs
      have c := cls_sol hν hu D hs'
      have pls := sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu pl s hs'
      have c2 : InHs 2 (u s) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) c.h3
      have gs : G s - Gh s = gradSq (wp (u s)) := by
        simp only [hG, hGh]; rw [grad_split c2]; ring
      have ls : lapSq (u s) = lapSq (pj (u s)) + lapSq (wp (u s)) := lap_split c2
      have st := stretch_planar c pls
      have l1 := l1_le_lap (inHs_pj c2) (by funext e; simp [Jacobs.Geometry.Duration.pj, c.mean])
      have A0 : 0 ≤ ∑' j, amp (pj (u s)) j := tsum_nonneg (amp_nn _)
      set A := ∑' j, amp (pj (u s)) j with hA
      set w := gradSq (wp (u s)) with hw
      set Hw := lapSq (wp (u s)) with hHw
      set Hh := lapSq (pj (u s)) with hHh
      have w0 : 0 ≤ w := gradSq_nonneg' _
      have Hw0 : 0 ≤ Hw := lapSq_nonneg' _
      have Hh0 : 0 ≤ Hh := lapSq_nonneg' _
      have S : 2 * stretching (u s) ≤ ν * Hw + A ^ 2 * w / ν := by
        have q1 := (le_abs_self _).trans st
        have q2 : 2 * (A * Real.sqrt w) * Real.sqrt Hw ≤ ν * Hw + A ^ 2 * w / ν := by
          have key : 0 ≤ (ν * Real.sqrt Hw - A * Real.sqrt w) ^ 2 := sq_nonneg _
          have e1 : Real.sqrt Hw ^ 2 = Hw := Real.sq_sqrt Hw0
          have e2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt w0
          have e3 : (ν * Real.sqrt Hw - A * Real.sqrt w) ^ 2
              = ν ^ 2 * Hw + A ^ 2 * w - 2 * ν * (A * Real.sqrt w) * Real.sqrt Hw := by
            linear_combination ν ^ 2 * e1 + A ^ 2 * e2
          rw [e3] at key
          have e4 : ν * Hw + A ^ 2 * w / ν = (ν ^ 2 * Hw + A ^ 2 * w) / ν := by
            field_simp
          rw [e4, le_div_iff₀ hν]
          nlinarith
        nlinarith
      have A2 : A ^ 2 * w / ν ≤ Hh * w / (4 * π ^ 2 * ν) := by
        have := mul_le_mul_of_nonneg_right l1 w0
        have := div_le_div_of_nonneg_right this hν.le
        refine this.trans (le_of_eq ?_)
        field_simp
      have kk : κ * (2 * ν) = 1 / (4 * π ^ 2 * ν) := by
        rw [hκ]; field_simp; ring
      have e1le : 1 ≤ Real.exp (κ * Gh s) := Real.one_le_exp (mul_nonneg κ0 (gradSq_nonneg' _))
      set E := Real.exp (κ * Gh s) with hE
      have main : (2 * stretching (u s) - 2 * ν * lapSq (u s)) - (-(2 * ν * Hh))
          + (G s - Gh s) * (κ * (-(2 * ν * Hh))) ≤ -(ν * Hw) := by
        rw [gs, ls]
        have e : w * (κ * (-(2 * ν * Hh))) = -(Hh * w / (4 * π ^ 2 * ν)) := by
          have : w * (κ * (-(2 * ν * Hh))) = -((κ * (2 * ν)) * (Hh * w)) := by ring
          rw [this, kk]; ring
        rw [e]
        linarith
      have prod := mul_le_mul_of_nonneg_right main (show 0 ≤ E by linarith)
      have big : ν * Hw ≤ ν * Hw * E := le_mul_of_one_le_right (mul_nonneg hν.le Hw0) e1le
      have HsH : H s = Hh + Hw := ls
      have hHhν : 0 ≤ ν * Hh := mul_nonneg hν.le Hh0
      have expand : ((2 * stretching (u s) - 2 * ν * lapSq (u s)) - (-(2 * ν * Hh))) * E
          + (G s - Gh s) * (E * (κ * (-(2 * ν * Hh))))
          = ((2 * stretching (u s) - 2 * ν * lapSq (u s)) - (-(2 * ν * Hh))
              + (G s - Gh s) * (κ * (-(2 * ν * Hh)))) * E := by ring
      rw [expand, HsH]
      nlinarith
  have m := anti (left_mem_Icc.2 hT) ht ht.1
  have u0 : u 0 = a := hu.initial
  have a2 : InHs 2 a := D.smooth 2
  have P0 : Ψ 0 = gradSq (wp a) * Real.exp (κ * gradSq (pj a)) + gradSq (pj a) := by
    simp only [hΨ, hG, hGh, u0, intervalIntegral.integral_same, mul_zero, add_zero]
    rw [grad_split a2]; ring
  have eM : Msp ν a = Ψ 0 := by
    rw [P0]
    have e : gradSq (pj a) / (8 * π ^ 2 * ν ^ 2) = κ * gradSq (pj a) := by rw [hκ]; ring
    unfold Msp; rw [e]; ring
  have ct := cls_sol hν hu D ht
  have c2 : InHs 2 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) ct.h3
  have gs : G t = gradSq (pj (u t)) + gradSq (wp (u t)) := grad_split c2
  have E1 : 1 ≤ Real.exp (κ * Gh t) := Real.one_le_exp (mul_nonneg κ0 (gradSq_nonneg' _))
  have w0 : 0 ≤ G t - Gh t := by
    have : G t - Gh t = gradSq (wp (u t)) := by rw [gs]; simp only [hGh]; ring
    rw [this]; exact gradSq_nonneg' _
  have ge : G t - Gh t ≤ (G t - Gh t) * Real.exp (κ * Gh t) := le_mul_of_one_le_right w0 E1
  have low : G t + ν * ∫ r in (0:ℝ)..t, H r ≤ Ψ t := by
    simp only [hΨ]; linarith
  show G t + ν * (∫ r in (0:ℝ)..t, H r) ≤ Msp ν a
  rw [eM]
  exact low.trans m

lemma Msp_le_Mb (ν : ℝ) (h : InHs 2 a) : Msp ν a ≤ Mb ν (gradSq a) := by
  have split := grad_split h
  have gp0 := gradSq_nonneg' (pj a)
  have gw0 := gradSq_nonneg' (wp a)
  have k0 : (0:ℝ) ≤ 8 * π ^ 2 * ν ^ 2 := by positivity
  have e1 : Real.exp (gradSq (pj a) / (8 * π ^ 2 * ν ^ 2)) ≤ Real.exp (gradSq a / (8 * π ^ 2 * ν ^ 2)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) k0)
  have e2 : 1 ≤ Real.exp (gradSq a / (8 * π ^ 2 * ν ^ 2)) :=
    Real.one_le_exp (div_nonneg (gradSq_nonneg' _) k0)
  have q1 := mul_le_mul_of_nonneg_left e1 gw0
  have q2 := le_mul_of_one_le_right gp0 e2
  have e3 : gradSq a * Real.exp (gradSq a / (8 * π ^ 2 * ν ^ 2))
      = gradSq (pj a) * Real.exp (gradSq a / (8 * π ^ 2 * ν ^ 2))
        + gradSq (wp a) * Real.exp (gradSq a / (8 * π ^ 2 * ν ^ 2)) := by
    rw [← add_mul, ← split]
  unfold Msp Mb
  rw [e3]; linarith

lemma grad_zero : gradSq (0 : Field) = 0 := by
  simp [gradSq, modeE]

lemma Msp_third (ν : ℝ) (h : InHs 2 a) (z : pj a = 0) : Msp ν a = gradSq a := by
  unfold Msp
  rw [grad_split h, z, grad_zero]; simp

theorem planar_global_split (hν : 0 < ν) (D : Data a) (pl : Planar a) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ Msp ν a := by
  obtain ⟨u, sol, _⟩ := planar_global hν D pl
  refine ⟨u, sol, fun t ht => ?_⟩
  have h := planar_split hν D pl (sol t ht) (t := t) ⟨ht, le_rfl⟩
  have : 0 ≤ ν * ∫ s in (0:ℝ)..t, lapSq (u s) :=
    mul_nonneg hν.le (intervalIntegral.integral_nonneg ht fun r _ => lapSq_nonneg' _)
  linarith

def cf (ν : ℝ) (f : Field) : ℝ :=
  lapSq f / (2 * π ^ 2 * ν) + 27 * gradSq f ^ 2 / (8 * π ^ 2 * ν ^ 3)

lemma cf_cont (hν : 0 < ν) (hU : MildSolution 2 ν T a U) (Da : Data a) :
    ContinuousOn (fun s => cf ν (U s)) (Icc 0 T) := by
  have cG : ContinuousOn (fun s => gradSq (U s)) (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont hν hU Da
  have cH : ContinuousOn (fun s => lapSq (U s)) (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hU Da 2
  exact (cH.div_const _).add ((continuousOn_const.mul (cG.pow 2)).div_const _)

set_option maxHeartbeats 1000000 in

theorem near_bound_int (hν : 0 < ν) (D : Data u₀) (Da : Data a)
    (hu : MildSolution 2 ν T u₀ u) (hU : MildSolution 2 ν T a U) {κ : ℝ}
    (hκ : ∀ s ∈ Icc (0:ℝ) T, ∫ r in (0:ℝ)..s, cf ν (U r) ≤ κ)
    (small : gradSq (u₀ - a) * Real.exp κ < π ^ 2 * ν ^ 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t - U t) < π ^ 2 * ν ^ 2 := by
  have π0 := Real.pi_pos
  have hT : 0 ≤ T := ht.1.trans ht.2
  set θ : ℝ := π ^ 2 * ν ^ 2 with hθ
  set Gv : ℝ → ℝ := fun s => gradSq (u s - U s) with hGv
  set c : ℝ → ℝ := fun s => cf ν (U s) with hc
  obtain ⟨cG, dG⟩ := diff_deriv hν hu hU D Da
  have cc : ContinuousOn c (Icc 0 T) := cf_cont hν hU Da
  have cint : ∀ s ∈ Icc (0:ℝ) T, IntervalIntegrable c volume 0 s := fun s hs =>
    (cc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have cI : ContinuousOn (fun s => ∫ r in (0:ℝ)..s, c r) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (cint T (right_mem_Icc.2 hT))
      (left_mem_uIcc)
    rwa [uIcc_of_le hT] at this
  have G0 : Gv 0 = gradSq (u₀ - a) := by simp only [hGv, hu.initial, hU.initial]
  have κ0 : 0 ≤ κ := by
    have := hκ 0 (left_mem_Icc.2 hT)
    rwa [intervalIntegral.integral_same] at this
  have expK : 1 ≤ Real.exp κ := Real.one_le_exp κ0
  have start : Gv 0 < θ := by
    rw [G0]
    exact lt_of_le_of_lt (le_mul_of_one_le_right (gradSq_nonneg' _) expK) small
  by_contra bad
  rw [not_lt] at bad
  set S : Set ℝ := Icc 0 T ∩ Gv ⁻¹' Ici θ with hS
  have Sc : IsClosed S := cG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have Sne : S.Nonempty := ⟨t, ht, bad⟩
  have Sb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have mem := Sc.csInf_mem Sne Sb
  set τ := sInf S with hτ
  have τI : τ ∈ Icc (0:ℝ) T := mem.1
  have τθ : θ ≤ Gv τ := mem.2
  have below : ∀ s ∈ Ico (0:ℝ) τ, Gv s < θ := by
    intro s hs
    by_contra c'
    rw [not_lt] at c'
    have : τ ≤ s := csInf_le Sb ⟨⟨hs.1, hs.2.le.trans τI.2⟩, c'⟩
    exact absurd hs.2 (not_lt.2 this)
  have sub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl τI.2
  set Φ : ℝ → ℝ := fun s => Gv s * Real.exp (-(∫ r in (0:ℝ)..s, c r)) with hΦ
  have anti : AntitoneOn Φ (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => (-(2 * ν) * lapSq (u s - U s)
          - 2 * ∑' k, waveSq k * (∑ e, star ((u s - U s) k e) * (nonlin (u s) k e - nonlin (U s) k e)).re) *
            Real.exp (-(∫ r in (0:ℝ)..s, c r))
          + Gv s * (Real.exp (-(∫ r in (0:ℝ)..s, c r)) * -(c s)))
      (convex_Icc _ _)
      ((cG.mono sub).mul (Real.continuous_exp.comp_continuousOn (cI.neg.mono sub)))
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs ⊢
      have sT : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 τI.2⟩
      have sI := Ioo_subset_Icc_self sT
      have d3 : HasDerivAt (fun r => ∫ x in (0:ℝ)..r, c x) (c s) s :=
        intervalIntegral.integral_hasDerivAt_right (cint s sI)
          ((cc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s sT)
          (cc.continuousAt (Icc_mem_nhds sT.1 sT.2))
      exact ((dG s sT).mul d3.neg.exp).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have sT : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 τI.2⟩
      have sI := Ioo_subset_Icc_self sT
      have gs : Gv s ≤ θ := (below s ⟨hs.1.le, hs.2⟩).le
      have hp : InHs 2 (U s) := hU.inHs s sI
      have hv : InHs 2 (u s - U s) := Jacobs.Geometry.Moments.inHs_sub (hu.inHs s sI) (hU.inHs s sI)
      have p0 : U s 0 = 0 := mean_along hU Da.mean sI
      have v0 : (u s - U s) 0 = 0 := by
        rw [Pi.sub_apply, mean_along hu D.mean sI, p0, sub_zero]
      have q := diff_le hν hp p0 hv v0 (by rw [← hθ]; exact gs)
      have eu : U s + (u s - U s) = u s := by abel
      rw [eu] at q
      have key := q.trans (le_of_eq (show _ = c s * gradSq (u s - U s) from rfl))
      have E0 := (Real.exp_pos (-(∫ r in (0:ℝ)..s, c r))).le
      have fin := mul_le_mul_of_nonneg_right key E0
      have eG : gradSq (u s - U s) = Gv s := rfl
      rw [eG] at fin
      nlinarith
  have m := anti (left_mem_Icc.2 τI.1) (right_mem_Icc.2 τI.1) τI.1
  have Φ0 : Φ 0 = Gv 0 := by simp [hΦ]
  rw [Φ0, G0] at m
  have total : ∫ r in (0:ℝ)..τ, c r ≤ κ := hκ τ τI
  have E1 : Real.exp (∫ r in (0:ℝ)..τ, c r) ≤ Real.exp κ := Real.exp_le_exp.2 total
  have inv : Real.exp (-(∫ r in (0:ℝ)..τ, c r)) * Real.exp (∫ r in (0:ℝ)..τ, c r) = 1 := by
    rw [← Real.exp_add]; simp
  have m2 := mul_le_mul_of_nonneg_right m (Real.exp_pos (∫ r in (0:ℝ)..τ, c r)).le
  simp only [hΦ] at m2
  rw [mul_assoc, inv, mul_one] at m2
  have m3 := m2.trans (mul_le_mul_of_nonneg_left E1 (gradSq_nonneg' _))
  exact absurd (lt_of_le_of_lt (τθ.trans m3) small) (lt_irrefl _)

set_option maxHeartbeats 1000000 in

theorem near_global_int (hν : 0 < ν) (D : Data u₀) (Da : Data a)
    (Usol : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a U) {κ B : ℝ}
    (hκ : ∀ s : ℝ, 0 ≤ s → ∫ r in (0:ℝ)..s, cf ν (U r) ≤ κ)
    (hB : ∀ s : ℝ, 0 ≤ s → gradSq (U s) ≤ B)
    (small : gradSq (u₀ - a) * Real.exp κ < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * B + 2 * (π ^ 2 * ν ^ 2) := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    u₀ (D.smooth 2) D.div
  have bound : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u → gradSq (u T) ≤ 2 * B + 2 * (π ^ 2 * ν ^ 2) := by
    intro T hT hu
    have v := near_bound_int hν D Da hu (Usol T hT) (fun s hs => hκ s hs.1) small (t := T) ⟨hT, le_rfl⟩
    have bU := hB T hT
    have h1 : InHs 2 (U T) := (Usol T hT).inHs T ⟨hT, le_rfl⟩
    have h2 : InHs 2 (u T - U T) :=
      Jacobs.Geometry.Moments.inHs_sub (hu.inHs T ⟨hT, le_rfl⟩) h1
    have le : gradSq (u T) ≤ 2 * gradSq (U T) + 2 * gradSq (u T - U T) := by
      unfold gradSq
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_grad h1).mul_left 2).tsum_add ((summable_grad h2).mul_left 2)]
      refine (summable_grad (hu.inHs T ⟨hT, le_rfl⟩)).tsum_le_tsum (fun k => ?_)
        (((summable_grad h1).mul_left 2).add ((summable_grad h2).mul_left 2))
      have m : modeE (u T) k ≤ 2 * modeE (U T) k + 2 * modeE (u T - U T) k := by
        unfold modeE
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        have t : ‖u T k c‖ ≤ ‖U T k c‖ + ‖(u T - U T) k c‖ := by
          have e : u T k c = U T k c + (u T - U T) k c := by
            rw [Pi.sub_apply, Pi.sub_apply]; ring
          rw [e]; exact norm_add_le _ _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖U T k c‖ - ‖(u T - U T) k c‖)]
      have := mul_le_mul_of_nonneg_left m (Jacobs.Geometry.Agmon.waveSq_nn k)
      nlinarith
    linarith
  have sol : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
    intro T hT
    by_cases htop : Tstar = ⊤
    · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
    exfalso
    refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
      (2 * B + 2 * (π ^ 2 * ν ^ 2)) fun t t0 tlt => ?_
    exact bound t t0 (hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt))
  exact ⟨u, sol, fun t ht => bound t ht (sol t ht)⟩

lemma cf_int_le (hν : 0 < ν) (hU : MildSolution 2 ν T a U) (Da : Data a) {M : ℝ} (M0 : 0 ≤ M)
    (hG : ∀ s ∈ Icc (0:ℝ) T, gradSq (U s) ≤ M)
    (hH : ∀ s ∈ Icc (0:ℝ) T, ν * ∫ r in (0:ℝ)..s, lapSq (U r) ≤ M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    ∫ r in (0:ℝ)..s, cf ν (U r)
      ≤ M / (π ^ 2 * ν ^ 2) / 2 + 27 * (M / (π ^ 2 * ν ^ 2)) ^ 2 / 32 := by
  have π0 := Real.pi_pos
  set Cs : ℝ := 1 / (2 * π ^ 2 * ν) + 27 * M / (32 * π ^ 4 * ν ^ 3) with hCs
  have Cs0 : 0 ≤ Cs := by rw [hCs]; positivity
  have sub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have cH : ContinuousOn (fun r => lapSq (U r)) (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hU Da 2
  have i1 : IntervalIntegrable (fun r => cf ν (U r)) volume 0 s :=
    ((cf_cont hν hU Da).mono sub).intervalIntegrable_of_Icc hs.1
  have i2 : IntervalIntegrable (fun r => Cs * lapSq (U r)) volume 0 s :=
    ((continuousOn_const.mul cH).mono sub).intervalIntegrable_of_Icc hs.1
  have pt : ∀ r ∈ Icc (0:ℝ) s, cf ν (U r) ≤ Cs * lapSq (U r) := by
    intro r hr
    have rT := sub hr
    have hp : InHs 2 (U r) := hU.inHs r rT
    have bU := hG r rT
    have gl := grad_le_lap hp
    have GU0 := gradSq_nonneg' (U r)
    have sq : gradSq (U r) ^ 2 ≤ M * (lapSq (U r) / (4 * π ^ 2)) := by
      have h4 : gradSq (U r) ≤ lapSq (U r) / (4 * π ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [_root_.sq]
      exact mul_le_mul bU h4 GU0 M0
    have h5 : 27 * gradSq (U r) ^ 2 / (8 * π ^ 2 * ν ^ 3) ≤ 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U r) := by
      have := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 27 / (8 * π ^ 2 * ν ^ 3) by positivity)
      have e1 : 27 * gradSq (U r) ^ 2 / (8 * π ^ 2 * ν ^ 3)
          = 27 / (8 * π ^ 2 * ν ^ 3) * gradSq (U r) ^ 2 := by ring
      have e2 : 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U r)
          = 27 / (8 * π ^ 2 * ν ^ 3) * (M * (lapSq (U r) / (4 * π ^ 2))) := by
        field_simp; ring
      rw [e1, e2]; exact this
    have e3 : Cs * lapSq (U r)
        = lapSq (U r) / (2 * π ^ 2 * ν) + 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U r) := by
      rw [hCs]; ring
    unfold cf
    rw [e3]; linarith
  have q := intervalIntegral.integral_mono_on hs.1 i1 i2 pt
  rw [intervalIntegral.integral_const_mul] at q
  have I : ∫ r in (0:ℝ)..s, lapSq (U r) ≤ M / ν := by
    rw [le_div_iff₀ hν, mul_comm]; exact hH s hs
  refine q.trans ((mul_le_mul_of_nonneg_left I Cs0).trans (le_of_eq ?_))
  rw [hCs]; field_simp; try ring

def Xs (ν : ℝ) (a : Field) : ℝ := Msp ν a / (π ^ 2 * ν ^ 2)

def Ks (ν : ℝ) (a : Field) : ℝ := Xs ν a / 2 + 27 * Xs ν a ^ 2 / 32

lemma Ks_le_Kb (ν : ℝ) (h : InHs 2 a) : Ks ν a ≤ Kb ν (gradSq a) := by
  have x : Xs ν a ≤ Xb ν (gradSq a) := div_le_div_of_nonneg_right (Msp_le_Mb ν h) (by positivity)
  have x0 : 0 ≤ Xs ν a := div_nonneg (Msp_nonneg ν a) (by positivity)
  unfold Ks Kb
  have s := pow_le_pow_left₀ x0 x 2
  linarith

theorem near_global_split (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a)
    (small : gradSq (u₀ - a) * Real.exp (Ks ν a) < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * Msp ν a + 2 * (π ^ 2 * ν ^ 2) := by
  obtain ⟨U, Usol, Ub⟩ := planar_global_split hν Da pl
  refine near_global_int hν D Da Usol (κ := Ks ν a) (fun s hs => ?_) Ub small
  have b : ∀ r ∈ Icc (0:ℝ) s, gradSq (U r) + ν * ∫ x in (0:ℝ)..r, lapSq (U x) ≤ Msp ν a := fun r hr =>
    planar_split hν Da pl (Usol s hs) hr
  refine cf_int_le hν (Usol s hs) Da (Msp_nonneg ν a) (fun r hr => ?_) (fun r hr => ?_) ⟨hs, le_rfl⟩
  · have n : 0 ≤ ν * ∫ x in (0:ℝ)..r, lapSq (U x) :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg hr.1 fun x _ => lapSq_nonneg' _)
    linarith [b r hr]
  · have n := gradSq_nonneg' (U r)
    linarith [b r hr]

lemma third_stretch (hν : 0 < ν) (D : Data a) (pl : Planar a) (z : pj a = 0)
    (hu : MildSolution 2 ν T a u) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) : stretching (u s) = 0 := by
  have hp : MildSolution 2 ν T (pj a) (fun s => pj (u s)) :=
    mild_pj (by norm_num) hu (sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu pl)
  have Dp := data_pj D pl
  have plp : Planar (pj a) := fun k _ => by rw [z]; rfl
  have b := (planar_bounds hν Dp plp hp hs).1
  have g0 : gradSq (pj (u s)) = 0 := by
    refine le_antisymm (b.trans (le_of_eq ?_)) (gradSq_nonneg' _)
    rw [z, grad_zero]; simp [Mb]
  have c := cls_sol hν hu D hs
  have c2 : InHs 2 (u s) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) c.h3
  have pls := sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu pl s hs
  have st := stretch_planar c pls
  have l := (l1_sq_le (inHs_pj c2) (by funext e; simp [Jacobs.Geometry.Duration.pj, c.mean])).2
  have A : ∑' j, amp (pj (u s)) j = 0 := by
    have q : (∑' j, amp (pj (u s)) j) ^ 2 ≤ 0 := l.trans (le_of_eq (by rw [g0]; simp))
    exact (pow_eq_zero_iff (n := 2) two_ne_zero).1 (le_antisymm q (sq_nonneg _))
  rw [A, zero_mul, zero_mul] at st
  exact abs_eq_zero.1 (le_antisymm st (abs_nonneg _))

lemma third_deriv (hν : 0 < ν) (D : Data a) (pl : Planar a) (z : pj a = 0)
    (hu : MildSolution 2 ν T a u) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => gradSq (u s)) (-(2 * ν) * lapSq (u s)) s := by
  have sI := Ioo_subset_Icc_self hs
  have q := ((Jacobs.Geometry.Moments.balances hν hu D sI).2.1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [third_stretch hν D pl z hu sI] at q
  exact q.congr_deriv (by ring)

theorem third_identities (hν : 0 < ν) (D : Data a) (pl : Planar a) (z : pj a = 0)
    (hu : MildSolution 2 ν T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) + 2 * ν * (∫ s in (0:ℝ)..t, lapSq (u s)) = gradSq a
      ∧ gradSq (u t) ^ 2 + 4 * ν * (∫ s in (0:ℝ)..t, gradSq (u s) * lapSq (u s)) = gradSq a ^ 2 := by
  have cG : ContinuousOn (fun s => gradSq (u s)) (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont hν hu D
  have cH : ContinuousOn (fun s => lapSq (u s)) (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hu D 2
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have inT : ∀ s ∈ Ioo (0:ℝ) t, s ∈ Ioo (0:ℝ) T := fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have u0 : u 0 = a := hu.initial
  constructor
  · have i : IntervalIntegrable (fun s => -(2 * ν) * lapSq (u s)) volume 0 t :=
      ((continuousOn_const.mul cH).mono sub).intervalIntegrable_of_Icc ht.1
    have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cG.mono sub)
      (fun s hs => third_deriv hν D pl z hu (inT s hs)) i
    rw [intervalIntegral.integral_const_mul, u0] at f
    linarith
  · have i : IntervalIntegrable (fun s => -(4 * ν) * (gradSq (u s) * lapSq (u s))) volume 0 t :=
      ((continuousOn_const.mul (cG.mul cH)).mono sub).intervalIntegrable_of_Icc ht.1
    have d : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt (fun s => gradSq (u s) ^ 2)
        (-(4 * ν) * (gradSq (u s) * lapSq (u s))) s := fun s hs =>
      ((third_deriv hν D pl z hu (inT s hs)).pow 2).congr_deriv (by norm_num; try ring)
    have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((cG.pow 2).mono sub) d i
    simp only [Pi.pow_apply] at f
    rw [intervalIntegral.integral_const_mul, u0] at f
    linarith

def Kh (ν R : ℝ) : ℝ := R / (π ^ 2 * ν ^ 2) / 4 + 27 * (R / (π ^ 2 * ν ^ 2)) ^ 2 / 128

lemma third_cf_int (hν : 0 < ν) (D : Data a) (pl : Planar a) (z : pj a = 0)
    (hu : MildSolution 2 ν T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ∫ s in (0:ℝ)..t, cf ν (u s) ≤ Kh ν (gradSq a) := by
  have π0 := Real.pi_pos
  have cG : ContinuousOn (fun s => gradSq (u s)) (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont hν hu D
  have cH : ContinuousOn (fun s => lapSq (u s)) (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hu D 2
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  set α : ℝ := 1 / (2 * π ^ 2 * ν) with hα
  set β : ℝ := 27 / (32 * π ^ 4 * ν ^ 3) with hβ
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have i1 : IntervalIntegrable (fun s => cf ν (u s)) volume 0 t :=
    ((cf_cont hν hu D).mono sub).intervalIntegrable_of_Icc ht.1
  have iH : IntervalIntegrable (fun s => α * lapSq (u s)) volume 0 t :=
    ((continuousOn_const.mul cH).mono sub).intervalIntegrable_of_Icc ht.1
  have iGH : IntervalIntegrable (fun s => β * (gradSq (u s) * lapSq (u s))) volume 0 t :=
    ((continuousOn_const.mul (cG.mul cH)).mono sub).intervalIntegrable_of_Icc ht.1
  have pt : ∀ s ∈ Icc (0:ℝ) t, cf ν (u s) ≤ α * lapSq (u s) + β * (gradSq (u s) * lapSq (u s)) := by
    intro s hs
    have hp : InHs 2 (u s) := hu.inHs s (sub hs)
    have gl := grad_le_lap hp
    have G0 := gradSq_nonneg' (u s)
    have h4 : gradSq (u s) ≤ lapSq (u s) / (4 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h5 : 27 * gradSq (u s) ^ 2 / (8 * π ^ 2 * ν ^ 3) ≤ β * (gradSq (u s) * lapSq (u s)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 G0)
        (show (0:ℝ) ≤ 27 / (8 * π ^ 2 * ν ^ 3) by positivity)
      have e1 : 27 * gradSq (u s) ^ 2 / (8 * π ^ 2 * ν ^ 3)
          = 27 / (8 * π ^ 2 * ν ^ 3) * (gradSq (u s) * gradSq (u s)) := by ring
      have e2 : β * (gradSq (u s) * lapSq (u s))
          = 27 / (8 * π ^ 2 * ν ^ 3) * (gradSq (u s) * (lapSq (u s) / (4 * π ^ 2))) := by
        rw [hβ]; field_simp; ring
      rw [e1, e2]; exact this
    have e3 : α * lapSq (u s) = lapSq (u s) / (2 * π ^ 2 * ν) := by rw [hα]; ring
    unfold cf
    rw [e3]; linarith
  have q := intervalIntegral.integral_mono_on ht.1 i1 (iH.add iGH) pt
  rw [intervalIntegral.integral_add iH iGH, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at q
  obtain ⟨e1, e2⟩ := third_identities hν D pl z hu ht
  have I1 : ∫ s in (0:ℝ)..t, lapSq (u s) ≤ gradSq a / (2 * ν) := by
    rw [le_div_iff₀ (by positivity)]
    have := gradSq_nonneg' (u t)
    linarith
  have I2 : ∫ s in (0:ℝ)..t, gradSq (u s) * lapSq (u s) ≤ gradSq a ^ 2 / (4 * ν) := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_nonneg (gradSq (u t))
    linarith
  have m1 := mul_le_mul_of_nonneg_left I1 α0
  have m2 := mul_le_mul_of_nonneg_left I2 β0
  refine q.trans ((add_le_add m1 m2).trans (le_of_eq ?_))
  unfold Kh
  rw [hα, hβ]; field_simp; ring

theorem near_global_third (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a) (z : pj a = 0)
    (small : gradSq (u₀ - a) * Real.exp (Kh ν (gradSq a)) < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * gradSq a + 2 * (π ^ 2 * ν ^ 2) := by
  obtain ⟨U, Usol, Ub⟩ := planar_global_split hν Da pl
  refine near_global_int hν D Da Usol (κ := Kh ν (gradSq a)) (fun s hs => ?_) (fun s hs => ?_) small
  · exact third_cf_int hν Da pl z (Usol s hs) ⟨hs, le_rfl⟩
  · rw [← Msp_third ν (Da.smooth 2) z]; exact Ub s hs

end Jacobs.Geometry.Near

end
