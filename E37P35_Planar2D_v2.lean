import E37P35_Bilin_v2
import E37P33_Shear_v3
import E37P34_Synth_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.Duration (Planar pj sol_planar mild_pj hs_mono nonlin_pj)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Near

variable {ν T : ℝ} {u₀ a f : Field} {u : ℝ → Field}

def wp (f : Field) : Field := fun k c => if c = 2 then f k c else 0

lemma modeE_split (f : Field) (k : Mode) : modeE f k = modeE (pj f) k + modeE (wp f) k := by
  unfold modeE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = 2
  · simp [pj, wp, hc]
  · simp [pj, wp, hc]

lemma pj_le (f : Field) (k : Mode) (c : Fin 3) : ‖pj f k c‖ ≤ ‖f k c‖ := by
  unfold Jacobs.Geometry.Duration.pj; split_ifs <;> simp

lemma wp_le (f : Field) (k : Mode) (c : Fin 3) : ‖wp f k c‖ ≤ ‖f k c‖ := by
  unfold wp; split_ifs <;> simp

lemma inHs_pj {s : ℝ} (h : InHs s f) : InHs s (pj f) := (hs_mono (pj_le f) h).1
lemma inHs_wp {s : ℝ} (h : InHs s f) : InHs s (wp f) := (hs_mono (wp_le f) h).1

lemma grad_split (h : InHs 2 f) : gradSq f = gradSq (pj f) + gradSq (wp f) := by
  unfold gradSq
  rw [← (summable_grad (inHs_pj h)).tsum_add (summable_grad (inHs_wp h))]
  exact tsum_congr fun k => by rw [modeE_split f k]; ring

lemma lap_split (h : InHs 2 f) : lapSq f = lapSq (pj f) + lapSq (wp f) := by
  unfold lapSq
  rw [← (summable_lap (inHs_pj h)).tsum_add (summable_lap (inHs_wp h))]
  exact tsum_congr fun k => by rw [modeE_split f k]; ring

lemma gradSq_nonneg' (f : Field) : 0 ≤ gradSq f :=
  tsum_nonneg fun k => mul_nonneg (Jacobs.Geometry.Agmon.waveSq_nn k) (modeE_nn f k)

lemma lapSq_nonneg' (f : Field) : 0 ≤ lapSq f :=
  tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)

lemma div_pj (dv : DivFree f) (pl : Planar f) : DivFree (pj f) := fun k => by
  by_cases h : k 2 = 0
  · have d := dv k
    simp only [Fin.sum_univ_three, h, Int.cast_zero, zero_mul, add_zero] at d
    simp [Fin.sum_univ_three, Jacobs.Geometry.Duration.pj, h, d]
  · have z : f k = 0 := pl k h
    simp [Jacobs.Geometry.Duration.pj, z]

lemma real_pj (r : IsRealField f) : IsRealField (pj f) := fun k i => by
  unfold Jacobs.Geometry.Duration.pj
  split_ifs
  · simp
  · exact r k i

lemma data_pj (D : Data f) (pl : Planar f) : Data (pj f) := by
  refine ⟨fun r => inHs_pj (D.smooth r), div_pj D.div pl, real_pj D.real, ?_⟩
  funext c
  simp [Jacobs.Geometry.Duration.pj, D.mean]

lemma mean_along (hu : MildSolution 2 ν T u₀ u) (h0 : u₀ 0 = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : u t 0 = 0 := by
  have d := hu.duhamel t ht 0
  have z : ∀ τ : ℝ, (fun c => (heatMult ν (t - τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 c : Vec) = 0 := by
    intro τ
    funext c
    have e : lerayField (nonlin (u τ)) 0 = 0 := by simp [lerayField, leray]
    rw [e]; simp
  have I : (∫ τ in (0:ℝ)..t, (fun c => (heatMult ν (t - τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 c : Vec)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:Vec)) (fun τ _ => z τ), intervalIntegral.integral_zero]
  rw [d, I, sub_zero]
  funext c
  simp [h0]

lemma cls_sol (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (D : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Cls (u t) :=
  ⟨Jacobs.Geometry.Moments.inHs_along hν hu D 3 ht,
    Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu D.div t ht,
    Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu D.real t ht,
    mean_along hu D.mean ht⟩

lemma stretch_2D (pl : Planar f) : stretching (pj f) = 0 := by
  have v0 : ∀ k : Mode, vort (pj f) k 0 = 0 ∧ vort (pj f) k 1 = 0 := by
    intro k
    by_cases h : k 2 = 0
    · constructor <;> simp [vort, Jacobs.Geometry.Duration.pj, h]
    · have z : f k = 0 := pl k h
      constructor <;> simp [vort, Jacobs.Geometry.Duration.pj, z]
  have z : ∀ p : Mode × Mode, tri3 (vort (pj f)) (pj f) (vort (pj f)) p = 0 := by
    intro p
    unfold tri3
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : (p.1 - p.2) 2 = 0
    · have e : ∑ i, vort (pj f) p.2 i * (((p.1 - p.2) i : ℤ) : ℂ) = 0 := by
        rw [Fin.sum_univ_three, (v0 p.2).1, (v0 p.2).2, h]; simp
      rw [e]; simp
    · have e : pj f (p.1 - p.2) c = 0 := by simp [Jacobs.Geometry.Duration.pj, pl _ h]
      rw [e]; simp
  unfold stretching
  rw [tsum_congr z]
  simp

lemma bq_third (pl : Planar f) (k : Mode) : Bq (pj f) (wp f) k 2 = nonlin f k 2 := by
  rw [nonlin_eq_Bq]
  unfold Bq
  congr 1
  refine tsum_congr fun j => ?_
  have e1 : wp f (k - j) 2 = f (k - j) 2 := by simp [wp]
  rw [e1]
  have d : ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) - ∑ i, pj f j i * (((k - j) i : ℤ) : ℂ))
      = f j 2 * (((k - j) 2 : ℤ) : ℂ) := by
    simp [Jacobs.Geometry.Duration.pj, Fin.sum_univ_three]
  have z2 : f j 2 * (((k - j) 2 : ℤ) : ℂ) * f (k - j) 2 = 0 := by
    by_cases h2 : (k - j) 2 = 0
    · rw [h2]; simp
    · rw [pl _ h2]; simp
  linear_combination (-(f (k - j) 2)) * d - z2 * 0 - z2

lemma stretch_planar (c : Cls f) (pl : Planar f) :
    |stretching f| ≤ (∑' j, amp (pj f) j) * Real.sqrt (gradSq (wp f)) * Real.sqrt (lapSq (wp f)) := by
  have c2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) c.h3
  have h1 := stretching_survives c.h3 c.div c.real
  have h2 := stretching_survives (f := pj f) (inHs_pj c.h3) (div_pj c.div pl) (real_pj c.real)
  rw [stretch_2D pl, neg_zero] at h2
  have h := h1.sub h2
  rw [sub_zero] at h
  have pt : (fun k => waveSq k * transfer f k - waveSq k * transfer (pj f) k)
      = fun k => waveSq k * (∑ e, star (wp f k e) * Bq (pj f) (wp f) k e).re := by
    funext k
    rw [← mul_sub]
    congr 1
    unfold transfer
    rw [← Complex.sub_re, nonlin_pj pl]
    congr 1
    have s0 : star (wp f k 0) = 0 := by simp [wp]
    have s1 : star (wp f k 1) = 0 := by simp [wp]
    have s2 : wp f k 2 = f k 2 := by simp [wp]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, s0, s1, s2, bq_third pl]
    have p0 : pj f k 0 = f k 0 := by simp [Jacobs.Geometry.Duration.pj]
    have p1 : pj f k 1 = f k 1 := by simp [Jacobs.Geometry.Duration.pj]
    have p2 : pj f k 2 = 0 := by simp [Jacobs.Geometry.Duration.pj]
    have n0 : pj (nonlin f) k 0 = nonlin f k 0 := by simp [Jacobs.Geometry.Duration.pj]
    have n1 : pj (nonlin f) k 1 = nonlin f k 1 := by simp [Jacobs.Geometry.Duration.pj]
    rw [p0, p1, p2, n0, n1, star_zero]
    ring
  rw [pt] at h
  have sa := (l1_sq_le (inHs_pj c2) (by funext e; simp [Jacobs.Geometry.Duration.pj, c.mean])).1
  have A0 : 0 ≤ ∑' j, amp (pj f) j := tsum_nonneg (amp_nn _)
  have M0 : 0 ≤ (∑' j, amp (pj f) j) * Real.sqrt (gradSq (wp f)) := mul_nonneg A0 (Real.sqrt_nonneg _)
  have hX : ∀ s : Finset Mode, ∑ k ∈ s, ‖toE (Bq (pj f) (wp f) k)‖ ^ 2
      ≤ ((∑' j, amp (pj f) j) * Real.sqrt (gradSq (wp f))) ^ 2 := by
    intro s
    rw [mul_pow, Real.sq_sqrt (gradSq_nonneg' _)]
    exact bq_sum_sq_le (inHs_wp c2) sa s
  have P := (pair_le (summable_lap (inHs_wp c2)) M0 hX).2
  rw [h.tsum_eq, abs_neg] at P
  refine P.trans (le_of_eq ?_)
  ring

lemma l1_le_lap (h : InHs 2 f) (h0 : f 0 = 0) : (∑' j, amp f j) ^ 2 ≤ lapSq f / (4 * π ^ 2) := by
  have a := (l1_sq_le h h0).2
  have p := grad_le_lap h
  have g0 := gradSq_nonneg' f
  have l0 := lapSq_nonneg' f
  have π0 := Real.pi_pos
  have s : Real.sqrt (gradSq f * lapSq f) ≤ lapSq f / (2 * π) := by
    rw [Real.sqrt_le_left (div_nonneg l0 (by positivity)), div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right p l0]
  refine a.trans ?_
  have := div_le_div_of_nonneg_right s (show (0:ℝ) ≤ 2 * π by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

def Mb (ν R : ℝ) : ℝ := R * Real.exp (R / (8 * π ^ 2 * ν ^ 2))

theorem planar_bounds (hν : 0 < ν) (D : Data a) (pl : Planar a) (hu : MildSolution 2 ν T a u)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ Mb ν (gradSq a) ∧ ν * ∫ s in (0:ℝ)..t, lapSq (u s) ≤ Mb ν (gradSq a) := by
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
  have split := grad_split (f := a) a2
  have gp0 := gradSq_nonneg' (pj a)
  have gw0 := gradSq_nonneg' (wp a)
  have M0 : Ψ 0 ≤ Mb ν (gradSq a) := by
    have eM : Mb ν (gradSq a) = gradSq a * Real.exp (κ * gradSq a) := by
      unfold Mb; rw [hκ]; congr 2; ring
    have e1 : Real.exp (κ * gradSq (pj a)) ≤ Real.exp (κ * gradSq a) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) κ0)
    have e2 : 1 ≤ Real.exp (κ * gradSq a) := Real.one_le_exp (mul_nonneg κ0 (gradSq_nonneg' _))
    rw [P0, eM]
    have q1 := mul_le_mul_of_nonneg_left e1 gw0
    have q2 := le_mul_of_one_le_right gp0 e2
    nlinarith
  have ct := cls_sol hν hu D ht
  have c2 : InHs 2 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) ct.h3
  have gs : G t = gradSq (pj (u t)) + gradSq (wp (u t)) := grad_split c2
  have E1 : 1 ≤ Real.exp (κ * Gh t) := Real.one_le_exp (mul_nonneg κ0 (gradSq_nonneg' _))
  have I0 : 0 ≤ ∫ r in (0:ℝ)..t, H r :=
    intervalIntegral.integral_nonneg ht.1 fun r _ => lapSq_nonneg' _
  have w0 : 0 ≤ G t - Gh t := by
    have : G t - Gh t = gradSq (wp (u t)) := by rw [gs]; simp only [hGh]; ring
    rw [this]; exact gradSq_nonneg' _
  have ge : G t - Gh t ≤ (G t - Gh t) * Real.exp (κ * Gh t) := le_mul_of_one_le_right w0 E1
  have Gh0 : 0 ≤ Gh t := gradSq_nonneg' _
  have low : G t + ν * ∫ r in (0:ℝ)..t, H r ≤ Ψ t := by
    simp only [hΨ]; linarith
  have tot := low.trans (m.trans M0)
  have nI : 0 ≤ ν * ∫ r in (0:ℝ)..t, H r := mul_nonneg hν.le I0
  have G0 : 0 ≤ G t := gradSq_nonneg' _
  constructor
  · show G t ≤ _
    linarith
  · show ν * ∫ r in (0:ℝ)..t, H r ≤ _
    linarith

theorem planar_global (hν : 0 < ν) (D : Data a) (pl : Planar a) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ Mb ν (gradSq a) := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    a (D.smooth 2) D.div
  have sol : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a u := by
    intro T hT
    by_cases htop : Tstar = ⊤
    · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
    exfalso
    refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
      (Mb ν (gradSq a)) fun t t0 tlt => ?_
    have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt)
    exact (planar_bounds hν D pl hu ⟨t0, le_rfl⟩).1
  exact ⟨u, sol, fun t ht => (planar_bounds hν D pl (sol t ht) ⟨ht, le_rfl⟩).1⟩

theorem solTorus_synth_planar (hν : 0 < ν) (D : Data a) (pl : Planar a) :
    Clay.NavierStokes.SolTorus ν (synth a) Clay.NavierStokes.zeroForce := by
  obtain ⟨u, sol, _⟩ := planar_global hν D pl
  exact Jacobs.Geometry.Middle.solTorus_synth_of_global hν D ⟨u, sol⟩

end Jacobs.Geometry.Near

end
