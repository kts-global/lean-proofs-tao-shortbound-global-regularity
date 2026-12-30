import E37P18_General_v1
import E37P16_Bind_v1
import E37P19_FullRate_v3

open Set MeasureTheory intervalIntegral OpenObligations.Torus OpenObligations.Torus.Energy

namespace E37P19J

theorem cDir_pos : 0 < cDir := by
  unfold cDir Zlat
  refine div_pos ?_ (by positivity)
  have hk0 : (Pi.single 0 1 : Mode) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  refine Zlat_summable.tsum_pos (fun k => ?_) (Pi.single 0 1 : Mode) ?_
  · split_ifs <;> positivity
  · rw [if_neg hk0]
    have := modeSq_pos' hk0
    positivity

theorem stretching_centred_perp {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) (hx1 : (2 / 3 * cDir) * gradSq f ≤ 1) :
    stretching f - lapSq f ≤
      -((1 + Real.sqrt (1 - (2 / 3 * cDir) * gradSq f)) / 2 * (4 * Real.pi ^ 2 * gradSq f)) := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  have hm : Summable (modeE f) :=
    (hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0 : ℝ) ≤ 3) h3)).summable
  have hG : ∑' k, modeE f k * waveSq k = gradSq f := tsum_congr fun k => mul_comm _ _
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  by_cases he : 0 < ∑' k, modeE f k
  · have hn : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable h2 h0
    have hlm : Summable (fun k => modeE f k * waveSq k) :=
      (gradSum_summable h2).congr fun k => mul_comm _ _
    have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
      (lap_split h2).summable.congr fun k => mul_comm _ _
    have htt0 : HasSum (transfer f) 0 := transfer_cancels h2 hd hr
    have htt : Summable (fun k => -transfer f k) := htt0.summable.neg
    have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) :=
      stretching_survives h3 hd hr
    have hlt : Summable (fun k => waveSq k * -transfer f k) :=
      (hss.summable.neg).congr fun k => by ring
    have hz : ∑' k, -transfer f k = 0 := by rw [tsum_neg, htt0.tsum_eq, neg_zero]
    have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
      have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
        rw [← tsum_neg]; exact tsum_congr fun k => by ring
      rw [this, hss.tsum_eq, neg_neg]
    have hK : 0 ≤ 2 / 3 * cDir := by have := cDir_pos; positivity
    have hSn : ∑' k, modeE (nonlin f) k ≤
        (2 / 3 * cDir) * (∑' k, modeE f k * waveSq k ^ 2) * (∑' k, modeE f k * waveSq k) := by
      rw [hH, hG]
      exact (nonlin_sq_le_perp h2 h0 hd).2
    have hgap : 4 * Real.pi ^ 2 * (∑' k, modeE f k) ≤ ∑' k, modeE f k * waveSq k :=
      E37P16.gap_of_zero_mean h2 h0
    have key := E37P16.centred_rate (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
      (w := waveSq) (k := 2 / 3 * cDir) (c0 := 4 * Real.pi ^ 2)
      (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k) (fun k => waveSq_nn k)
      (fun k => by simpa using E37P16.transfer_sq_le f k) hn hm hlm hllm htt hlt hz he hK
      (by positivity) hSn (by rw [hG]; exact hx1) hgap
    rw [hS, hH, hG] at key
    exact key
  · have hz : ∑' k, modeE f k = 0 := le_antisymm (not_lt.1 he) (tsum_nonneg fun k => modeE_nn f k)
    have hmk : ∀ k, modeE f k = 0 := fun k =>
      le_antisymm (hz ▸ hm.le_tsum k (fun j _ => modeE_nn f j)) (modeE_nn f k)
    have hG0 : gradSq f = 0 := by
      rw [← hG]; simp [hmk]
    have hS := E37P18.stretching_le_sqrt_perp h3 hd hr h0
    rw [hG0] at hS ⊢
    simp at hS ⊢
    have := lapSq_nn f
    linarith

theorem gradSq_fullRate_perp_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hsmall : (2 / 3 * cDir) * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T,
      gradSq (u t) ≤ gradSq u₀ *
          ((1 + E37P19.ww ((2 / 3 * cDir) * gradSq u₀)) ^ 2 *
            Real.exp (-(E37P19.ww ((2 / 3 * cDir) * gradSq u₀)))) * Real.exp (-(8 * Real.pi ^ 2) * t) ∧
      gradSq (u t) ≤ 4 * Real.exp (-1) * gradSq u₀ * Real.exp (-(8 * Real.pi ^ 2) * t) := by
  intro t ht
  have hK : 0 < 2 / 3 * cDir := by have := cDir_pos; positivity
  have F := E37P17.solutionFacts_of_mild hs hu hd hr hT h0
  have hreg := E37P18.gradSq_closed_perp_mild hs hu hd hr hT h0 hsmall
  generalize hKdef : (2 / 3 * cDir) = K at hK hreg hsmall ⊢
  have hbound : ∀ s ∈ Icc (0 : ℝ) T, stretching (u s) - lapSq (u s) ≤
      -((1 + Real.sqrt (1 - K * gradSq (u s))) / 2 * (4 * Real.pi ^ 2 * gradSq (u s))) := by
    intro s hsT
    have h := stretching_centred_perp (F.h3 s hsT) (F.divF s hsT) (F.realF s hsT) (F.meanZero s hsT)
      (by rw [hKdef]; exact hreg s hsT)
    rwa [hKdef] at h
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, c = fun s => max 0 (min s T) := ⟨_, rfl⟩
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) T := fun s => by
    rw [hcdef]; exact ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcid : ∀ s ∈ Icc (0 : ℝ) T, c s = s := fun s hs' => by
    rw [hcdef]
    show max 0 (min s T) = s
    rw [min_eq_left hs'.2, max_eq_right hs'.1]
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ → ℝ, x = fun s => K * gradSq (u (c s)) := ⟨_, rfl⟩
  have hxv : ∀ s ∈ Icc (0 : ℝ) T, x s = K * gradSq (u s) := fun s hs' => by
    rw [hxdef]
    show K * gradSq (u (c s)) = K * gradSq (u s)
    rw [hcid s hs']
  have hxc : Continuous x := by
    have hcc : Continuous c := by
      rw [hcdef]; exact continuous_const.max (continuous_id.min continuous_const)
    rw [hxdef]
    exact continuous_const.mul (F.gradCont.comp_continuous hcc hc)
  have hrange : ∀ s ∈ Icc (0 : ℝ) T, x s ∈ Icc (0 : ℝ) 1 := fun s hs' => by
    rw [hxv s hs']
    exact ⟨mul_nonneg hK.le (gradSq_nn _), hreg s hs'⟩
  have hint : ∀ a h : ℝ, 0 ≤ a → 0 < h → a + h ≤ T →
      x (a + h) - x a ≤ -(4 * Real.pi ^ 2) * ∫ s in a..(a + h), E37P19.bb (x s) := by
    intro a h ha hh haT
    have hab : a ≤ a + h := by linarith
    have ham : a ∈ Icc (0 : ℝ) T := ⟨ha, by linarith⟩
    have hbm : a + h ∈ Icc (0 : ℝ) T := ⟨by linarith, haT⟩
    have hsub : Set.uIcc a (a + h) ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact ham) (by rw [Set.uIcc_of_le hT]; exact hbm)
    have hDi : IntervalIntegrable (fun s => stretching (u s) - lapSq (u s)) volume a (a + h) :=
      F.prodInt.mono_set hsub
    have hbi : IntervalIntegrable (fun s => E37P19.bb (x s)) volume a (a + h) :=
      (E37P19.continuous_bb.comp hxc).intervalIntegrable _ _
    have hmono : (∫ s in a..(a + h), (stretching (u s) - lapSq (u s)))
        ≤ ∫ s in a..(a + h), (-(2 * Real.pi ^ 2 / K)) * E37P19.bb (x s) := by
      refine intervalIntegral.integral_mono_on hab hDi (hbi.const_mul _) (fun s hs' => ?_)
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨ha.trans hs'.1, hs'.2.trans haT⟩
      have e : (-(2 * Real.pi ^ 2 / K)) * E37P19.bb (x s)
          = -((1 + Real.sqrt (1 - K * gradSq (u s))) / 2 * (4 * Real.pi ^ 2 * gradSq (u s))) := by
        have hKne : K ≠ 0 := hK.ne'
        rw [hxv s hsT]
        unfold E37P19.bb E37P19.rr
        field_simp
        ring
      rw [e]
      exact hbound s hsT
    rw [intervalIntegral.integral_const_mul] at hmono
    have hincr := F.incr a ham (a + h) hbm hab
    have hx : x (a + h) - x a = K * (gradSq (u (a + h)) - gradSq (u a)) := by
      rw [hxv _ hbm, hxv a ham]; ring
    rw [hx, hincr]
    have h1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK.le)
    have e2 : 2 * K * (-(2 * Real.pi ^ 2 / K) * ∫ s in a..(a + h), E37P19.bb (x s))
        = -(4 * Real.pi ^ 2) * ∫ s in a..(a + h), E37P19.bb (x s) := by
      have hKne : K ≠ 0 := hK.ne'
      field_simp
      ring
    linarith
  have key := E37P19.x_decay_of_integral (x := x) (p := 4 * Real.pi ^ 2) (T := T)
    (by positivity) hT hxc hrange hint t ht
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  rw [hxv 0 h0m, hxv t ht, hu.initial] at key
  rw [show -(2 * (4 * Real.pi ^ 2)) = -(8 * Real.pi ^ 2) by ring] at key
  obtain ⟨k1, k2⟩ := key
  constructor
  · refine le_of_mul_le_mul_left (k1.trans (le_of_eq ?_)) hK
    ring
  · refine le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) hK
    ring

theorem gradSq_fullRate_of_threshold {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hth : cDir * gradSq u₀ ≤ 3 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      gradSq (u t) ≤ 4 * Real.exp (-1) * gradSq u₀ * Real.exp (-(8 * Real.pi ^ 2) * t) := by
  have hsmall : (2 / 3 * cDir) * gradSq u₀ ≤ 1 := by
    have e : 2 / 3 * cDir * gradSq u₀ = 2 / 3 * (cDir * gradSq u₀) := by ring
    rw [e]; linarith
  exact fun t ht => (gradSq_fullRate_perp_mild hs hu hd hr hT h0 hsmall t ht).2

end E37P19J

#print axioms E37P19J.cDir_pos
#print axioms E37P19J.stretching_centred_perp
#print axioms E37P19J.gradSq_fullRate_perp_mild
#print axioms E37P19J.gradSq_fullRate_of_threshold
