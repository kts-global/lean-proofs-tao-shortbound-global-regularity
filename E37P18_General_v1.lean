import E37P17_DirBind_v1
import E37P16_Perp_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus OpenObligations.Torus.Energy

namespace E37P18

theorem stretching_le_sqrt_of_nonlin {K : ℝ} (hK : 0 ≤ K) {f : Field} (h3 : InHs 3 f) (hd : DivFree f)
    (hr : IsRealField f) (h0 : f 0 = 0)
    (hN : ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ K * lapSq f * gradSq f) :
    stretching f ≤ Real.sqrt (K * gradSq f) * lapSq f := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  have hn : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable h2 h0
  have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
    (lap_split h2).summable.congr fun k => mul_comm _ _
  have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) :=
    stretching_survives h3 hd hr
  have hlt : Summable (fun k => waveSq k * -transfer f k) :=
    (hss.summable.neg).congr fun k => by ring
  have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
    have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [this, hss.tsum_eq, neg_neg]
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  have hu2 : Summable (fun k => (Real.sqrt (modeE (nonlin f) k)) ^ 2) :=
    hn.congr fun k => (Real.sq_sqrt (modeE_nn (nonlin f) k)).symm
  have hv2 : ∀ k, (waveSq k * Real.sqrt (modeE f k)) ^ 2 = modeE f k * waveSq k ^ 2 := by
    intro k
    rw [mul_pow, Real.sq_sqrt (modeE_nn f k)]
    ring
  have hvs : Summable (fun k => (waveSq k * Real.sqrt (modeE f k)) ^ 2) :=
    hllm.congr fun k => (hv2 k).symm
  obtain ⟨hsuv, hcs⟩ := E37P15.cs_tsum_sq
    (u := fun k => Real.sqrt (modeE (nonlin f) k))
    (v := fun k => waveSq k * Real.sqrt (modeE f k))
    (fun k => Real.sqrt_nonneg _) (fun k => mul_nonneg (waveSq_nn k) (Real.sqrt_nonneg _)) hu2 hvs
  have hpt : ∀ k, waveSq k * -transfer f k ≤
      Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) := by
    intro k
    have hw := waveSq_nn k
    have habs : |transfer f k| ≤ Real.sqrt (modeE (nonlin f) k * modeE f k) :=
      Real.abs_le_sqrt (E37P16.transfer_sq_le f k)
    have hsq : Real.sqrt (modeE (nonlin f) k * modeE f k) =
        Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k) :=
      Real.sqrt_mul (modeE_nn (nonlin f) k) _
    rw [hsq] at habs
    have h1 : -transfer f k ≤ Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k) :=
      (neg_le_abs _).trans habs
    have h2' := mul_le_mul_of_nonneg_left h1 hw
    calc waveSq k * -transfer f k
        ≤ waveSq k * (Real.sqrt (modeE (nonlin f) k) * Real.sqrt (modeE f k)) := h2'
      _ = Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) := by ring
  have hmajor : ∑' k, waveSq k * -transfer f k ≤
      ∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k)) :=
    hlt.tsum_le_tsum hpt hsuv
  rw [hS] at hmajor
  have hU : ∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2 ≤ K * lapSq f * gradSq f := by
    have e1 : ∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2 = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 :=
      tsum_congr fun k => Real.sq_sqrt (modeE_nn (nonlin f) k)
    rw [e1]
    exact hN
  have hV : ∑' k, (waveSq k * Real.sqrt (modeE f k)) ^ 2 = lapSq f := by
    rw [tsum_congr hv2, hH]
  rw [hV] at hcs
  have hHn := lapSq_nn f
  have hGn := gradSq_nn f
  have hcs2 : (∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k))) ^ 2 ≤
      (K * gradSq f) * lapSq f ^ 2 := by
    calc _ ≤ (∑' k, (Real.sqrt (modeE (nonlin f) k)) ^ 2) * lapSq f := hcs
      _ ≤ (K * lapSq f * gradSq f) * lapSq f := mul_le_mul_of_nonneg_right hU hHn
      _ = (K * gradSq f) * lapSq f ^ 2 := by ring
  have habs : |∑' k, Real.sqrt (modeE (nonlin f) k) * (waveSq k * Real.sqrt (modeE f k))| ≤
      Real.sqrt ((K * gradSq f) * lapSq f ^ 2) := Real.abs_le_sqrt hcs2
  have hsr : Real.sqrt ((K * gradSq f) * lapSq f ^ 2) = Real.sqrt (K * gradSq f) * lapSq f := by
    rw [Real.sqrt_mul (mul_nonneg hK hGn), Real.sqrt_sq hHn]
  rw [hsr] at habs
  exact hmajor.trans ((le_abs_self _).trans habs)

theorem stretching_le_sqrt_direct' {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) :
    stretching f ≤ Real.sqrt (cDir * gradSq f) * lapSq f :=
  stretching_le_sqrt_of_nonlin E37P17.cDir_nonneg h3 hd hr h0
    (nonlin_sq_le_direct (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3) h0)

theorem stretching_le_sqrt_perp {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) :
    stretching f ≤ Real.sqrt ((2 / 3 * cDir) * gradSq f) * lapSq f := by
  have hc := E37P17.cDir_nonneg
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  refine stretching_le_sqrt_of_nonlin (K := 2 / 3 * cDir) (by positivity) h3 hd hr h0 ?_
  exact (nonlin_sq_le_perp h2 h0 hd).2

theorem prod_sqrt_of_sqrt {K : ℝ} {f : Field}
    (hp : stretching f ≤ Real.sqrt (K * gradSq f) * lapSq f) :
    stretching f - lapSq f ≤ (Real.sqrt (K * gradSq f) - 1) * lapSq f := by
  linarith

theorem prod_quad_of_sqrt {K : ℝ} (hK : 0 ≤ K) {f : Field}
    (hp0 : stretching f ≤ Real.sqrt (K * gradSq f) * lapSq f) :
    2 * (stretching f - lapSq f) ≤ (K * gradSq f - 1) * lapSq f := by
  have hp := prod_sqrt_of_sqrt hp0
  have hH := lapSq_nn f
  have hx2 : Real.sqrt (K * gradSq f) ^ 2 = K * gradSq f :=
    Real.sq_sqrt (mul_nonneg hK (gradSq_nn _))
  have hx2H : Real.sqrt (K * gradSq f) ^ 2 * lapSq f = K * gradSq f * lapSq f := by rw [hx2]
  nlinarith [mul_nonneg hH (sq_nonneg (Real.sqrt (K * gradSq f) - 1)), hx2H, hp]

theorem gradSq_closed_gen {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {u : ℝ → Field}
    (F : E37P17.SolutionFacts T u) (hT : 0 ≤ T)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) ≤ Real.sqrt (K * gradSq (u t)) * lapSq (u t))
    (hsmall : K * gradSq (u 0) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, K * gradSq (u t) ≤ 1 :=
  E37P14.barrier_closed (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (K := K)
    hT hK F.gradCont F.prodInt F.lapInt (fun t _ => lapSq_nn _) F.incr
    (fun t ht => prod_quad_of_sqrt hK (hfield t ht))
    hsmall

theorem gradSq_antitone_gen {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {u : ℝ → Field}
    (F : E37P17.SolutionFacts T u) (hT : 0 ≤ T)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) ≤ Real.sqrt (K * gradSq (u t)) * lapSq (u t))
    (hsmall : K * gradSq (u 0) ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → gradSq (u t) ≤ gradSq (u s) := by
  have hcl := gradSq_closed_gen hK F hT hfield hsmall
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (kap := 0)
    hT F.prodInt F.lapInt F.incr
    (fun t ht => by
      have h1 := prod_quad_of_sqrt hK (hfield t ht)
      have h2 := hcl t ht
      have hH := lapSq_nn (u t)
      show 2 * (stretching (u t) - lapSq (u t)) ≤ -0 * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) hH, h1])
  intro s hs' t ht hst
  have h := key s hs' t ht hst
  simpa using h

theorem gradSq_reserve_gen {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {u : ℝ → Field}
    (F : E37P17.SolutionFacts T u) (hT : 0 ≤ T)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) ≤ Real.sqrt (K * gradSq (u t)) * lapSq (u t))
    (hsmall : K * gradSq (u 0) ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      gradSq (u t) + 2 * (1 - Real.sqrt (K * gradSq (u 0))) * ∫ r in s..t, lapSq (u r)
        ≤ gradSq (u s) := by
  have hanti := gradSq_antitone_gen hK F hT hfield hsmall
  have hx : ∀ τ ∈ Icc (0 : ℝ) T,
      Real.sqrt (K * gradSq (u τ)) ≤ Real.sqrt (K * gradSq (u 0)) := by
    intro τ hτ
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (hanti 0 ⟨le_rfl, hT⟩ τ hτ hτ.1) hK
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T)
    (kap := 2 * (1 - Real.sqrt (K * gradSq (u 0))))
    hT F.prodInt F.lapInt F.incr
    (fun t ht => by
      have hp := prod_sqrt_of_sqrt (hfield t ht)
      have hH := lapSq_nn (u t)
      have hxt := hx t ht
      show 2 * (stretching (u t) - lapSq (u t)) ≤
        -(2 * (1 - Real.sqrt (K * gradSq (u 0)))) * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 hxt) hH, hp])
  intro s hs' t ht hst
  exact key s hs' t ht hst

theorem gradSq_decay_gen {K : ℝ} (hK : 0 ≤ K) {T : ℝ} {u : ℝ → Field}
    (F : E37P17.SolutionFacts T u) (hT : 0 ≤ T)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) ≤ Real.sqrt (K * gradSq (u t)) * lapSq (u t))
    (hsmall : K * gradSq (u 0) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      gradSq (u 0) * Real.exp (-(8 * Real.pi ^ 2 * (1 - Real.sqrt (K * gradSq (u 0))) * t)) := by
  have hres := gradSq_reserve_gen hK F hT hfield hsmall
  have hx0 : Real.sqrt (K * gradSq (u 0)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hsmall
    rwa [Real.sqrt_one] at h
  have hk : 0 ≤ 1 - Real.sqrt (K * gradSq (u 0)) := sub_nonneg.2 hx0
  have h2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, r ≤ t →
      gradSq (u t) + 8 * Real.pi ^ 2 * (1 - Real.sqrt (K * gradSq (u 0))) * ∫ x in r..t, gradSq (u x)
        ≤ gradSq (u r) := by
    intro r hr' t ht hrt
    have hsub : Set.uIcc r t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hr') (by rw [Set.uIcc_of_le hT]; exact ht)
    have hGi : IntervalIntegrable (fun x => gradSq (u x)) volume r t :=
      (F.gradCont.mono (Icc_subset_Icc hr'.1 ht.2)).intervalIntegrable_of_Icc hrt
    have hHi : IntervalIntegrable (fun x => lapSq (u x)) volume r t := F.lapInt.mono_set hsub
    have hmono : (∫ x in r..t, 4 * Real.pi ^ 2 * gradSq (u x)) ≤ ∫ x in r..t, lapSq (u x) :=
      intervalIntegral.integral_mono_on hrt (hGi.const_mul _) hHi (fun x hx =>
        E37P17.four_pi_sq_gradSq_le_lapSq' (OpenObligations.Torus.Smooth.inHs_mono (by norm_num)
          (F.h3 x ⟨hr'.1.trans hx.1, hx.2.trans ht.2⟩)))
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := hres r hr' t ht hrt
    have h3 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
    nlinarith [h1, h3]
  have hc : 0 ≤ 8 * Real.pi ^ 2 * (1 - Real.sqrt (K * gradSq (u 0))) :=
    mul_nonneg (by positivity) hk
  exact E37P14.decay_of_two_time (f := fun t => gradSq (u t))
    (c := 8 * Real.pi ^ 2 * (1 - Real.sqrt (K * gradSq (u 0)))) hT hc F.gradCont h2

theorem gradSq_closed_perp_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hsmall : (2 / 3 * cDir) * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, (2 / 3 * cDir) * gradSq (u t) ≤ 1 := by
  have hc := E37P17.cDir_nonneg
  have F := E37P17.solutionFacts_of_mild hs hu hd hr hT h0
  have hs0 : (2 / 3 * cDir) * gradSq (u 0) ≤ 1 := by
    rw [hu.initial]
    exact hsmall
  exact gradSq_closed_gen (K := 2 / 3 * cDir) (by positivity) F hT
    (fun t ht => stretching_le_sqrt_perp (F.h3 t ht) (F.divF t ht) (F.realF t ht) (F.meanZero t ht))
    hs0

theorem gradSq_closed_perp_mild_of_threshold {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀)
    (hT : 0 ≤ T) (h0 : u₀ 0 = 0) (hth : cDir * gradSq u₀ ≤ 3 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, (2 / 3 * cDir) * gradSq (u t) ≤ 1 := by
  refine gradSq_closed_perp_mild hs hu hd hr hT h0 ?_
  have e : 2 / 3 * cDir * gradSq u₀ = 2 / 3 * (cDir * gradSq u₀) := by ring
  rw [e]
  linarith

theorem gradSq_decay_perp_mild {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (h0 : u₀ 0 = 0) (hsmall : (2 / 3 * cDir) * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      gradSq u₀ * Real.exp (-(8 * Real.pi ^ 2 * (1 - Real.sqrt ((2 / 3 * cDir) * gradSq u₀)) * t)) := by
  have hc := E37P17.cDir_nonneg
  have F := E37P17.solutionFacts_of_mild hs hu hd hr hT h0
  have hs0 : (2 / 3 * cDir) * gradSq (u 0) ≤ 1 := by
    rw [hu.initial]
    exact hsmall
  have h := gradSq_decay_gen (K := 2 / 3 * cDir) (by positivity) F hT
    (fun t ht => stretching_le_sqrt_perp (F.h3 t ht) (F.divF t ht) (F.realF t ht) (F.meanZero t ht))
    hs0
  rw [hu.initial] at h
  exact h

end E37P18

#print axioms E37P18.stretching_le_sqrt_of_nonlin
#print axioms E37P18.stretching_le_sqrt_direct'
#print axioms E37P18.stretching_le_sqrt_perp
#print axioms E37P18.gradSq_closed_gen
#print axioms E37P18.gradSq_antitone_gen
#print axioms E37P18.gradSq_reserve_gen
#print axioms E37P18.gradSq_decay_gen
#print axioms E37P18.gradSq_closed_perp_mild
#print axioms E37P18.gradSq_closed_perp_mild_of_threshold
#print axioms E37P18.gradSq_decay_perp_mild
