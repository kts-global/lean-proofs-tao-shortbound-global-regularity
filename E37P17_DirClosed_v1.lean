import E37P14_Bar_v1
import E37P14_Dec_v1
import E37P17_DirSqrt_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus OpenObligations.Torus.Energy

namespace E37P17

structure SolutionFacts (T : ℝ) (u : ℝ → Field) : Prop where
  h3 : ∀ t ∈ Icc (0 : ℝ) T, InHs 3 (u t)
  divF : ∀ t ∈ Icc (0 : ℝ) T, DivFree (u t)
  realF : ∀ t ∈ Icc (0 : ℝ) T, IsRealField (u t)
  meanZero : ∀ t ∈ Icc (0 : ℝ) T, u t 0 = 0
  gradCont : ContinuousOn (fun t => gradSq (u t)) (Icc (0 : ℝ) T)
  lapInt : IntervalIntegrable (fun s => lapSq (u s)) volume 0 T
  prodInt : IntervalIntegrable (fun s => stretching (u s) - lapSq (u s)) volume 0 T
  incr : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
    gradSq (u t) - gradSq (u s) = 2 * ∫ r in s..t, (stretching (u r) - lapSq (u r))

theorem gradSq_closed_direct {T : ℝ} {u : ℝ → Field} (F : SolutionFacts T u) (hT : 0 ≤ T)
    (hsmall : cDir * gradSq (u 0) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, cDir * gradSq (u t) ≤ 1 :=
  E37P14.barrier_closed (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (K := cDir)
    hT cDir_nonneg F.gradCont F.prodInt F.lapInt (fun t _ => lapSq_nn _) F.incr
    (fun t ht => prod_bound_quad_direct (F.h3 t ht) (F.divF t ht) (F.realF t ht) (F.meanZero t ht))
    hsmall

theorem gradSq_antitone_direct {T : ℝ} {u : ℝ → Field} (F : SolutionFacts T u) (hT : 0 ≤ T)
    (hsmall : cDir * gradSq (u 0) ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → gradSq (u t) ≤ gradSq (u s) := by
  have hcl := gradSq_closed_direct F hT hsmall
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T) (kap := 0)
    hT F.prodInt F.lapInt F.incr
    (fun t ht => by
      have h1 := prod_bound_quad_direct (F.h3 t ht) (F.divF t ht) (F.realF t ht) (F.meanZero t ht)
      have h2 := hcl t ht
      have hH := lapSq_nn (u t)
      show 2 * (stretching (u t) - lapSq (u t)) ≤ -0 * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) hH, h1])
  intro s hs' t ht hst
  have h := key s hs' t ht hst
  simpa using h

theorem gradSq_reserve_direct {T : ℝ} {u : ℝ → Field} (F : SolutionFacts T u) (hT : 0 ≤ T)
    (hsmall : cDir * gradSq (u 0) ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      gradSq (u t) + 2 * (1 - Real.sqrt (cDir * gradSq (u 0))) * ∫ r in s..t, lapSq (u r)
        ≤ gradSq (u s) := by
  have hcD := cDir_nonneg
  have hanti := gradSq_antitone_direct F hT hsmall
  have hx : ∀ τ ∈ Icc (0 : ℝ) T,
      Real.sqrt (cDir * gradSq (u τ)) ≤ Real.sqrt (cDir * gradSq (u 0)) := by
    intro τ hτ
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (hanti 0 ⟨le_rfl, hT⟩ τ hτ hτ.1) hcD
  have key := E37P14.reserve_of_rate (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (H := fun s => lapSq (u s)) (T := T)
    (kap := 2 * (1 - Real.sqrt (cDir * gradSq (u 0))))
    hT F.prodInt F.lapInt F.incr
    (fun t ht => by
      have hp := prod_bound_sqrt_direct (F.h3 t ht) (F.divF t ht) (F.realF t ht) (F.meanZero t ht)
      have hH := lapSq_nn (u t)
      have hxt := hx t ht
      show 2 * (stretching (u t) - lapSq (u t)) ≤
        -(2 * (1 - Real.sqrt (cDir * gradSq (u 0)))) * lapSq (u t)
      nlinarith [mul_nonneg (sub_nonneg.2 hxt) hH, hp])
  intro s hs' t ht hst
  exact key s hs' t ht hst

theorem four_pi_sq_gradSq_le_lapSq' {f : Field} (hf2 : InHs 2 f) :
    4 * Real.pi ^ 2 * gradSq f ≤ lapSq f := by
  have hg := (gradSum_summable hf2).hasSum.mul_left (4 * Real.pi ^ 2)
  have hLap : HasSum (fun k => waveSq k ^ 2 * modeE f k) (lapSq f) :=
    (lap_split hf2).summable.hasSum
  have hle : ∀ k, 4 * Real.pi ^ 2 * (waveSq k * modeE f k) ≤ waveSq k ^ 2 * modeE f k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h00 : waveSq (0 : Mode) = 0 := by
        rw [waveSq_eq']
        simp [modeSq]
      rw [h00]
      simp
    · have hw : 4 * Real.pi ^ 2 ≤ waveSq k := by
        rw [waveSq_eq']
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (sub_nonneg.2 (one_le_modeSq' hk))]
      have hwn := waveSq_nn k
      have hm := modeE_nn f k
      nlinarith [mul_nonneg (mul_nonneg hwn hm) (sub_nonneg.2 hw)]
  have h := hasSum_le hle hg hLap
  exact h

theorem gradSq_decay_direct {T : ℝ} {u : ℝ → Field} (F : SolutionFacts T u) (hT : 0 ≤ T)
    (hsmall : cDir * gradSq (u 0) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) ≤
      gradSq (u 0) * Real.exp (-(8 * Real.pi ^ 2 * (1 - Real.sqrt (cDir * gradSq (u 0))) * t)) := by
  have hres := gradSq_reserve_direct F hT hsmall
  have hx0 : Real.sqrt (cDir * gradSq (u 0)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hsmall
    rwa [Real.sqrt_one] at h
  have hk : 0 ≤ 1 - Real.sqrt (cDir * gradSq (u 0)) := sub_nonneg.2 hx0
  have h2 : ∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, r ≤ t →
      gradSq (u t) + 8 * Real.pi ^ 2 * (1 - Real.sqrt (cDir * gradSq (u 0))) * ∫ x in r..t, gradSq (u x)
        ≤ gradSq (u r) := by
    intro r hr' t ht hrt
    have hsub : Set.uIcc r t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hr') (by rw [Set.uIcc_of_le hT]; exact ht)
    have hGi : IntervalIntegrable (fun x => gradSq (u x)) volume r t :=
      (F.gradCont.mono (Icc_subset_Icc hr'.1 ht.2)).intervalIntegrable_of_Icc hrt
    have hHi : IntervalIntegrable (fun x => lapSq (u x)) volume r t := F.lapInt.mono_set hsub
    have hmono : (∫ x in r..t, 4 * Real.pi ^ 2 * gradSq (u x)) ≤ ∫ x in r..t, lapSq (u x) :=
      intervalIntegral.integral_mono_on hrt (hGi.const_mul _) hHi (fun x hx =>
        four_pi_sq_gradSq_le_lapSq' (OpenObligations.Torus.Smooth.inHs_mono (by norm_num)
          (F.h3 x ⟨hr'.1.trans hx.1, hx.2.trans ht.2⟩)))
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := hres r hr' t ht hrt
    have h3 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
    nlinarith [h1, h3]
  have hc : 0 ≤ 8 * Real.pi ^ 2 * (1 - Real.sqrt (cDir * gradSq (u 0))) :=
    mul_nonneg (by positivity) hk
  exact E37P14.decay_of_two_time (f := fun t => gradSq (u t))
    (c := 8 * Real.pi ^ 2 * (1 - Real.sqrt (cDir * gradSq (u 0)))) hT hc F.gradCont h2

end E37P17

#print axioms E37P17.gradSq_closed_direct
#print axioms E37P17.gradSq_antitone_direct
#print axioms E37P17.gradSq_reserve_direct
#print axioms E37P17.four_pi_sq_gradSq_le_lapSq'
#print axioms E37P17.gradSq_decay_direct
