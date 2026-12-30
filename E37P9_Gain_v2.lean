import E37P9_Comp_v1

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P9

noncomputable section

open E37P8

def SBAdm (u₀ : Field) : Prop := (∀ r : ℝ, InHs r u₀) ∧ DivFree u₀ ∧ IsRealField u₀

def endSqExact (R : ℝ) : Set ℝ :=
  {y | ∃ u₀ : Field, SBAdm u₀ ∧ hsNorm 1 u₀ = R ∧ ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∃ u : ℝ → Field,
    MildSolution 2 1 T u₀ u ∧ y = hsNormSq 1 (u T)}

def endSqBall (R : ℝ) : Set ℝ :=
  {y | ∃ u₀ : Field, SBAdm u₀ ∧ hsNorm 1 u₀ ≤ R ∧ ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∃ u : ℝ → Field,
    MildSolution 2 1 T u₀ u ∧ y = hsNormSq 1 (u T)}

def gainsMZ (R : ℝ) : Set ℝ :=
  {g | ∃ w₀ : Field, SBAdm w₀ ∧ w₀ 0 = 0 ∧ hsNorm 1 w₀ ≤ R ∧ ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∃ w : ℝ → Field,
    MildSolution 2 1 T w₀ w ∧ g = hsNormSq 1 (w T) - hsNormSq 1 w₀}

lemma hsNormSq_nn1 (f : Field) : 0 ≤ hsNormSq 1 f := OpenObligations.Torus.Fidelity.hsNormSq_nn 1 f

lemma hsNorm_nn1 (f : Field) : 0 ≤ hsNorm 1 f := Real.sqrt_nonneg _

lemma sq_hsNorm1 (f : Field) : hsNorm 1 f ^ 2 = hsNormSq 1 f := Real.sq_sqrt (hsNormSq_nn1 f)

lemma hsNormSq_le_of_norm_le {f : Field} {R : ℝ} (h : hsNorm 1 f ≤ R) : hsNormSq 1 f ≤ R ^ 2 := by
  rw [← sq_hsNorm1 f]
  exact pow_le_pow_left₀ (hsNorm_nn1 f) h 2

lemma hsNorm_le_of_sq_le {f : Field} {R : ℝ} (hR : 0 ≤ R) (h : hsNormSq 1 f ≤ R ^ 2) : hsNorm 1 f ≤ R := by
  have h1 : Real.sqrt (hsNormSq 1 f) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hR] at h1
  exact h1

lemma hsNorm_eq_of_sq_eq {f : Field} {R : ℝ} (hR : 0 ≤ R) (h : hsNormSq 1 f = R ^ 2) : hsNorm 1 f = R := by
  have h1 : Real.sqrt (hsNormSq 1 f) = Real.sqrt (R ^ 2) := by rw [h]
  rw [Real.sqrt_sq hR] at h1
  exact h1

lemma sq_eq_of_norm_eq {f : Field} {R : ℝ} (h : hsNorm 1 f = R) : hsNormSq 1 f = R ^ 2 := by
  rw [← h, sq_hsNorm1]

lemma meanfree_transport {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {u₀ : Field} (hs : ∀ r : ℝ, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) {u : ℝ → Field} (hu : MildSolution 2 1 T u₀ u) :
    MildSolution 2 1 T (galF (meanB u₀) 0 u₀) (fun t => galF (meanB u₀) t (u t)) ∧ (galF (meanB u₀) 0 u₀) 0 = 0 ∧
      hsNormSq 1 (galF (meanB u₀) 0 u₀) + ∑ a, ‖u₀ 0 a‖ ^ 2 = hsNormSq 1 u₀ ∧
      hsNormSq 1 (galF (meanB u₀) T (u T)) + ∑ a, ‖u₀ 0 a‖ ^ 2 = hsNormSq 1 (u T) := by
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
  have hv := galTransport_holds (meanB u₀) u₀ T hT0 hT1 hd u hu
  have hz : galF (meanB u₀) 0 u₀ 0 = 0 := funext fun a => galF_meanB_zero hr 0 a
  have hN0 := hsNormSq_meanfree 1 (hs 1) (fun a => galF_meanB_zero hr 0 a)
    (fun k hk a => norm_galF_ne (meanB u₀) 0 u₀ hk a)
  have hmT : ∀ a, u T 0 a = u₀ 0 a := fun a => mean_conserved hu hTT a
  have hvT0 : ∀ a, galF (meanB u₀) T (u T) 0 a = 0 := by
    intro a
    have h := galF_meanB_zero hr T a
    rw [galF_zero] at h ⊢
    rw [hmT a]
    exact h
  have huT1 : InHs 1 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T hTT)
  have hN1 := hsNormSq_meanfree 1 huT1 hvT0 (fun k hk a => norm_galF_ne (meanB u₀) T (u T) hk a)
  have hm : ∑ a, ‖u T 0 a‖ ^ 2 = ∑ a, ‖u₀ 0 a‖ ^ 2 := by simp [hmT]
  rw [hm] at hN1
  exact ⟨hv, hz, hN0, hN1⟩

lemma sbadm_meanfree {u₀ : Field} (hs : ∀ r : ℝ, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀) :
    SBAdm (galF (meanB u₀) 0 u₀) :=
  ⟨fun r => inHs_galF (hs r) _ 0, divFree_galF hd _ 0, real_galF hr _ 0⟩

theorem endSqExact_eq (R : ℝ) (hR : 0 ≤ R) : endSqExact R = (fun g => R ^ 2 + g) '' gainsMZ R := by
  ext y
  constructor
  · rintro ⟨u₀, ⟨hs, hd, hr⟩, hn, T, hT0, hT1, u, hu, rfl⟩
    obtain ⟨hv, hz, hN0, hN1⟩ := meanfree_transport hT0 hT1 hs hd hr hu
    have hx : hsNormSq 1 u₀ = R ^ 2 := sq_eq_of_norm_eq hn
    refine ⟨hsNormSq 1 (galF (meanB u₀) T (u T)) - hsNormSq 1 (galF (meanB u₀) 0 u₀), ⟨galF (meanB u₀) 0 u₀, sbadm_meanfree hs hd hr, hz, ?_, T, hT0, hT1, fun t => galF (meanB u₀) t (u t), hv, rfl⟩, ?_⟩
    · apply hsNorm_le_of_sq_le hR
      have : 0 ≤ ∑ a, ‖u₀ 0 a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      linarith
    · show R ^ 2 + (hsNormSq 1 (galF (meanB u₀) T (u T)) - hsNormSq 1 (galF (meanB u₀) 0 u₀)) = hsNormSq 1 (u T)
      linarith
  · rintro ⟨g, ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, rfl⟩, rfl⟩
    have hs0 : hsNormSq 1 w₀ ≤ R ^ 2 := hsNormSq_le_of_norm_le hn
    have hc : 0 ≤ R ^ 2 - hsNormSq 1 w₀ := by linarith
    set c : ℝ := Real.sqrt (R ^ 2 - hsNormSq 1 w₀) with hc_def
    have hc2 : c ^ 2 = R ^ 2 - hsNormSq 1 w₀ := Real.sq_sqrt hc
    set b : Fin 3 → ℝ := ![c, 0, 0] with hb_def
    have hb : ∑ a, (b a) ^ 2 = R ^ 2 - hsNormSq 1 w₀ := by
      simp [hb_def, Fin.sum_univ_three, hc2]
    have hv := galTransport_holds b w₀ T hT0 hT1 hd w hw
    have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
    have hwT0 : w T 0 = 0 := by
      funext a
      rw [mean_conserved hw hTT a, hz]
    have e0 := energy_add_constant 1 (hs 1) hz b 0
    have eT := energy_add_constant 1 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)) hwT0 b T
    refine ⟨galF b 0 w₀, ⟨fun r => inHs_galF (hs r) _ 0, divFree_galF hd _ 0, real_galF hr _ 0⟩, ?_, T, hT0, hT1,
      fun t => galF b t (w t), hv, ?_⟩
    · apply hsNorm_eq_of_sq_eq hR
      rw [e0, hb]
      ring
    · show R ^ 2 + (hsNormSq 1 (w T) - hsNormSq 1 w₀) = hsNormSq 1 (galF b T (w T))
      rw [eT, hb]
      ring

lemma gainsMZ_mono {r R : ℝ} (h : r ≤ R) : gainsMZ r ⊆ gainsMZ R := by
  rintro g ⟨w₀, hadm, hz, hn, rest⟩
  exact ⟨w₀, hadm, hz, hn.trans h, rest⟩

theorem gain_bound_iff (R : ℝ) (hR : 0 ≤ R) (C : ℝ) :
    (∀ g ∈ gainsMZ R, g ≤ C) ↔ (∀ y ∈ endSqBall R, y ≤ R ^ 2 + C) := by
  constructor
  · intro h y hy
    obtain ⟨u₀, hadm, hn, rest⟩ := hy
    set r : ℝ := hsNorm 1 u₀ with hr_def
    have hr0 : 0 ≤ r := hsNorm_nn1 u₀
    have hmem : y ∈ endSqExact r := ⟨u₀, hadm, rfl, rest⟩
    rw [endSqExact_eq r hr0] at hmem
    obtain ⟨g, hg, rfl⟩ := hmem
    have h1 := h g (gainsMZ_mono hn hg)
    have h2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hn 2
    show r ^ 2 + g ≤ R ^ 2 + C
    linarith
  · intro h g hg
    have hmem : R ^ 2 + g ∈ endSqExact R := by
      rw [endSqExact_eq R hR]
      exact ⟨g, hg, rfl⟩
    obtain ⟨u₀, hadm, hn, rest⟩ := hmem
    have := h (R ^ 2 + g) ⟨u₀, hadm, hn.le, rest⟩
    linarith

theorem gains_bdd_iff_outputs_bdd (R : ℝ) : BddAbove (gainsMZ R) ↔ BddAbove (mzOutputs R) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.sqrt (max 0 (R ^ 2 + C)), ?_⟩
    rintro y ⟨v, hv, hd, hr, hz, hn, t, ht, ht1, u, hu, rfl⟩
    have hg : hsNormSq 1 (u t) - hsNormSq 1 v ≤ C := hC ⟨v, ⟨hv, hd, hr⟩, hz, hn, t, ht, ht1, u, hu, rfl⟩
    have h0 : hsNormSq 1 v ≤ R ^ 2 := hsNormSq_le_of_norm_le hn
    show Real.sqrt (hsNormSq 1 (u t)) ≤ Real.sqrt (max 0 (R ^ 2 + C))
    apply Real.sqrt_le_sqrt
    exact le_trans (by linarith) (le_max_right _ _)
  · rintro ⟨B, hB⟩
    refine ⟨B ^ 2, ?_⟩
    rintro g ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, rfl⟩
    have hy : hsNorm 1 (w T) ≤ B := hB ⟨w₀, hs, hd, hr, hz, hn, T, hT0, hT1, w, hw, rfl⟩
    have h1 : hsNormSq 1 (w T) ≤ B ^ 2 := hsNormSq_le_of_norm_le hy
    have h2 := hsNormSq_nn1 w₀
    linarith

theorem shortBound_iff_gains_bdd : OpenObligations.Torus.Tao.ShortBound ↔ ∀ R : ℝ, BddAbove (gainsMZ R) := by
  rw [shortBound_iff_meanZero, meanZero_iff_bddAbove]
  exact forall_congr' fun R => (gains_bdd_iff_outputs_bdd R).symm

end

end E37P9

#print axioms E37P9.meanfree_transport
#print axioms E37P9.sbadm_meanfree
#print axioms E37P9.endSqExact_eq
#print axioms E37P9.gainsMZ_mono
#print axioms E37P9.gain_bound_iff
#print axioms E37P9.gains_bdd_iff_outputs_bdd
#print axioms E37P9.shortBound_iff_gains_bdd
