import E37_WhatSurvives

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P8

noncomputable section

def kdot (b : Fin 3 → ℝ) (k : Mode) : ℝ := ∑ i, (k i : ℝ) * b i

lemma kdot_zero (b : Fin 3 → ℝ) : kdot b 0 = 0 := by simp [kdot]

lemma kdot_add (b : Fin 3 → ℝ) (j k : Mode) : kdot b (j + k) = kdot b j + kdot b k := by
  simp [kdot, Finset.sum_add_distrib, add_mul]

lemma kdot_neg (b : Fin 3 → ℝ) (k : Mode) : kdot b (-k) = -kdot b k := by
  simp [kdot, Finset.sum_neg_distrib]

def phaseF (b : Fin 3 → ℝ) (t : ℝ) (k : Mode) : ℂ :=
  Complex.exp (((-(2 * π * kdot b k * t) : ℝ) : ℂ) * Complex.I)

lemma norm_phaseF (b : Fin 3 → ℝ) (t : ℝ) (k : Mode) : ‖phaseF b t k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phaseF_zero_mode (b : Fin 3 → ℝ) (t : ℝ) : phaseF b t 0 = 1 := by
  simp [phaseF, kdot_zero]

lemma phaseF_time_zero (b : Fin 3 → ℝ) (k : Mode) : phaseF b 0 k = 1 := by
  simp [phaseF]

lemma phaseF_add (b : Fin 3 → ℝ) (t : ℝ) (j k : Mode) :
    phaseF b t (j + k) = phaseF b t j * phaseF b t k := by
  unfold phaseF
  rw [← Complex.exp_add, kdot_add]
  congr 1
  push_cast
  ring

lemma phaseF_neg (b : Fin 3 → ℝ) (t : ℝ) (k : Mode) : phaseF b t (-k) = star (phaseF b t k) := by
  unfold phaseF
  show _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  rw [kdot_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def galF (b : Fin 3 → ℝ) (t : ℝ) (u : Field) : Field :=
  fun k a => phaseF b t k * u k a + (if k = 0 then (b a : ℂ) else 0)

lemma galF_ne (b : Fin 3 → ℝ) (t : ℝ) (u : Field) {k : Mode} (hk : k ≠ 0) (a : Fin 3) :
    galF b t u k a = phaseF b t k * u k a := by
  simp [galF, hk]

lemma galF_zero (b : Fin 3 → ℝ) (t : ℝ) (u : Field) (a : Fin 3) :
    galF b t u 0 a = u 0 a + (b a : ℂ) := by
  simp [galF, phaseF_zero_mode]

lemma galF_time_zero (b : Fin 3 → ℝ) (u : Field) : galF b 0 u = fun k a => u k a + (if k = 0 then (b a : ℂ) else 0) := by
  funext k a
  simp [galF, phaseF_time_zero]

lemma norm_galF_ne (b : Fin 3 → ℝ) (t : ℝ) (u : Field) {k : Mode} (hk : k ≠ 0) (a : Fin 3) :
    ‖galF b t u k a‖ = ‖u k a‖ := by
  rw [galF_ne b t u hk a, norm_mul, norm_phaseF, one_mul]

lemma modeE_galF_ne (b : Fin 3 → ℝ) (t : ℝ) (u : Field) {k : Mode} (hk : k ≠ 0) :
    modeE (galF b t u) k = modeE u k := by
  unfold modeE
  exact Finset.sum_congr rfl fun a _ => by rw [norm_galF_ne b t u hk a]

lemma waveSq_zero' : waveSq 0 = 0 := by simp [waveSq, modeSq]

theorem gradSq_galF (b : Fin 3 → ℝ) (t : ℝ) (u : Field) : gradSq (galF b t u) = gradSq u := by
  unfold gradSq
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    rw [waveSq_zero']
    simp
  · rw [modeE_galF_ne b t u hk]

lemma divFree_galF {u : Field} (hd : DivFree u) (b : Fin 3 → ℝ) (t : ℝ) : DivFree (galF b t u) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp
  · have h : ∑ i, (k i : ℂ) * galF b t u k i = phaseF b t k * ∑ i, (k i : ℂ) * u k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [galF_ne b t u hk i]
      ring
    rw [h, hd k, mul_zero]

lemma real_galF {u : Field} (hr : IsRealField u) (b : Fin 3 → ℝ) (t : ℝ) : IsRealField (galF b t u) := by
  intro k a
  by_cases hk : k = 0
  · subst hk
    have h := hr 0 a
    simp only [neg_zero] at h ⊢
    simp only [galF_zero]
    rw [star_add, ← h]
    simp
  · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [galF_ne b t u hk' a, galF_ne b t u hk a, phaseF_neg, hr k a, star_mul']

lemma weight_zero_mode (s : ℝ) : weight s 0 = 1 := by simp [weight, modeSq]

lemma hsNormSqS_zero_shift (s : ℝ) (f g : Mode → ℂ) (hf : InHsS s f)
    (hgk : ∀ k : Mode, k ≠ 0 → ‖g k‖ = ‖f k‖) :
    InHsS s g ∧ hsNormSqS s g = hsNormSqS s f + (‖g 0‖ ^ 2 - ‖f 0‖ ^ 2) := by
  have hw0 := weight_zero_mode s
  have e : (fun k : Mode => weight s k ^ 2 * ‖g k‖ ^ 2) =
      fun k => weight s k ^ 2 * ‖f k‖ ^ 2 + (if k = 0 then ‖g 0‖ ^ 2 - ‖f 0‖ ^ 2 else 0) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, hw0]
      ring
    · rw [if_neg hk, hgk k hk]
      ring
  have hc : Summable fun k : Mode => (if k = 0 then ‖g 0‖ ^ 2 - ‖f 0‖ ^ 2 else 0) :=
    (hasSum_ite_eq (0 : Mode) _).summable
  have hS : Summable fun k : Mode => weight s k ^ 2 * ‖g k‖ ^ 2 := by
    rw [e]
    exact hf.add hc
  refine ⟨hS, ?_⟩
  unfold hsNormSqS
  rw [e, Summable.tsum_add hf hc, (hasSum_ite_eq (0 : Mode) _).tsum_eq]

lemma inHs_galF {s : ℝ} {u : Field} (hu : InHs s u) (b : Fin 3 → ℝ) (t : ℝ) : InHs s (galF b t u) :=
  fun i => (hsNormSqS_zero_shift s _ _ (hu i) (fun k hk => norm_galF_ne b t u hk i)).1

theorem hsNormSq_zero_shift (s : ℝ) {u v : Field} (hu : InHs s u)
    (hvk : ∀ k : Mode, k ≠ 0 → ∀ a, ‖v k a‖ = ‖u k a‖) :
    hsNormSq s v = hsNormSq s u + ∑ a, (‖v 0 a‖ ^ 2 - ‖u 0 a‖ ^ 2) := by
  unfold hsNormSq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    (hsNormSqS_zero_shift s _ _ (hu a) (fun k hk => hvk k hk a)).2

theorem hsNormSq_galF (s : ℝ) {u : Field} (hu : InHs s u) (b : Fin 3 → ℝ) (t : ℝ) :
    hsNormSq s (galF b t u) = hsNormSq s u + ∑ a, (‖u 0 a + (b a : ℂ)‖ ^ 2 - ‖u 0 a‖ ^ 2) := by
  rw [hsNormSq_zero_shift s hu (fun k hk a => norm_galF_ne b t u hk a)]
  simp only [galF_zero]

theorem energy_add_constant (s : ℝ) {u : Field} (hu : InHs s u) (h0 : u 0 = 0) (b : Fin 3 → ℝ) (t : ℝ) :
    hsNormSq s (galF b t u) = hsNormSq s u + ∑ a, (b a) ^ 2 := by
  rw [hsNormSq_galF s hu b t]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [h0]

lemma real_zero_mode {u : Field} (hr : IsRealField u) (a : Fin 3) : u 0 a = (((u 0 a).re : ℝ) : ℂ) := by
  have h := hr 0 a
  simp only [neg_zero] at h
  exact (Complex.conj_eq_iff_re.mp (show (starRingEnd ℂ) (u 0 a) = u 0 a from h.symm)).symm

def meanB (u : Field) : Fin 3 → ℝ := fun a => -((u 0 a).re)

lemma galF_meanB_zero {u : Field} (hr : IsRealField u) (t : ℝ) (a : Fin 3) :
    galF (meanB u) t u 0 a = 0 := by
  rw [galF_zero, meanB]
  have h := real_zero_mode hr a
  calc u 0 a + ((-((u 0 a).re) : ℝ) : ℂ) = (((u 0 a).re : ℝ) : ℂ) + ((-((u 0 a).re) : ℝ) : ℂ) := by rw [← h]
    _ = 0 := by push_cast; ring

theorem hsNormSq_meanfree (s : ℝ) {u v : Field} (hu : InHs s u) (hv0 : ∀ a, v 0 a = 0)
    (hvk : ∀ k : Mode, k ≠ 0 → ∀ a, ‖v k a‖ = ‖u k a‖) :
    hsNormSq s v + ∑ a, ‖u 0 a‖ ^ 2 = hsNormSq s u := by
  have h := hsNormSq_zero_shift s hu hvk
  have e : ∑ a, (‖v 0 a‖ ^ 2 - ‖u 0 a‖ ^ 2) = - ∑ a, ‖u 0 a‖ ^ 2 := by
    simp [hv0, Finset.sum_neg_distrib]
  rw [e] at h
  linarith

lemma mean_conserved {T ν : ℝ} {u0 : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u0 u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (a : Fin 3) : u t 0 a = u0 0 a := by
  rw [mode_formula hu 0 a ht]
  have h1 : ∀ τ : ℝ, (heatMult ν (-τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 a = 0 := by
    intro τ
    simp [lerayField, leray]
  simp [heatMult, waveSq, modeSq, lerayField, leray]

def GalTransport : Prop :=
  ∀ (b : Fin 3 → ℝ) (u0 : Field) (T : ℝ), 0 < T → T ≤ 1 → DivFree u0 → ∀ u : ℝ → Field,
    MildSolution 2 1 T u0 u → MildSolution 2 1 T (galF b 0 u0) (fun t => galF b t (u t))

def MeanZeroShortBound : Prop :=
  ∃ G : ℝ → ℝ, Monotone G ∧ ∀ u0 : Field, (∀ r : ℝ, InHs r u0) → DivFree u0 → IsRealField u0 → u0 0 = 0 →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u0 u → hsNorm 1 (u T) ≤ G (hsNorm 1 u0)

theorem meanZero_of_shortBound (h : OpenObligations.Torus.Tao.ShortBound) : MeanZeroShortBound := by
  obtain ⟨G, hG, hb⟩ := h
  exact ⟨G, hG, fun u0 hs hd hr _ T hT0 hT1 u hu => hb u0 hs hd hr T hT0 hT1 u hu⟩

theorem shortBound_of_meanZero (hT : GalTransport) (hM : MeanZeroShortBound) :
    OpenObligations.Torus.Tao.ShortBound := by
  obtain ⟨G0, hmono, hG0⟩ := hM
  refine ⟨fun r => Real.sqrt ((max r 0) ^ 2 + (max (G0 r) 0) ^ 2), ?_, ?_⟩
  · intro r r' h
    apply Real.sqrt_le_sqrt
    have h1 : max r 0 ≤ max r' 0 := max_le_max h le_rfl
    have h2 : max (G0 r) 0 ≤ max (G0 r') 0 := max_le_max (hmono h) le_rfl
    have h1' : 0 ≤ max r 0 := le_max_right _ _
    have h2' : 0 ≤ max (G0 r) 0 := le_max_right _ _
    nlinarith [pow_le_pow_left₀ h1' h1 2, pow_le_pow_left₀ h2' h2 2]
  · intro u0 hs hd hr T hT0 hT1 u hu
    have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
    have hv := hT (meanB u0) u0 T hT0 hT1 hd u hu
    have hv0 : ∀ r : ℝ, InHs r (galF (meanB u0) 0 u0) := fun r => inHs_galF (hs r) _ 0
    have hvd : DivFree (galF (meanB u0) 0 u0) := divFree_galF hd _ 0
    have hvr : IsRealField (galF (meanB u0) 0 u0) := real_galF hr _ 0
    have hvz : galF (meanB u0) 0 u0 0 = 0 := funext fun a => galF_meanB_zero hr 0 a
    have hres := hG0 (galF (meanB u0) 0 u0) hv0 hvd hvr hvz T hT0 hT1 _ hv
    have hmT : ∀ a, u T 0 a = u0 0 a := fun a => mean_conserved hu hTT a
    have hvT0 : ∀ a, galF (meanB u0) T (u T) 0 a = 0 := by
      intro a
      have h := galF_meanB_zero hr T a
      rw [galF_zero] at h ⊢
      rw [hmT a]
      exact h
    have huT1 : InHs 1 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T hTT)
    have hN1 := hsNormSq_meanfree 1 huT1 hvT0 (fun k hk a => norm_galF_ne (meanB u0) T (u T) hk a)
    have hN0 := hsNormSq_meanfree 1 (hs 1) (fun a => galF_meanB_zero hr 0 a)
      (fun k hk a => norm_galF_ne (meanB u0) 0 u0 hk a)
    have hm : ∑ a, ‖u T 0 a‖ ^ 2 = ∑ a, ‖u0 0 a‖ ^ 2 := by simp [hmT]
    rw [hm] at hN1
    have hmean_nn : 0 ≤ ∑ a, ‖u0 0 a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hX0_nn := OpenObligations.Torus.Fidelity.hsNormSq_nn 1 (galF (meanB u0) 0 u0)
    have hXT_nn := OpenObligations.Torus.Fidelity.hsNormSq_nn 1 (galF (meanB u0) T (u T))
    have hu0_nn := OpenObligations.Torus.Fidelity.hsNormSq_nn 1 u0
    set r := hsNorm 1 u0 with hr_def
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = hsNormSq 1 u0 := Real.sq_sqrt hu0_nn
    have hv0le : hsNorm 1 (galF (meanB u0) 0 u0) ≤ r := by
      apply Real.sqrt_le_sqrt
      linarith
    have hvn : hsNorm 1 ((fun t => galF (meanB u0) t (u t)) T) ≤ G0 r := hres.trans (hmono hv0le)
    have hvn' : hsNorm 1 (galF (meanB u0) T (u T)) ≤ G0 r := hvn
    have hvn0 : 0 ≤ hsNorm 1 (galF (meanB u0) T (u T)) := Real.sqrt_nonneg _
    have hG0r : 0 ≤ G0 r := hvn0.trans hvn'
    have hXsq : hsNormSq 1 (galF (meanB u0) T (u T)) ≤ (G0 r) ^ 2 := by
      have h := pow_le_pow_left₀ hvn0 hvn' 2
      have e : hsNorm 1 (galF (meanB u0) T (u T)) ^ 2 = hsNormSq 1 (galF (meanB u0) T (u T)) :=
        Real.sq_sqrt hXT_nn
      linarith
    show hsNorm 1 (u T) ≤ Real.sqrt ((max r 0) ^ 2 + (max (G0 r) 0) ^ 2)
    rw [max_eq_left hr0, max_eq_left hG0r]
    show Real.sqrt (hsNormSq 1 (u T)) ≤ _
    apply Real.sqrt_le_sqrt
    linarith

end

end E37P8

#print axioms E37P8.phaseF_add
#print axioms E37P8.phaseF_neg
#print axioms E37P8.gradSq_galF
#print axioms E37P8.divFree_galF
#print axioms E37P8.real_galF
#print axioms E37P8.inHs_galF
#print axioms E37P8.hsNormSq_galF
#print axioms E37P8.energy_add_constant
#print axioms E37P8.hsNormSq_meanfree
#print axioms E37P8.mean_conserved
#print axioms E37P8.meanZero_of_shortBound
#print axioms E37P8.shortBound_of_meanZero
