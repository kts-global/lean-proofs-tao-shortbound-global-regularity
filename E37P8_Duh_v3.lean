import E37P29_Preserve_v2
import E37P8_NL_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P8

noncomputable section

def cK (b : Fin 3 → ℝ) (k : Mode) : ℂ := 2 * π * Complex.I * ((kdot b k : ℝ) : ℂ)

lemma phaseF_eq (b : Fin 3 → ℝ) (t : ℝ) (k : Mode) : phaseF b t k = Complex.exp (-(cK b k) * (t : ℂ)) := by
  unfold phaseF cK
  congr 1
  push_cast
  ring

lemma hasDerivAt_phaseF (b : Fin 3 → ℝ) (k : Mode) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phaseF b s k) (-(cK b k) * phaseF b t k) t := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-(cK b k) * z))
      (Complex.exp (-(cK b k) * (t : ℂ)) * (-(cK b k) * 1)) (t : ℂ) :=
    ((hasDerivAt_id' (t : ℂ)).const_mul (-(cK b k))).cexp
  have h2 := h1.comp_ofReal
  simp only [phaseF_eq]
  convert h2 using 1
  ring

lemma phaseF_cont (b : Fin 3 → ℝ) (k : Mode) : Continuous fun s : ℝ => phaseF b s k :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_phaseF b k t).continuousAt

lemma mode_deriv_galF {T ν : ℝ} {u0 : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u0 u) (hd : DivFree u0)
    (b : Fin 3 → ℝ) {k : Mode} (hk : k ≠ 0) (a : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => galF b s (u s) k a)
      (-((ν * waveSq k : ℝ) : ℂ) * galF b t (u t) k a - lerayField (nonlin (galF b t (u t))) k a) t := by
  have hdu : DivFree (u t) :=
    Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u0 u hu hd t (Ioo_subset_Icc_self ht)
  have hin : InHs 2 (u t) := hu.inHs t (Ioo_subset_Icc_self ht)
  have hL := leray_nonlin_galF b t hin hdu hk a
  have hD := (hasDerivAt_phaseF b k t).mul (mode_deriv hu k a ht)
  have e : (fun s => galF b s (u s) k a) = fun s => phaseF b s k * u s k a :=
    funext fun s => galF_ne b s (u s) hk a
  rw [e, hL, galF_ne b t (u t) hk a]
  convert hD using 1
  simp only [cK]
  ring

lemma hasDerivAt_heatNeg (ν : ℝ) (k : Mode) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((heatMult ν (-s) k : ℝ) : ℂ))
      (((ν * waveSq k * heatMult ν (-s) k : ℝ)) : ℂ) s := by
  have h1 : HasDerivAt (fun s : ℝ => -(ν * waveSq k * (-s))) (ν * waveSq k) s := by
    have h0 : HasDerivAt (fun s : ℝ => -(ν * waveSq k * (-s))) (-(ν * waveSq k * (-1))) s :=
      (((hasDerivAt_id' s).neg).const_mul (ν * waveSq k)).neg
    simpa using h0
  have h2 := h1.exp
  have h3 : HasDerivAt (fun s : ℝ => heatMult ν (-s) k) (ν * waveSq k * heatMult ν (-s) k) s := by
    unfold heatMult
    convert h2 using 1
    ring
  exact h3.ofReal_comp

lemma mode_formula_of_deriv (ν : ℝ) (k : Mode) (T : ℝ) (f L : ℝ → ℂ)
    (hfc : ContinuousOn f (Icc 0 T)) (hLc : ContinuousOn L (Icc 0 T))
    (hfd : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt f (-((ν * waveSq k : ℝ) : ℂ) * f s - L s) s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    f t = (heatMult ν t k : ℂ) * (f 0 - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * L τ) := by
  have htT : t ≤ T := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hHc : Continuous fun s : ℝ => ((heatMult ν (-s) k : ℝ) : ℂ) := (hm_cont ν k).comp continuous_neg
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hsub' : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  have hgc : ContinuousOn (fun s : ℝ => ((heatMult ν (-s) k : ℝ) : ℂ) * f s) (Icc 0 t) :=
    hHc.continuousOn.mul (hfc.mono hsub)
  have hgd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun s : ℝ => ((heatMult ν (-s) k : ℝ) : ℂ) * f s)
      (-(((heatMult ν (-s) k : ℝ) : ℂ) * L s)) s := by
    intro s hs
    have h := (hasDerivAt_heatNeg ν k s).mul (hfd s (hsub' hs))
    convert h using 1
    push_cast
    ring
  have hint : IntervalIntegrable (fun s : ℝ => -(((heatMult ν (-s) k : ℝ) : ℂ) * L s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht0]
    exact (hHc.continuousOn.mul (hLc.mono hsub)).neg
  have hF := integral_eq_sub_of_hasDerivAt_of_le ht0 hgc hgd hint
  rw [intervalIntegral.integral_neg] at hF
  have h0 : ((heatMult ν (-(0 : ℝ)) k : ℝ) : ℂ) = 1 := by simp [heatMult]
  have hp : ((heatMult ν t k : ℝ) : ℂ) * ((heatMult ν (-t) k : ℝ) : ℂ) = 1 := by
    have h' : heatMult ν t k * heatMult ν (-t) k = 1 := by
      unfold heatMult
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    exact_mod_cast h'
  simp only [h0, one_mul] at hF
  have hg : ((heatMult ν (-t) k : ℝ) : ℂ) * f t =
      f 0 - ∫ τ in (0 : ℝ)..t, ((heatMult ν (-τ) k : ℝ) : ℂ) * L τ := by
    linear_combination -hF
  calc f t = (((heatMult ν t k : ℝ) : ℂ) * ((heatMult ν (-t) k : ℝ) : ℂ)) * f t := by rw [hp, one_mul]
    _ = ((heatMult ν t k : ℝ) : ℂ) * (((heatMult ν (-t) k : ℝ) : ℂ) * f t) := by ring
    _ = _ := by rw [hg]

lemma duhamel_of_mode_formula {T ν : ℝ} (v : ℝ → Field) (v0 : Field) (k : Mode)
    (hLc : ∀ a, ContinuousOn (fun τ => lerayField (nonlin (v τ)) k a) (Icc 0 T))
    (hf : ∀ a, ∀ t ∈ Icc (0 : ℝ) T, v t k a = (heatMult ν t k : ℂ) *
      (v0 k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (v τ)) k a))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    v t k = (fun a => (heatMult ν t k : ℂ) * v0 k a) -
      ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a) : Vec) := by
  have hi : IntervalIntegrable
      (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a) : Vec)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    refine continuousOn_pi.2 fun a' => ?_
    have hH : Continuous fun τ : ℝ => ((heatMult ν (t - τ) k : ℝ) : ℂ) :=
      (hm_cont ν k).comp (continuous_const.sub continuous_id)
    exact hH.continuousOn.mul ((hLc a').mono (Icc_subset_Icc_right ht.2))
  funext a
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) a).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.proj_apply] at hp
  have hmid : (((fun a => (heatMult ν t k : ℂ) * v0 k a) -
      ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a) : Vec)) a) =
      (heatMult ν t k : ℂ) * (v0 k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (v τ)) k a) := by
    rw [Pi.sub_apply, ← hp, mul_sub, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have h' : heatMult ν (t - τ) k = heatMult ν t k * heatMult ν (-τ) k := by
      unfold heatMult
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [h']
    push_cast
    ring
  rw [hmid]
  exact hf a t ht

lemma duhamel_zero_mode {T ν : ℝ} {u0 : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u0 u)
    (b : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    galF b t (u t) 0 = (fun a => (heatMult ν t 0 : ℂ) * galF b 0 u0 0 a) -
      ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) 0 : ℂ) * (lerayField (nonlin (galF b τ (u τ)))) 0 a) : Vec) := by
  have h1 : (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) 0 : ℂ) * (lerayField (nonlin (galF b τ (u τ)))) 0 a) : Vec))
      = fun _ => 0 := by
    funext τ a
    simp [lerayField, leray]
  rw [h1, intervalIntegral.integral_zero]
  funext a
  simp [galF_zero, mean_conserved hu ht, heatMult, waveSq, modeSq]

theorem galilean_mild_of_continuous {T ν : ℝ} (hT0 : 0 ≤ T) {u0 : Field} {u : ℝ → Field}
    (hu : MildSolution 2 ν T u0 u) (hd : DivFree u0) (b : Fin 3 → ℝ)
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
      hsNormSq 2 (galF b t' (u t') - galF b t (u t)) < ε) :
    MildSolution 2 ν T (galF b 0 u0) (fun t => galF b t (u t)) where
  initial := by
    show galF b 0 (u 0) = galF b 0 u0
    rw [hu.initial]
  inHs := fun t ht => inHs_galF (hu.inHs t ht) b t
  continuous := hc
  duhamel := by
    intro t ht k
    by_cases hk : k = 0
    · subst hk
      exact duhamel_zero_mode hu b ht
    · have hdu : ∀ τ ∈ Icc (0 : ℝ) T, DivFree (u τ) :=
        Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u0 u hu hd
      have hfc : ∀ a, ContinuousOn (fun s => galF b s (u s) k a) (Icc 0 T) := fun a => by
        have e : (fun s => galF b s (u s) k a) = fun s => phaseF b s k * u s k a :=
          funext fun s => galF_ne b s (u s) hk a
        rw [e]
        exact (phaseF_cont b k).continuousOn.mul (mode_cont hT0 hu k a)
      have hLc : ∀ a, ContinuousOn (fun τ => lerayField (nonlin (galF b τ (u τ))) k a) (Icc 0 T) := fun a =>
        ((phaseF_cont b k).continuousOn.mul
          ((leray_cont hu k a).add (continuousOn_const.mul (mode_cont hT0 hu k a)))).congr
          (fun τ hτ => leray_nonlin_galF b τ (hu.inHs τ hτ) (hdu τ hτ) hk a)
      have hf : ∀ a, ∀ t ∈ Icc (0 : ℝ) T, galF b t (u t) k a = (heatMult ν t k : ℂ) *
          (galF b 0 u0 k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (galF b τ (u τ))) k a) := by
        intro a t ht
        have h0 : galF b 0 (u 0) k a = galF b 0 u0 k a := by rw [hu.initial]
        have h : galF b t (u t) k a = (heatMult ν t k : ℂ) *
            (galF b 0 (u 0) k a - ∫ τ in (0 : ℝ)..t, (heatMult ν (-τ) k : ℂ) * lerayField (nonlin (galF b τ (u τ))) k a) :=
          mode_formula_of_deriv ν k T (fun s => galF b s (u s) k a)
            (fun s => lerayField (nonlin (galF b s (u s))) k a) (hfc a) (hLc a)
            (fun s hs => mode_deriv_galF hu hd b hk a hs) ht
        rw [h0] at h
        exact h
      exact duhamel_of_mode_formula (fun t => galF b t (u t)) (galF b 0 u0) k hLc hf ht

end

end E37P8

#print axioms E37P8.hasDerivAt_phaseF
#print axioms E37P8.mode_deriv_galF
#print axioms E37P8.mode_formula_of_deriv
#print axioms E37P8.duhamel_of_mode_formula
#print axioms E37P8.duhamel_zero_mode
#print axioms E37P8.galilean_mild_of_continuous
