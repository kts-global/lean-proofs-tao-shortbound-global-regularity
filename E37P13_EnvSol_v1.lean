import E37P13_Sharp_v1
import E37P13_Env_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P13

theorem shared_bound {E0 ET G0 GT p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hET : 0 ≤ ET) (hG0 : 0 ≤ G0)
    (hle : ET ≤ E0) (hG : GT ≤ G0 * Real.exp (C * (E0 - ET))) :
    ET + GT / p ≤ ((E0 + G0 / p) - (E0 - ET)) * Real.exp (C * (E0 - ET)) := by
  have hone : 1 ≤ Real.exp (C * (E0 - ET)) := Real.one_le_exp (mul_nonneg hC (by linarith))
  have h1 : GT / p ≤ G0 / p * Real.exp (C * (E0 - ET)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hG hp.le
  have h2 : ET ≤ ET * Real.exp (C * (E0 - ET)) := by nlinarith [mul_nonneg hET (sub_nonneg.2 hone)]
  have h3 : ((E0 + G0 / p) - (E0 - ET)) * Real.exp (C * (E0 - ET)) =
      ET * Real.exp (C * (E0 - ET)) + G0 / p * Real.exp (C * (E0 - ET)) := by ring
  rw [h3]
  linarith

theorem spectral_half {E0 ET G0 b p : ℝ} (hp : 0 < p) (hb0 : 0 ≤ b) (hbE : b ≤ ET) (hG : p * (E0 - b) ≤ G0) :
    E0 - ET ≤ (E0 + G0 / p) / 2 := by
  have h1 : p * (E0 - b) / p ≤ G0 / p := div_le_div_of_nonneg_right hG hp.le
  have h2 : p * (E0 - b) / p = E0 - b := by field_simp
  linarith

theorem env_le_exp_half {C R2 : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R2) : env C R2 ≤ R2 * Real.exp (C * R2 / 2) := by
  apply csSup_le (envSet_nonempty hR)
  rintro y ⟨z, ⟨hz0, hz1⟩, rfl⟩
  have h1 : R2 - z ≤ R2 := by linarith
  have h2 : C * z ≤ C * R2 / 2 := by
    have := mul_le_mul_of_nonneg_left hz1 hC
    linarith
  exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le hR

end E37P13

namespace OpenObligations.Torus.Energy

noncomputable section

lemma p13_one_le_modeSq {k : Mode} (hk : k ≠ 0) : 1 ≤ modeSq k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by
    have h0 : 0 < (k i) ^ 2 := by positivity
    have h2 : (1 : ℤ) ≤ (k i) ^ 2 := by linarith
    exact_mod_cast h2
  have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k := by
    unfold modeSq
    exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

lemma p13_four_pi_sq_le_waveSq {k : Mode} (hk : k ≠ 0) : 4 * π ^ 2 ≤ waveSq k := by
  unfold waveSq
  have h := p13_one_le_modeSq hk
  have hp : 0 < 4 * π ^ 2 := by positivity
  nlinarith

theorem gradSq_gap {f : Field} (h1 : InHs 1 f) (h0 : InHs 0 f) :
    4 * π ^ 2 * (hsNormSq 0 f - modeE f 0) ≤ gradSq f := by
  have hs := (h1_split h1 h0).1
  have hE := hasSum_l2 h0
  have hsub : HasSum (fun k => modeE f k - (if k = 0 then modeE f 0 else 0)) (hsNormSq 0 f - modeE f 0) :=
    hE.sub (hasSum_ite_eq 0 (modeE f 0))
  have hg := hsub.mul_left (4 * π ^ 2)
  have hle : ∀ k, 4 * π ^ 2 * (modeE f k - (if k = 0 then modeE f 0 else 0)) ≤ waveSq k * modeE f k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [waveSq, modeSq]
    · rw [if_neg hk, sub_zero]
      exact mul_le_mul_of_nonneg_right (p13_four_pi_sq_le_waveSq hk) (modeE_nn f k)
  unfold gradSq
  exact hasSum_le hle hg hs.hasSum

theorem zero_mode_const {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : u t 0 = u₀ 0 := by
  have h := hu.duhamel t ht 0
  have hw : waveSq 0 = 0 := by simp [waveSq, modeSq]
  have hh : heatMult ν t 0 = 1 := by simp [heatMult, hw]
  have hl : ∀ τ : ℝ, (lerayField (nonlin (u τ))) 0 = 0 := fun τ => by simp [lerayField, leray]
  have hi : (∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) 0 : ℂ) * (lerayField (nonlin (u τ))) 0 a) : Vec)) = 0 := by
    have e : (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) 0 : ℂ) * (lerayField (nonlin (u τ))) 0 a) : Vec)) =
        fun _ => (0 : Vec) := by
      funext τ a
      simp [hl τ]
    rw [e]
    simp
  rw [h, hi, hh]
  funext a
  simp

theorem hsNormSq_le_env_of_severityAE {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2) :
    hsNorm 1 (u T) ^ 2 ≤ E37P13.env C (hsNorm 1 u₀ ^ 2) := by
  obtain ⟨hL, hR, hE, hET, -, -⟩ := shortBound_data hs hd hr hT hu
  have hmain := gradSq_energy_comparison_ae hu hd hr hT hC hsev T ⟨hT, le_rfl⟩
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hG0 := gradSq_nn u₀
  have hGT := gradSq_nn (u T)
  have hE0 := hsNormSq_nn 0 u₀
  have hLsq : hsNorm 1 (u T) ^ 2 = hsNormSq 0 (u T) + gradSq (u T) / (4 * π ^ 2) := by
    rw [hL, Real.sq_sqrt (add_nonneg hE (div_nonneg hGT hp.le))]
  have hRsq : hsNorm 1 u₀ ^ 2 = hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2) := by
    rw [hR, Real.sq_sqrt (add_nonneg hE0 (div_nonneg hG0 hp.le))]
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hb : modeE (u T) 0 = modeE u₀ 0 := by
    unfold modeE
    rw [zero_mode_const hu hTmem]
  have hb0 : 0 ≤ modeE u₀ 0 := modeE_nn u₀ 0
  have hbE : modeE (u T) 0 ≤ hsNormSq 0 (u T) := by
    have hh := hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T hTmem) : InHs 0 (u T))
    exact le_hasSum hh 0 (fun j _ => modeE_nn (u T) j)
  have hbE' : modeE u₀ 0 ≤ hsNormSq 0 (u T) := by
    rw [← hb]
    exact hbE
  have hgap := gradSq_gap (hs 1) (hs 0)
  have hA := E37P13.shared_bound hp hC hE hG0 hET hmain
  have hz0 : 0 ≤ hsNormSq 0 u₀ - hsNormSq 0 (u T) := by linarith
  have hz1 := E37P13.spectral_half hp hb0 hbE' hgap
  rw [← hRsq] at hA hz1
  have hR2nn : 0 ≤ hsNorm 1 u₀ ^ 2 := sq_nonneg _
  have hz : hsNormSq 0 u₀ - hsNormSq 0 (u T) ∈ Icc (0 : ℝ) (hsNorm 1 u₀ ^ 2 / 2) := ⟨hz0, hz1⟩
  have hle := E37P13.le_env hC hR2nn hz
  rw [hLsq]
  exact hA.trans hle

theorem shortBound_of_severityAE_env : QuadraticSeverityAE → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => Real.sqrt (E37P13.env (c a) (max a 0 ^ 2)), ?_, ?_⟩
  · intro a b hab
    apply Real.sqrt_le_sqrt
    exact E37P13.env_mono (hc0 a) (hcm hab) (sq_nonneg _)
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2)
  · intro u₀ hs hd hr T hT hT1 u hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hmain := hsNormSq_le_env_of_severityAE hs hu hd hr hT.le (hc0 (hsNorm 1 u₀)) hq'
    have hnn : 0 ≤ hsNorm 1 u₀ := by
      obtain ⟨-, hR, -⟩ := shortBound_data hs hd hr hT.le hu
      rw [hR]
      exact Real.sqrt_nonneg _
    have hnT : 0 ≤ hsNorm 1 (u T) := by
      unfold hsNorm
      exact Real.sqrt_nonneg _
    show hsNorm 1 (u T) ≤ Real.sqrt (E37P13.env (c (hsNorm 1 u₀)) (max (hsNorm 1 u₀) 0 ^ 2))
    rw [max_eq_left hnn]
    calc hsNorm 1 (u T) = Real.sqrt (hsNorm 1 (u T) ^ 2) := (Real.sqrt_sq hnT).symm
      _ ≤ _ := Real.sqrt_le_sqrt hmain

theorem hsNorm_le_of_severityAE_small {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2)
    (hsmall : C * hsNorm 1 u₀ ^ 2 ≤ 1) :
    hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
  have h := hsNormSq_le_env_of_severityAE hs hu hd hr hT hC hsev
  have h2 := E37P13.env_le_small hC (sq_nonneg _) hsmall
  have hnn : 0 ≤ hsNorm 1 u₀ := by
    obtain ⟨-, hR, -⟩ := shortBound_data hs hd hr hT hu
    rw [hR]
    exact Real.sqrt_nonneg _
  by_contra hcon
  push_neg at hcon
  nlinarith [h.trans h2, mul_pos (sub_pos.2 hcon) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hnn hcon) hnn)]

end

end OpenObligations.Torus.Energy

#print axioms E37P13.shared_bound
#print axioms E37P13.spectral_half
#print axioms E37P13.env_le_exp_half
#print axioms OpenObligations.Torus.Energy.gradSq_gap
#print axioms OpenObligations.Torus.Energy.zero_mode_const
#print axioms OpenObligations.Torus.Energy.hsNormSq_le_env_of_severityAE
#print axioms OpenObligations.Torus.Energy.shortBound_of_severityAE_env
#print axioms OpenObligations.Torus.Energy.hsNorm_le_of_severityAE_small
