import E37P9_Gain_v2

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P9

noncomputable section

open E37P8

def Form1 (R C : ℝ) : Prop :=
  ∀ w₀ : Field, SBAdm w₀ → w₀ 0 = 0 → hsNorm 1 w₀ ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ w : ℝ → Field,
    MildSolution 2 1 T w₀ w → (∫ t in (0 : ℝ)..T, stretching (w t)) ≤ (∫ t in (0 : ℝ)..T, lapSq (w t)) + C

def Form2 (R C : ℝ) : Prop :=
  ∀ w₀ : Field, SBAdm w₀ → w₀ 0 = 0 → hsNorm 1 w₀ ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ w : ℝ → Field,
    MildSolution 2 1 T w₀ w → (∫ t in (0 : ℝ)..T, max (stretching (w t) - lapSq (w t)) 0) ≤ C

lemma gradSq_nn' (f : Field) : 0 ≤ gradSq f := tsum_nonneg fun k => mul_nonneg (waveSq_nn k) (modeE_nn f k)

theorem gain_le_of_form1 {R C : ℝ} (h : Form1 R C) : ∀ g ∈ gainsMZ R, g ≤ 2 * C / (4 * π ^ 2) := by
  rintro g ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, rfl⟩
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
  have hA := h w₀ ⟨hs, hd, hr⟩ hz hn T hT0 hT1 w hw
  obtain ⟨-, -, hbal⟩ := gradient_balance hT0.le one_pos hw hd hr
  obtain ⟨hint, hen⟩ := energy_identity hT0.le one_pos hw hd hr
  have hG : 0 ≤ ∫ t in (0 : ℝ)..T, gradSq (w t) := intervalIntegral.integral_nonneg hT0.le fun t _ => gradSq_nn' (w t)
  have hwT1 : InHs 1 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have hwT0 : InHs 0 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have e1 := (h1_split hwT1 hwT0).2
  have e0 := (h1_split (hs 1) (hs 0)).2
  have hp : 0 < 4 * π ^ 2 := by positivity
  have hG' : gradSq (w T) - gradSq w₀ ≤ 2 * C := by linarith
  have hE : hsNormSq 0 (w T) ≤ hsNormSq 0 w₀ := by linarith
  rw [e1, e0]
  have : gradSq (w T) / (4 * π ^ 2) - gradSq w₀ / (4 * π ^ 2) ≤ 2 * C / (4 * π ^ 2) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hG' hp.le
  linarith

theorem form2_imp_form1 {R C : ℝ} (h : Form2 R C) : Form1 R C := by
  intro w₀ hadm hz hn T hT0 hT1 w hw
  obtain ⟨hs, hd, hr⟩ := hadm
  obtain ⟨hl, hS, -⟩ := gradient_balance hT0.le one_pos hw hd hr
  have hD : IntervalIntegrable (fun t => stretching (w t) - lapSq (w t)) volume 0 T := hS.sub hl
  have hpos : IntervalIntegrable (fun t => max (stretching (w t) - lapSq (w t)) 0) volume 0 T := ⟨hD.1.pos_part, hD.2.pos_part⟩
  have hle : (∫ t in (0 : ℝ)..T, (stretching (w t) - lapSq (w t))) ≤ ∫ t in (0 : ℝ)..T, max (stretching (w t) - lapSq (w t)) 0 :=
    intervalIntegral.integral_mono_on hT0.le hD hpos fun t _ => le_max_left _ _
  rw [intervalIntegral.integral_sub hS hl] at hle
  have := h w₀ ⟨hs, hd, hr⟩ hz hn T hT0 hT1 w hw
  linarith

theorem shortBound_of_form1 (h : ∀ R : ℝ, ∃ C : ℝ, Form1 R C) : OpenObligations.Torus.Tao.ShortBound := by
  rw [shortBound_iff_gains_bdd]
  intro R
  obtain ⟨C, hC⟩ := h R
  exact ⟨2 * C / (4 * π ^ 2), gain_le_of_form1 hC⟩

theorem shortBound_of_form2 (h : ∀ R : ℝ, ∃ C : ℝ, Form2 R C) : OpenObligations.Torus.Tao.ShortBound :=
  shortBound_of_form1 fun R => (h R).imp fun _ hC => form2_imp_form1 hC

end

end E37P9

#print axioms E37P9.gradSq_nn'
#print axioms E37P9.gain_le_of_form1
#print axioms E37P9.form2_imp_form1
#print axioms E37P9.shortBound_of_form1
#print axioms E37P9.shortBound_of_form2
