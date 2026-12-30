import E37P9_Forms_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P10

noncomputable section

open E37P8 E37P9

lemma fail_alg {p ET E0 GT G0 IS IH IG g L : ℝ} (hp2 : 2 ≤ p) (hE : ET + 2 * IG = E0)
    (hB : GT + 2 * IH = G0 + 2 * IS) (hg : g = (ET + GT / p) - (E0 + G0 / p)) (hIG : 0 ≤ IG)
    (hG0 : 0 ≤ G0) (hgL : |L| < g) : L < GT ∧ L < IS - IH := by
  have hp : 0 < p := by linarith
  have h1 : g = (ET - E0) + (GT - G0) / p := by rw [hg]; ring
  have h2 : (GT - G0) / p = g + 2 * IG := by linarith
  have h3 : GT - G0 = p * (g + 2 * IG) := by rw [← h2]; field_simp
  have hgpos : 0 < g := lt_of_le_of_lt (abs_nonneg L) hgL
  have hLg : L < g := lt_of_le_of_lt (le_abs_self L) hgL
  have h4 : 2 * g ≤ p * g := by nlinarith
  have h5 : p * g ≤ p * (g + 2 * IG) := by nlinarith [mul_nonneg hp.le hIG]
  constructor
  · linarith
  · linarith

theorem failure_structure (h : ¬ OpenObligations.Torus.Tao.ShortBound) :
    ∃ R : ℝ, ∀ L : ℝ, ∃ w₀ : Field, SBAdm w₀ ∧ w₀ 0 = 0 ∧ hsNorm 1 w₀ ≤ R ∧ ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ∃ w : ℝ → Field, MildSolution 2 1 T w₀ w ∧ gradSq w₀ ≤ 4 * π ^ 2 * R ^ 2 ∧
        (∫ t in (0 : ℝ)..T, gradSq (w t)) ≤ R ^ 2 / 2 ∧
        L < gradSq (w T) ∧ L < ∫ t in (0 : ℝ)..T, (stretching (w t) - lapSq (w t)) := by
  rw [shortBound_iff_gains_bdd] at h
  push_neg at h
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun L => ?_⟩
  obtain ⟨g, ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, hgdef⟩, hgL⟩ := not_bddAbove_iff.1 hR |L|
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
  obtain ⟨hl, hS, hbal⟩ := gradient_balance hT0.le one_pos hw hd hr
  obtain ⟨hGi, hen⟩ := energy_identity hT0.le one_pos hw hd hr
  have hwT1 : InHs 1 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have hwT0 : InHs 0 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have e1 := (h1_split hwT1 hwT0).2
  have e0 := (h1_split (hs 1) (hs 0)).2
  have hp : 0 < 4 * π ^ 2 := by positivity
  have hp2 : 2 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hIG : 0 ≤ ∫ t in (0 : ℝ)..T, gradSq (w t) :=
    intervalIntegral.integral_nonneg hT0.le fun t _ => gradSq_nn' (w t)
  have hG0 : 0 ≤ gradSq w₀ := gradSq_nn' w₀
  have hET : 0 ≤ hsNormSq 0 (w T) := hsNormSq_nn 0 (w T)
  have hE0 : 0 ≤ hsNormSq 0 w₀ := hsNormSq_nn 0 w₀
  have hR2 : hsNormSq 1 w₀ ≤ R ^ 2 := hsNormSq_le_of_norm_le hn
  have hint : (∫ t in (0 : ℝ)..T, (stretching (w t) - lapSq (w t))) =
      (∫ t in (0 : ℝ)..T, stretching (w t)) - ∫ t in (0 : ℝ)..T, lapSq (w t) :=
    intervalIntegral.integral_sub hS hl
  have hG0b : gradSq w₀ ≤ 4 * π ^ 2 * R ^ 2 := by
    have h1 : gradSq w₀ / (4 * π ^ 2) ≤ R ^ 2 := by rw [e0] at hR2; linarith
    have h2 : gradSq w₀ ≤ R ^ 2 * (4 * π ^ 2) := (div_le_iff₀ hp).1 h1
    linarith
  have hIGb : (∫ t in (0 : ℝ)..T, gradSq (w t)) ≤ R ^ 2 / 2 := by
    have h0 : 0 ≤ gradSq w₀ / (4 * π ^ 2) := div_nonneg hG0 hp.le
    rw [e0] at hR2
    linarith
  rw [e1, e0] at hgdef
  have hEa : hsNormSq 0 (w T) + 2 * (∫ t in (0 : ℝ)..T, gradSq (w t)) = hsNormSq 0 w₀ := by linarith
  have hBa : gradSq (w T) + 2 * (∫ t in (0 : ℝ)..T, lapSq (w t)) =
      gradSq w₀ + 2 * (∫ t in (0 : ℝ)..T, stretching (w t)) := by linarith
  have key := fail_alg hp2 hEa hBa hgdef hIG hG0 hgL
  refine ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, hG0b, hIGb, key.1, ?_⟩
  rw [hint]
  exact key.2

end

end E37P10

#print axioms E37P10.fail_alg
#print axioms E37P10.failure_structure
