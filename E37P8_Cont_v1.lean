import E37P8_Duh_v3

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity
open scoped BigOperators Real

namespace E37P8

noncomputable section

lemma norm_phase_sub_le (b : Fin 3 → ℝ) (t t' : ℝ) (k : Mode) : ‖phaseF b t' k - phaseF b t k‖ ≤ 2 := by
  calc ‖phaseF b t' k - phaseF b t k‖ ≤ ‖phaseF b t' k‖ + ‖phaseF b t k‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_phaseF, norm_phaseF]; norm_num

lemma galF_diff_coeff (b : Fin 3 → ℝ) (t t' : ℝ) (f g : Field) (k : Mode) (a : Fin 3) :
    (galF b t' f - galF b t g) k a =
      phaseF b t' k * (f - g) k a + (phaseF b t' k - phaseF b t k) * g k a := by
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.sub_apply, galF_zero, phaseF_zero_mode]
    ring
  · simp only [Pi.sub_apply, galF_ne _ _ _ hk]
    ring

lemma pt_bound (s : ℝ) (b : Fin 3 → ℝ) (t t' : ℝ) (f g : Field) (k : Mode) (a : Fin 3) :
    weight s k ^ 2 * ‖(galF b t' f - galF b t g) k a‖ ^ 2 ≤
      2 * (weight s k ^ 2 * ‖(f - g) k a‖ ^ 2) +
        2 * (weight s k ^ 2 * ‖phaseF b t' k - phaseF b t k‖ ^ 2 * ‖g k a‖ ^ 2) := by
  rw [galF_diff_coeff]
  have h1 : ‖phaseF b t' k * (f - g) k a + (phaseF b t' k - phaseF b t k) * g k a‖ ≤
      ‖(f - g) k a‖ + ‖phaseF b t' k - phaseF b t k‖ * ‖g k a‖ := by
    calc _ ≤ ‖phaseF b t' k * (f - g) k a‖ + ‖(phaseF b t' k - phaseF b t k) * g k a‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul, norm_phaseF, one_mul]
  have h4 : ‖phaseF b t' k * (f - g) k a + (phaseF b t' k - phaseF b t k) * g k a‖ ^ 2 ≤
      2 * ‖(f - g) k a‖ ^ 2 + 2 * (‖phaseF b t' k - phaseF b t k‖ ^ 2 * ‖g k a‖ ^ 2) := by
    calc _ ≤ (‖(f - g) k a‖ + ‖phaseF b t' k - phaseF b t k‖ * ‖g k a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * ‖(f - g) k a‖ ^ 2 + 2 * (‖phaseF b t' k - phaseF b t k‖ * ‖g k a‖) ^ 2 := by
          nlinarith [sq_nonneg (‖(f - g) k a‖ - ‖phaseF b t' k - phaseF b t k‖ * ‖g k a‖)]
      _ = _ := by rw [mul_pow]
  have hw : 0 ≤ weight s k ^ 2 := sq_nonneg _
  calc _ ≤ weight s k ^ 2 * (2 * ‖(f - g) k a‖ ^ 2 + 2 * (‖phaseF b t' k - phaseF b t k‖ ^ 2 * ‖g k a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 hw
    _ = _ := by ring

def tailF (b : Fin 3 → ℝ) (t : ℝ) (g : Field) (a : Fin 3) (t' : ℝ) (k : Mode) : ℝ :=
  weight 2 k ^ 2 * ‖phaseF b t' k - phaseF b t k‖ ^ 2 * ‖g k a‖ ^ 2

lemma tailF_nn (b : Fin 3 → ℝ) (t : ℝ) (g : Field) (a : Fin 3) (t' : ℝ) (k : Mode) : 0 ≤ tailF b t g a t' k := by
  unfold tailF
  positivity

lemma tailF_le (b : Fin 3 → ℝ) (t : ℝ) (g : Field) (a : Fin 3) (t' : ℝ) (k : Mode) :
    tailF b t g a t' k ≤ 4 * (weight 2 k ^ 2 * ‖g k a‖ ^ 2) := by
  unfold tailF
  have h : ‖phaseF b t' k - phaseF b t k‖ ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_phase_sub_le b t t' k) 2
  have hw : 0 ≤ weight 2 k ^ 2 * ‖g k a‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hw]

lemma tailF_summable (b : Fin 3 → ℝ) (t : ℝ) {g : Field} (hg : InHs 2 g) (a : Fin 3) (t' : ℝ) :
    Summable (tailF b t g a t') :=
  Summable.of_nonneg_of_le (tailF_nn b t g a t') (tailF_le b t g a t') ((hg a).mul_left 4)

theorem hsNormSq_diff_le (b : Fin 3 → ℝ) (t t' : ℝ) {f g : Field} (hf : InHs 2 f) (hg : InHs 2 g) :
    hsNormSq 2 (galF b t' f - galF b t g) ≤
      2 * hsNormSq 2 (f - g) + 2 * ∑ a : Fin 3, ∑' k, tailF b t g a t' k := by
  unfold hsNormSq
  have key : ∀ a : Fin 3, hsNormSqS 2 (fun k => (galF b t' f - galF b t g) k a) ≤
      2 * hsNormSqS 2 (fun k => (f - g) k a) + 2 * ∑' k, tailF b t g a t' k := by
    intro a
    have hA : Summable fun k => weight 2 k ^ 2 * ‖(f - g) k a‖ ^ 2 := inHs_sub hf hg a
    have hB : Summable (tailF b t g a t') := tailF_summable b t hg a t'
    have hdom : Summable fun k => 2 * (weight 2 k ^ 2 * ‖(f - g) k a‖ ^ 2) + 2 * tailF b t g a t' k :=
      (hA.mul_left 2).add (hB.mul_left 2)
    have hle : ∀ k, weight 2 k ^ 2 * ‖(galF b t' f - galF b t g) k a‖ ^ 2 ≤
        2 * (weight 2 k ^ 2 * ‖(f - g) k a‖ ^ 2) + 2 * tailF b t g a t' k :=
      fun k => pt_bound 2 b t t' f g k a
    have hS : Summable fun k => weight 2 k ^ 2 * ‖(galF b t' f - galF b t g) k a‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k => by positivity) hle hdom
    unfold hsNormSqS
    calc ∑' k, weight 2 k ^ 2 * ‖(galF b t' f - galF b t g) k a‖ ^ 2
        ≤ ∑' k, (2 * (weight 2 k ^ 2 * ‖(f - g) k a‖ ^ 2) + 2 * tailF b t g a t' k) :=
          hS.tsum_le_tsum hle hdom
      _ = 2 * ∑' k, weight 2 k ^ 2 * ‖(f - g) k a‖ ^ 2 + 2 * ∑' k, tailF b t g a t' k := by
          rw [Summable.tsum_add (hA.mul_left 2) (hB.mul_left 2), tsum_mul_left, tsum_mul_left]
  calc ∑ a : Fin 3, hsNormSqS 2 (fun k => (galF b t' f - galF b t g) k a)
      ≤ ∑ a : Fin 3, (2 * hsNormSqS 2 (fun k => (f - g) k a) + 2 * ∑' k, tailF b t g a t' k) :=
        Finset.sum_le_sum fun a _ => key a
    _ = 2 * ∑ a : Fin 3, hsNormSqS 2 (fun k => (f - g) k a) + 2 * ∑ a : Fin 3, ∑' k, tailF b t g a t' k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma tail_tendsto (b : Fin 3 → ℝ) (t : ℝ) {g : Field} (hg : InHs 2 g) (a : Fin 3) :
    Tendsto (fun t' : ℝ => ∑' k, tailF b t g a t' k) (𝓝 t) (𝓝 0) := by
  have hsum : Summable fun k : Mode => 4 * (weight 2 k ^ 2 * ‖g k a‖ ^ 2) := (hg a).mul_left 4
  have hab : ∀ k : Mode, Tendsto (fun t' : ℝ => tailF b t g a t' k) (𝓝 t) (𝓝 (0 : ℝ)) := by
    intro k
    have hc : Continuous fun t' : ℝ => tailF b t g a t' k := by
      have := phaseF_cont b k
      unfold tailF
      fun_prop
    have h0 : tailF b t g a t k = 0 := by simp [tailF]
    have := hc.tendsto t
    rwa [h0] at this
  have hbd : ∀ᶠ t' in 𝓝 t, ∀ k : Mode, ‖tailF b t g a t' k‖ ≤ 4 * (weight 2 k ^ 2 * ‖g k a‖ ^ 2) := by
    refine Filter.Eventually.of_forall fun t' k => ?_
    rw [Real.norm_of_nonneg (tailF_nn b t g a t' k)]
    exact tailF_le b t g a t' k
  have := tendsto_tsum_of_dominated_convergence hsum hab hbd
  simpa using this

theorem hs_cont_galF {T ν : ℝ} {u0 : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u0 u) (b : Fin 3 → ℝ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
      hsNormSq 2 (galF b t' (u t') - galF b t (u t)) < ε := by
  intro t ht ε hε
  have hΦ : Tendsto (fun t' : ℝ => ∑ a : Fin 3, ∑' k, tailF b t (u t) a t' k) (𝓝 t) (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Fin 3))
      (fun a _ => tail_tendsto b t (hu.inHs t ht) a)
    simpa using this
  obtain ⟨δ2, hδ2, h2⟩ := Metric.eventually_nhds_iff.1 ((Metric.tendsto_nhds.1 hΦ) (ε / 4) (by linarith))
  obtain ⟨δ1, hδ1, h1⟩ := hu.continuous t ht (ε / 4) (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t' ht' hlt => ?_⟩
  have hx : hsNormSq 2 (u t' - u t) < ε / 4 := h1 t' ht' (lt_of_lt_of_le hlt (min_le_left _ _))
  have hd2 : dist t' t < δ2 := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  have hΦ' : ∑ a : Fin 3, ∑' k, tailF b t (u t) a t' k < ε / 4 := by
    have h := h2 hd2
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hb := hsNormSq_diff_le b t t' (hu.inHs t' ht') (hu.inHs t ht)
  linarith

theorem galTransport_holds : GalTransport := by
  intro b u0 T hT0 hT1 hd u hu
  exact galilean_mild_of_continuous hT0.le hu hd b (hs_cont_galF hu b)

theorem shortBound_iff_meanZero : OpenObligations.Torus.Tao.ShortBound ↔ MeanZeroShortBound :=
  ⟨meanZero_of_shortBound, shortBound_of_meanZero galTransport_holds⟩

end

end E37P8

#print axioms E37P8.hsNormSq_diff_le
#print axioms E37P8.tail_tendsto
#print axioms E37P8.hs_cont_galF
#print axioms E37P8.galTransport_holds
#print axioms E37P8.shortBound_iff_meanZero
