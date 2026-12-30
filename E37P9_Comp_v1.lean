import E37P29_Preserve_v2
import E37P8_Out_v1

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P9

noncomputable section

open E37P8

lemma star_phaseF_mul (b : Fin 3 → ℝ) (t : ℝ) (k : Mode) : star (phaseF b t k) * phaseF b t k = 1 := by
  have h : (starRingEnd ℂ) (phaseF b t k) * phaseF b t k = ((‖phaseF b t k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [norm_phaseF] at h
  have h' : (starRingEnd ℂ) (phaseF b t k) * phaseF b t k = 1 := by simpa using h
  exact h'

lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  have h : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    show (starRingEnd ℂ) z * z = _
    rw [mul_comm]
    exact Complex.mul_conj z
  rw [h]
  exact Complex.ofReal_im _

lemma sum_star_mul_self_im (f : Field) (k : Mode) : (∑ a, star (f k a) * f k a).im = 0 := by
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun a _ => star_mul_self_im _

theorem transfer_galF (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) {k : Mode} (hk : k ≠ 0) :
    transfer (galF b t u) k = transfer u k := by
  unfold transfer
  have hterm : ∀ a, star (galF b t u k a) * nonlin (galF b t u) k a =
      star (u k a) * nonlin u k a + ((2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ)) * (star (u k a) * u k a) := by
    intro a
    rw [galF_ne b t u hk a, nonlin_galF b t hu hk a, star_mul']
    have h1 := star_phaseF_mul b t k
    linear_combination (star (u k a) * (nonlin u k a + (2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ) * u k a)) * h1
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re]
  have hz : ((2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hw := sum_star_mul_self_im u k
  have h0 : (((2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ)) * ∑ a, star (u k a) * u k a).re = 0 := by
    rw [Complex.mul_re, hz, hw]
    ring
  rw [h0, add_zero]

theorem waveSq_transfer_galF (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) (k : Mode) :
    waveSq k * transfer (galF b t u) k = waveSq k * transfer u k := by
  by_cases hk : k = 0
  · subst hk
    rw [waveSq_zero']
    simp
  · rw [transfer_galF b t hu hk]

theorem stretching_galF (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 3 u) (hd : DivFree u) (hr : IsRealField u) :
    stretching (galF b t u) = stretching u := by
  have hu2 : InHs 2 u := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hu
  have h1 := stretching_survives hu hd hr
  have h2 := stretching_survives (inHs_galF hu b t) (divFree_galF hd b t) (real_galF hr b t)
  have e : (fun k => waveSq k * transfer (galF b t u) k) = fun k => waveSq k * transfer u k :=
    funext fun k => waveSq_transfer_galF b t hu2 k
  rw [e] at h2
  have h := h1.unique h2
  linarith

theorem lapSq_galF (b : Fin 3 → ℝ) (t : ℝ) (u : Field) : lapSq (galF b t u) = lapSq u := by
  unfold lapSq
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    rw [waveSq_zero']
    simp
  · rw [modeE_galF_ne b t u hk]

theorem weighted_modeE_galF (m : Mode → ℝ) (hm : m 0 = 0) (b : Fin 3 → ℝ) (t : ℝ) (u : Field) :
    ∑' k, m k * modeE (galF b t u) k = ∑' k, m k * modeE u k := by
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    rw [hm]
    simp
  · rw [modeE_galF_ne b t u hk]

theorem weighted_transfer_galF (m : Mode → ℝ) (hm : m 0 = 0) (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) (k : Mode) :
    m k * transfer (galF b t u) k = m k * transfer u k := by
  by_cases hk : k = 0
  · subst hk
    rw [hm]
    simp
  · rw [transfer_galF b t hu hk]

theorem region_transfer_galF (S : Finset Mode) (hS : (0 : Mode) ∉ S) (m : Mode → ℝ) (b : Fin 3 → ℝ) (t : ℝ) {u : Field}
    (hu : InHs 2 u) :
    ∑ k ∈ S, m k * transfer (galF b t u) k = ∑ k ∈ S, m k * transfer u k := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := fun h => hS (h ▸ hk)
  rw [transfer_galF b t hu hk0]

def excess (ν : ℝ) (f : Field) : ℝ := stretching f - ν * lapSq f

theorem excess_galF (ν : ℝ) (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 3 u) (hd : DivFree u) (hr : IsRealField u) :
    excess ν (galF b t u) = excess ν u := by
  unfold excess
  rw [stretching_galF b t hu hd hr, lapSq_galF]

theorem stretching_galF_traj {T ν : ℝ} (hν : 0 < ν) {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u)
    (hd : DivFree u₀) (hr : IsRealField u₀) (b : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    stretching (galF b t (u t)) = stretching (u t) ∧ lapSq (galF b t (u t)) = lapSq (u t) ∧
      gradSq (galF b t (u t)) = gradSq (u t) := by
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hd
  have hrt := Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu hr
  have h3 := OpenObligations.Torus.Smooth.K6_smoothing 2 ν T (by norm_num) hν u₀ u hu 3
  have hc := Ioc_subset_Icc_self ht
  exact ⟨stretching_galF b t (h3 t ht) (hdt t hc) (hrt t hc), lapSq_galF b t _, gradSq_galF b t _⟩

theorem accumulated_stretching_galF {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 ν T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (b : Fin 3 → ℝ) :
    (∫ t in (0 : ℝ)..T, stretching (galF b t (u t))) = ∫ t in (0 : ℝ)..T, stretching (u t) := by
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Set.uIoc_of_le hT] at ht
  exact (stretching_galF_traj hν hu hd hr b ht).1

theorem accumulated_stretching_via_balance {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (b : Fin 3 → ℝ) :
    (∫ t in (0 : ℝ)..T, stretching (galF b t (u t))) = ∫ t in (0 : ℝ)..T, stretching (u t) := by
  have hv := galTransport_holds b u₀ T hT0 hT1 hd u hu
  have h1 := (gradient_balance hT0.le one_pos hu hd hr).2.2
  have h2 := (gradient_balance hT0.le one_pos hv (divFree_galF hd b 0) (real_galF hr b 0)).2.2
  simp only [gradSq_galF, lapSq_galF] at h2
  linarith

theorem modeE_galF_zero (b : Fin 3 → ℝ) (t : ℝ) (u : Field) : modeE (galF b t u) 0 = ∑ a, ‖u 0 a + (b a : ℂ)‖ ^ 2 := by
  unfold modeE
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [galF_zero]

theorem modeE_galF_zero_of_meanzero (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (h0 : u 0 = 0) : modeE (galF b t u) 0 = ∑ a, (b a) ^ 2 := by
  rw [modeE_galF_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [h0]

lemma kdot_sub (b1 b2 : Fin 3 → ℝ) (k : Mode) : kdot (b1 - b2) k = kdot b1 k - kdot b2 k := by
  simp [kdot, mul_sub, Finset.sum_sub_distrib]

theorem two_frames_same_observation (b1 b2 : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) {k : Mode} (hk : k ≠ 0) :
    modeE (galF b1 t u) k = modeE (galF b2 t u) k ∧ transfer (galF b1 t u) k = transfer (galF b2 t u) k :=
  ⟨by rw [modeE_galF_ne b1 t u hk, modeE_galF_ne b2 t u hk],
   by rw [transfer_galF b1 t hu hk, transfer_galF b2 t hu hk]⟩

theorem two_frames_phase_differ (b1 b2 : Fin 3 → ℝ) (t : ℝ) {u : Field} {k : Mode} (hk : k ≠ 0) (a : Fin 3) (ha : u k a ≠ 0)
    (hn : ∀ n : ℤ, t * (kdot b1 k - kdot b2 k) ≠ n) : galF b1 t u k a ≠ galF b2 t u k a := by
  rw [galF_ne b1 t u hk a, galF_ne b2 t u hk a]
  intro h
  have h' : phaseF b1 t k = phaseF b2 t k := mul_right_cancel₀ ha h
  unfold phaseF at h'
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
  have him := congrArg Complex.im hn'
  simp at him
  have hp : π ≠ 0 := Real.pi_ne_zero
  apply hn (-n)
  push_cast
  have : π * (t * (kdot b1 k - kdot b2 k) + n) = 0 := by linarith
  have h2 : t * (kdot b1 k - kdot b2 k) + n = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp
    · exact h
  linarith

theorem two_frames_orthogonal (b1 b2 : Fin 3 → ℝ) (t : ℝ) (u : Field) {k : Mode} (hk : k ≠ 0)
    (h : kdot b1 k = kdot b2 k) : galF b1 t u k = galF b2 t u k := by
  funext a
  rw [galF_ne b1 t u hk a, galF_ne b2 t u hk a]
  unfold phaseF
  rw [h]

theorem relative_triad_galF (b : Fin 3 → ℝ) (t : ℝ) (u : Field) {p q : Mode} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (a c d : Fin 3) :
    galF b t u p a * galF b t u q c * star (galF b t u (p + q) d) = u p a * u q c * star (u (p + q) d) := by
  rw [galF_ne b t u hp a, galF_ne b t u hq c, galF_ne b t u hpq d, star_mul', phaseF_add, star_mul']
  have hP := star_phaseF_mul b t p
  have hQ := star_phaseF_mul b t q
  linear_combination (star (phaseF b t q) * phaseF b t q * (u p a * u q c * star (u (p + q) d))) * hP +
    (u p a * u q c * star (u (p + q) d)) * hQ

end

end E37P9

#print axioms E37P9.transfer_galF
#print axioms E37P9.waveSq_transfer_galF
#print axioms E37P9.stretching_galF
#print axioms E37P9.lapSq_galF
#print axioms E37P9.weighted_modeE_galF
#print axioms E37P9.weighted_transfer_galF
#print axioms E37P9.region_transfer_galF
#print axioms E37P9.excess_galF
#print axioms E37P9.stretching_galF_traj
#print axioms E37P9.accumulated_stretching_galF
#print axioms E37P9.accumulated_stretching_via_balance
#print axioms E37P9.modeE_galF_zero
#print axioms E37P9.modeE_galF_zero_of_meanzero
#print axioms E37P9.two_frames_same_observation
#print axioms E37P9.two_frames_phase_differ
#print axioms E37P9.two_frames_orthogonal
#print axioms E37P9.relative_triad_galF
