import E37P8_Gal_v3

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)
open scoped BigOperators Real

namespace E37P8

noncomputable section

lemma term_summable (a b : Field) (ha : InHs 2 a) (hb : InHs 2 b) (α : Fin 3) (k : Mode) :
    Summable fun j => (∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α := by
  have hs : (3 : ℝ) / 2 < 2 := by norm_num
  have hs1 : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨hP1, _⟩ := P_bound 2 hs a ha
  obtain ⟨hB2, _⟩ := Bt_bound 2 b hb α
  obtain ⟨hA2, _⟩ := At_bound 2 a ha
  obtain ⟨hb1, _⟩ := bt_bound 2 hs b hb α
  have hX := OpenObligations.Torus.K2.conv_l1_l2 (Acomp a) (Bt 2 b α) (Acomp_nn a) (Bt_nn 2 b α) hP1 hB2
  have hY := OpenObligations.Torus.K2.conv_l1_l2 (bt b α) (At 2 a) (bt_nn b α) (At_nn 2 a) hb1 hA2
  have hXs : Summable fun j => Acomp a j * Bt 2 b α (k - j) := hX.1 k
  have hYs : Summable fun j => bt b α j * At 2 a (k - j) := hY.1 k
  have hYs' : Summable fun j => At 2 a j * bt b α (k - j) :=
    OpenObligations.Torus.K2.reflect_summable k (bt b α) (At 2 a) hYs
  have hRs : Summable fun j => 2 ^ ((2 : ℝ) - 1) * (2 * (Acomp a j * Bt 2 b α (k - j)) + At 2 a j * bt b α (k - j)) :=
    ((hXs.mul_left 2).add hYs').mul_left _
  have hwk := weight_pos (2 - 1) k
  have hnorm : Summable fun j => ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hRs.div_const (weight (2 - 1) k))
    rw [le_div_iff₀ hwk, mul_comm]
    exact pointwise 2 hs1 a b α k j
  exact Summable.of_norm hnorm

lemma kdotC (b : Fin 3 → ℝ) (k : Mode) : ∑ i, ((b i : ℝ) : ℂ) * ((k i : ℤ) : ℂ) = ((kdot b k : ℝ) : ℂ) := by
  unfold kdot
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma term_galF (b : Fin 3 → ℝ) (t : ℝ) (u : Field) {k : Mode} (hk : k ≠ 0) (a : Fin 3) (j : Mode) :
    (∑ i, galF b t u j i * ((k - j) i : ℂ)) * galF b t u (k - j) a =
      phaseF b t k * ((∑ i, u j i * ((k - j) i : ℂ)) * u (k - j) a +
        (if j = 0 then ((kdot b k : ℝ) : ℂ) * u k a else 0)) := by
  by_cases hj0 : j = 0
  · subst hj0
    have hs : ∑ i, galF b t u 0 i * (((k - 0) i : ℤ) : ℂ) =
        (∑ i, u 0 i * (((k - 0) i : ℤ) : ℂ)) + ((kdot b k : ℝ) : ℂ) := by
      simp only [sub_zero, galF_zero, add_mul, Finset.sum_add_distrib]
      rw [kdotC]
    rw [hs, if_pos rfl]
    simp only [sub_zero]
    rw [galF_ne b t u hk a]
    ring
  · by_cases hjk : j = k
    · subst hjk
      simp [hk]
    · have hkj : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
      have hs : ∑ i, galF b t u j i * ((k - j) i : ℂ) = phaseF b t j * ∑ i, u j i * ((k - j) i : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [galF_ne b t u hj0 i]; ring
      have hph : phaseF b t k = phaseF b t j * phaseF b t (k - j) := by
        rw [← phaseF_add]
        congr 1
        abel
      rw [if_neg hj0, add_zero, hs, galF_ne b t u hkj a, hph]
      ring

lemma nonlin_galF (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) {k : Mode} (hk : k ≠ 0) (a : Fin 3) :
    nonlin (galF b t u) k a =
      phaseF b t k * (nonlin u k a + (2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ) * u k a) := by
  unfold nonlin
  have hsum := term_summable u u hu hu a k
  have hc : Summable fun j : Mode => (if j = 0 then ((kdot b k : ℝ) : ℂ) * u k a else 0) :=
    (hasSum_ite_eq (0 : Mode) _).summable
  have e : (fun j : Mode => (∑ i, galF b t u j i * ((k - j) i : ℂ)) * galF b t u (k - j) a) =
      fun j => phaseF b t k * ((∑ i, u j i * ((k - j) i : ℂ)) * u (k - j) a +
        (if j = 0 then ((kdot b k : ℝ) : ℂ) * u k a else 0)) := funext (term_galF b t u hk a)
  rw [e, tsum_mul_left, Summable.tsum_add hsum hc, (hasSum_ite_eq (0 : Mode) _).tsum_eq]
  ring

lemma leray_scale {k : Mode} (hk : k ≠ 0) (N w : Vec) (hw : ∑ i, (k i : ℂ) * w i = 0) (p c : ℂ) :
    leray k (fun a => p * (N a + c * w a)) = fun a => p * (leray k N a + c * w a) := by
  funext a
  simp only [leray, if_neg hk]
  have h : ∑ i, (k i : ℂ) * (p * (N i + c * w i)) = p * ∑ i, (k i : ℂ) * N i := by
    have h' : ∑ i, (k i : ℂ) * (p * (N i + c * w i)) =
        p * ∑ i, (k i : ℂ) * N i + p * c * ∑ i, (k i : ℂ) * w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h', hw]
    ring
  rw [h]
  ring

lemma leray_nonlin_galF (b : Fin 3 → ℝ) (t : ℝ) {u : Field} (hu : InHs 2 u) (hd : DivFree u)
    {k : Mode} (hk : k ≠ 0) (a : Fin 3) :
    lerayField (nonlin (galF b t u)) k a =
      phaseF b t k * (lerayField (nonlin u) k a + (2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ) * u k a) := by
  have h1 : nonlin (galF b t u) k = fun a => phaseF b t k *
      (nonlin u k a + (2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ) * u k a) :=
    funext fun a => nonlin_galF b t hu hk a
  have h2 := leray_scale hk (nonlin u k) (u k) (hd k) (phaseF b t k) ((2 * π * Complex.I) * ((kdot b k : ℝ) : ℂ))
  show leray k (nonlin (galF b t u) k) a = _
  rw [h1]
  exact congrFun h2 a

end

end E37P8

#print axioms E37P8.term_summable
#print axioms E37P8.term_galF
#print axioms E37P8.nonlin_galF
#print axioms E37P8.leray_scale
#print axioms E37P8.leray_nonlin_galF
