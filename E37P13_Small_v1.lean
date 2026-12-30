import E37P13_EnvSol_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P13

theorem barrier {G D : ℝ → ℝ} {T θ : ℝ} (hT : 0 ≤ T) (hGc : ContinuousOn G (Icc 0 T))
    (hD : IntervalIntegrable D volume 0 T)
    (hinc : ∀ t ∈ Icc (0 : ℝ) T, G t = G 0 + 2 * ∫ s in (0 : ℝ)..t, D s)
    (hneg : ∀ t ∈ Ioc (0 : ℝ) T, G t ≤ θ → D t ≤ 0) (hG0 : G 0 < θ) :
    ∀ t ∈ Icc (0 : ℝ) T, G t ≤ G 0 := by
  intro t ht
  by_contra hlt
  push_neg at hlt
  set c := min (G t) ((G 0 + θ) / 2) with hc
  have hc1 : G 0 < c := lt_min hlt (by linarith)
  have hc2 : c < θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc3 : c ≤ G t := min_le_left _ _
  set Z : Set ℝ := Icc 0 T ∩ G ⁻¹' Ici c with hZ
  have hZc : IsClosed Z := hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZne : Z.Nonempty := ⟨t, ht, hc3⟩
  have hZbdd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  set t0 := sInf Z with ht0
  have ht0Z : t0 ∈ Z := hZc.csInf_mem hZne hZbdd
  have hbelow : ∀ s ∈ Icc (0 : ℝ) T, s < t0 → G s < c := by
    intro s hs hst
    by_contra h
    push_neg at h
    have hsZ : s ∈ Z := ⟨hs, h⟩
    exact absurd (csInf_le hZbdd hsZ) (not_le.2 hst)
  have hGt0 : c ≤ G t0 := ht0Z.2
  have ht0pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0Z.1.1 with h | h
    · exact h
    · exfalso
      have h0 : t0 = 0 := h.symm
      rw [h0] at hGt0
      linarith
  have hD0 : IntervalIntegrable D volume 0 t0 :=
    hD.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact ht0Z.1))
  have hint : (∫ s in (0 : ℝ)..t0, D s) ≤ 0 := by
    have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t0)), D s ≤ (fun _ => (0 : ℝ)) s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
      have hTn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, hTn] with s hs0 hst hsI
      have hsT : s ≤ T := hsI.2.trans ht0Z.1.2
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), hsT⟩
      have hs_lt : s < t0 := lt_of_le_of_ne hsI.2 hst
      have := hbelow s ⟨hsI.1, hsT⟩ hs_lt
      exact hneg s hsIoc (by linarith)
    have hmono := intervalIntegral.integral_mono_ae_restrict ht0pos.le hD0
      (intervalIntegrable_const (c := (0 : ℝ))) hae
    simpa using hmono
  have h1 := hinc t0 ht0Z.1
  linarith

end E37P13

namespace OpenObligations.Torus.Energy

noncomputable section

def smallK : ℝ := 1 + 4 * π ^ 2 * (3 * K0 2) * (4 / (16 * π ^ 4)) * (2 / (4 * π ^ 2))

theorem nonlin_l2 {f : Field} (hf2 : InHs 2 f) :
    Summable (fun k => ∑ a, ‖nonlin f k a‖ ^ 2) ∧
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ 4 * π ^ 2 * (∑' j, Acomp f j) ^ 2 * hsNormSq 1 f := by
  have hf1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf2
  have hA := (P_bound 2 (by norm_num) f hf2).1
  have hpa : ∀ a : Fin 3, Summable (fun k => ‖nonlin f k a‖ ^ 2) ∧
      ∑' k, ‖nonlin f k a‖ ^ 2 ≤ 4 * π ^ 2 * ((∑' j, Acomp f j) ^ 2 * hsNormSqS 1 (fun k => f k a)) := by
    intro a
    have hb2 : Summable fun k => Bcomp f a k ^ 2 := by
      refine (hf1 a).congr fun k => ?_
      unfold Bcomp
      rw [mul_pow]
    obtain ⟨hs1, hs2, hs3⟩ := K2.conv_l1_l2 (Acomp f) (Bcomp f a) (Acomp_nn f) (Bcomp_nn f a) hA hb2
    have hbd : ∀ k, ‖nonlin f k a‖ ≤ 2 * π * ∑' j, Acomp f j * Bcomp f a (k - j) := by
      intro k
      rw [nonlin_eq_N, norm_mul]
      have hn : ‖(2 * π * Complex.I)‖ = 2 * π := by
        rw [norm_mul, norm_mul]
        simp [abs_of_pos Real.pi_pos]
      rw [hn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold Nform
      refine tsum_of_norm_bounded (hs1 k).hasSum (fun j => ?_)
      rw [norm_mul]
      calc ‖∑ i, f j i * (((k - j) i : ℤ) : ℂ)‖ * ‖f (k - j) a‖
          ≤ (Acomp f j * weight 1 (k - j)) * ‖f (k - j) a‖ :=
            mul_le_mul_of_nonneg_right (norm_dot_le f j (k - j)) (norm_nonneg _)
        _ = Acomp f j * Bcomp f a (k - j) := by unfold Bcomp; ring
    have hsq : ∀ k, ‖nonlin f k a‖ ^ 2 ≤ 4 * π ^ 2 * (∑' j, Acomp f j * Bcomp f a (k - j)) ^ 2 := by
      intro k
      have := pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2
      rw [mul_pow] at this
      calc ‖nonlin f k a‖ ^ 2 ≤ (2 * π) ^ 2 * (∑' j, Acomp f j * Bcomp f a (k - j)) ^ 2 := this
        _ = 4 * π ^ 2 * (∑' j, Acomp f j * Bcomp f a (k - j)) ^ 2 := by ring
    have hsum : Summable (fun k => ‖nonlin f k a‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => sq_nonneg _) hsq (hs2.mul_left (4 * π ^ 2))
    refine ⟨hsum, ?_⟩
    have hle := hasSum_le hsq hsum.hasSum (hs2.mul_left (4 * π ^ 2)).hasSum
    have hB : ∑' k, Bcomp f a k ^ 2 = hsNormSqS 1 (fun k => f k a) := by
      unfold hsNormSqS Bcomp
      exact tsum_congr fun k => by rw [mul_pow]
    rw [tsum_mul_left] at hle
    have := hs3
    rw [hB] at this
    calc ∑' k, ‖nonlin f k a‖ ^ 2 ≤ 4 * π ^ 2 * ∑' k, (∑' j, Acomp f j * Bcomp f a (k - j)) ^ 2 := hle
      _ ≤ 4 * π ^ 2 * ((∑' j, Acomp f j) ^ 2 * hsNormSqS 1 (fun k => f k a)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨summable_sum fun a _ => (hpa a).1, ?_⟩
  rw [Summable.tsum_finsetSum fun a _ => (hpa a).1]
  calc ∑ a, ∑' k, ‖nonlin f k a‖ ^ 2
      ≤ ∑ a, 4 * π ^ 2 * ((∑' j, Acomp f j) ^ 2 * hsNormSqS 1 (fun k => f k a)) :=
        Finset.sum_le_sum fun a _ => (hpa a).2
    _ = 4 * π ^ 2 * (∑' j, Acomp f j) ^ 2 * hsNormSq 1 f := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold hsNormSq
        ring

end

end OpenObligations.Torus.Energy

#print axioms E37P13.barrier
#print axioms OpenObligations.Torus.Energy.nonlin_l2
