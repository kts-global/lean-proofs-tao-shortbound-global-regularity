import Mathlib

open scoped BigOperators

namespace E37P15

theorem cs_tsum_sq {ι : Type*} {u v : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i)
    (hu : Summable (fun i => u i ^ 2)) (hv : Summable (fun i => v i ^ 2)) :
    Summable (fun i => u i * v i) ∧
      (∑' i, u i * v i) ^ 2 ≤ (∑' i, u i ^ 2) * ∑' i, v i ^ 2 := by
  have hU : 0 ≤ ∑' i, u i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hV : 0 ≤ ∑' i, v i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hbd : ∀ s : Finset ι, ∑ i ∈ s, u i * v i ≤ Real.sqrt ((∑' i, u i ^ 2) * ∑' i, v i ^ 2) := by
    intro s
    have h1 : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s u v
    have h2 : (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 ≤ (∑' i, u i ^ 2) * ∑' i, v i ^ 2 :=
      mul_le_mul (hu.sum_le_tsum s fun i _ => sq_nonneg _) (hv.sum_le_tsum s fun i _ => sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _) hU
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have hs : Summable (fun i => u i * v i) :=
    summable_of_sum_le (fun i => mul_nonneg (hu0 i) (hv0 i)) hbd
  refine ⟨hs, ?_⟩
  have h1 : ∑' i, u i * v i ≤ Real.sqrt ((∑' i, u i ^ 2) * ∑' i, v i ^ 2) :=
    tsum_le_of_sum_le' (Real.sqrt_nonneg _) hbd
  have h0 : 0 ≤ ∑' i, u i * v i := tsum_nonneg fun i => mul_nonneg (hu0 i) (hv0 i)
  calc (∑' i, u i * v i) ^ 2 ≤ (Real.sqrt ((∑' i, u i ^ 2) * ∑' i, v i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = (∑' i, u i ^ 2) * ∑' i, v i ^ 2 := Real.sq_sqrt (mul_nonneg hU hV)

theorem weighted_cs {ι : Type*} {A C : ι → ℝ} (hA0 : ∀ i, 0 ≤ A i) (hC0 : ∀ i, 0 ≤ C i)
    (hA : Summable A) (hAC : Summable (fun i => A i * C i ^ 2)) :
    Summable (fun i => A i * C i) ∧
      (∑' i, A i * C i) ^ 2 ≤ (∑' i, A i) * ∑' i, A i * C i ^ 2 := by
  have e1 : ∀ i, Real.sqrt (A i) ^ 2 = A i := fun i => Real.sq_sqrt (hA0 i)
  have e2 : ∀ i, (Real.sqrt (A i) * C i) ^ 2 = A i * C i ^ 2 := fun i => by rw [mul_pow, e1]
  have e3 : ∀ i, Real.sqrt (A i) * (Real.sqrt (A i) * C i) = A i * C i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hA0 i)]
  have h := cs_tsum_sq (u := fun i => Real.sqrt (A i)) (v := fun i => Real.sqrt (A i) * C i)
    (fun i => Real.sqrt_nonneg _) (fun i => mul_nonneg (Real.sqrt_nonneg _) (hC0 i))
    (hA.congr fun i => (e1 i).symm) (hAC.congr fun i => (e2 i).symm)
  simp only [e1, e2, e3] at h
  exact h

theorem young_l1_l2 {ι : Type*} [AddCommGroup ι] {A B : ι → ℝ}
    (hA0 : ∀ i, 0 ≤ A i) (hB0 : ∀ i, 0 ≤ B i)
    (hA : Summable A) (hB : Summable (fun i => B i ^ 2)) :
    (∀ k, Summable (fun j => A j * B (k - j))) ∧
    Summable (fun k => (∑' j, A j * B (k - j)) ^ 2) ∧
    ∑' k, (∑' j, A j * B (k - j)) ^ 2 ≤ (∑' j, A j) ^ 2 * ∑' i, B i ^ 2 := by
  classical
  have hSA0 : 0 ≤ ∑' j, A j := tsum_nonneg hA0
  have hSB0 : 0 ≤ ∑' i, B i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hBsq : ∀ m, B m ^ 2 ≤ ∑' i, B i ^ 2 := fun m => hB.le_tsum m fun i _ => sq_nonneg _
  have hQ : ∀ k, Summable (fun j => A j * B (k - j) ^ 2) := fun k =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hA0 j) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (hBsq _) (hA0 j)) (hA.mul_right _)
  have hW : ∀ k, Summable (fun j => A j * B (k - j)) ∧
      (∑' j, A j * B (k - j)) ^ 2 ≤ (∑' j, A j) * ∑' j, A j * B (k - j) ^ 2 :=
    fun k => weighted_cs (C := fun j => B (k - j)) hA0 (fun j => hB0 _) hA (hQ k)
  have hQs : ∀ s : Finset ι,
      ∑ k ∈ s, ∑' j, A j * B (k - j) ^ 2 ≤ (∑' j, A j) * ∑' i, B i ^ 2 := by
    intro s
    have h1 : ∑ k ∈ s, ∑' j, A j * B (k - j) ^ 2 = ∑' j, ∑ k ∈ s, A j * B (k - j) ^ 2 :=
      (Summable.tsum_finsetSum (fun k _ => hQ k)).symm
    rw [h1]
    have h2 : ∀ j, ∑ k ∈ s, A j * B (k - j) ^ 2 ≤ A j * ∑' i, B i ^ 2 := by
      intro j
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hA0 j)
      have himg : ∑ m ∈ s.image (fun k => k - j), B m ^ 2 = ∑ k ∈ s, B (k - j) ^ 2 :=
        Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)
      rw [← himg]
      exact hB.sum_le_tsum _ fun i _ => sq_nonneg _
    have hs1 : Summable (fun j => ∑ k ∈ s, A j * B (k - j) ^ 2) := summable_sum fun k _ => hQ k
    calc ∑' j, ∑ k ∈ s, A j * B (k - j) ^ 2 ≤ ∑' j, A j * ∑' i, B i ^ 2 :=
          hs1.tsum_le_tsum h2 (hA.mul_right _)
      _ = (∑' j, A j) * ∑' i, B i ^ 2 := tsum_mul_right
  have hPs : ∀ s : Finset ι, ∑ k ∈ s, (∑' j, A j * B (k - j)) ^ 2 ≤
      (∑' j, A j) * ((∑' j, A j) * ∑' i, B i ^ 2) := by
    intro s
    calc ∑ k ∈ s, (∑' j, A j * B (k - j)) ^ 2
        ≤ ∑ k ∈ s, (∑' j, A j) * ∑' j, A j * B (k - j) ^ 2 := Finset.sum_le_sum fun k _ => (hW k).2
      _ = (∑' j, A j) * ∑ k ∈ s, ∑' j, A j * B (k - j) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (∑' j, A j) * ((∑' j, A j) * ∑' i, B i ^ 2) := mul_le_mul_of_nonneg_left (hQs s) hSA0
  have hsum : Summable (fun k => (∑' j, A j * B (k - j)) ^ 2) :=
    summable_of_sum_le (fun k => sq_nonneg _) hPs
  refine ⟨fun k => (hW k).1, hsum, ?_⟩
  have h : ∑' k, (∑' j, A j * B (k - j)) ^ 2 ≤ (∑' j, A j) * ((∑' j, A j) * ∑' i, B i ^ 2) :=
    tsum_le_of_sum_le' (mul_nonneg hSA0 (mul_nonneg hSA0 hSB0)) hPs
  exact h.trans (le_of_eq (by ring))

end E37P15

#print axioms E37P15.cs_tsum_sq
#print axioms E37P15.weighted_cs
#print axioms E37P15.young_l1_l2
