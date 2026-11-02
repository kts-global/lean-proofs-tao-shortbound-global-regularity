import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2d
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity

/-!
# The non-conservative bilinear estimate (S493, Stream A leaf 2; it also gives leaf 3).

For `s > 3/2`, `a b ∈ H^s` (NO divergence-free hypothesis):  `‖(a·∇)b‖_{H^(s-1)} ≤ C ‖a‖_{H^s} ‖b‖_{H^s}`, where `nonlin2 a b k α = 2πi · Nform k α a b`
(Core's `nonlin u = nonlin2 u u`, `nonlin2_self`).  The bilinear DIFFERENCE estimate is the same bound applied to `nonlin u - nonlin v = nonlin2 (u-v) u + nonlin2 v (u-v)`.

Proof (pointwise, no region split): with `m = k - j`, `P_j = Σ_i ‖a_j,i‖`, `B_m = weight s m ‖b_m,α‖`, `A_j = weight s j · P_j`:
`weight (s-1) k · ‖(Σ_i a_j,i m_i) b_m,α‖ ≤ 2^(s-1) (2 P_j B_m + A_j ‖b_m,α‖)` (weight_split, `weight (s-1) m · weight 1 m = weight s m`, and the case `⟨m⟩ ≤ ⟨j⟩` or not).
Sum over j; Young `ℓ¹ * ℓ² ⊂ ℓ²` (K2.conv_l1_l2) with `P, ‖b_·,α‖ ∈ ℓ¹` (K2.l1_of_hs, s > 3/2) and `B, A ∈ ℓ²`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (abs_comp_le weight_nn modeSq_nn weight_succ)

namespace OpenObligations.Torus.NC

noncomputable def nonlin2 (a b : Field) : Field := fun k α => (2 * π * Complex.I) * Nform k α a b

lemma nonlin2_self (u : Field) : nonlin2 u u = nonlin u := rfl

lemma weight_pos (s : ℝ) (k : Mode) : 0 < weight s k := by
  unfold weight; exact Real.rpow_pos_of_pos (by linarith [modeSq_nn k]) _

lemma weight1_eq (m : Mode) : weight 1 m = (1 + modeSq m) ^ ((1 : ℝ) / 2) := by
  unfold weight; norm_num

noncomputable def K0 (s : ℝ) : ℝ := ∑' k : Mode, (1 + modeSq k) ^ (-s)
noncomputable def Bt (s : ℝ) (b : Field) (α : Fin 3) (m : Mode) : ℝ := weight s m * ‖b m α‖
noncomputable def At (s : ℝ) (a : Field) (j : Mode) : ℝ := weight s j * Acomp a j
noncomputable def bt (b : Field) (α : Fin 3) (m : Mode) : ℝ := ‖b m α‖

lemma K0_nn (s : ℝ) : 0 ≤ K0 s := tsum_nonneg fun k => Real.rpow_nonneg (by linarith [modeSq_nn k]) _
lemma Bt_nn (s : ℝ) (b : Field) (α : Fin 3) (m : Mode) : 0 ≤ Bt s b α m := mul_nonneg (weight_nn s m) (norm_nonneg _)
lemma At_nn (s : ℝ) (a : Field) (j : Mode) : 0 ≤ At s a j := mul_nonneg (weight_nn s j) (Acomp_nn a j)
lemma bt_nn (b : Field) (α : Fin 3) (m : Mode) : 0 ≤ bt b α m := norm_nonneg _

lemma key_weights (s : ℝ) (hs : 1 ≤ s) (j m : Mode) :
    weight (s - 1) m * weight 1 m = weight s m ∧ weight (s - 1) j * weight 1 m ≤ weight s j + weight s m := by
  have h1 : ∀ n : Mode, weight (s - 1) n * weight 1 n = weight s n := fun n => by
    rw [weight1_eq]; exact weight_succ s n
  refine ⟨h1 m, ?_⟩
  by_cases hxy : 1 + modeSq j ≤ 1 + modeSq m
  · have h2 : weight (s - 1) j ≤ weight (s - 1) m := by
      unfold weight
      exact Real.rpow_le_rpow (by linarith [modeSq_nn j]) hxy (by linarith)
    calc weight (s - 1) j * weight 1 m ≤ weight (s - 1) m * weight 1 m :=
          mul_le_mul_of_nonneg_right h2 (weight_nn 1 m)
      _ = weight s m := h1 m
      _ ≤ weight s j + weight s m := by linarith [weight_nn s j]
  · push_neg at hxy
    have h3 : weight 1 m ≤ weight 1 j := by
      unfold weight
      exact Real.rpow_le_rpow (by linarith [modeSq_nn m]) hxy.le (by norm_num)
    calc weight (s - 1) j * weight 1 m ≤ weight (s - 1) j * weight 1 j :=
          mul_le_mul_of_nonneg_left h3 (weight_nn _ j)
      _ = weight s j := h1 j
      _ ≤ weight s j + weight s m := by linarith [weight_nn s m]

lemma norm_dot_le (a : Field) (j m : Mode) : ‖∑ i, a j i * ((m i : ℤ) : ℂ)‖ ≤ Acomp a j * weight 1 m := by
  calc ‖∑ i, a j i * ((m i : ℤ) : ℂ)‖ ≤ ∑ i, ‖a j i * ((m i : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a j i‖ * weight 1 m := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (comp_le_weight1 m i) (norm_nonneg _)
    _ = Acomp a j * weight 1 m := by unfold Acomp; rw [Finset.sum_mul]

lemma pointwise (s : ℝ) (hs : 1 ≤ s) (a b : Field) (α : Fin 3) (k j : Mode) :
    weight (s - 1) k * ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ ≤
      2 ^ (s - 1) * (2 * (Acomp a j * Bt s b α (k - j)) + At s a j * bt b α (k - j)) := by
  unfold Bt At bt
  obtain ⟨h1, h2⟩ := key_weights s hs j (k - j)
  have hsplit : weight (s - 1) k ≤ 2 ^ (s - 1) * (weight (s - 1) (k - j) + weight (s - 1) j) :=
    K2.weight_split (s - 1) (by linarith) k j
  have hP := Acomp_nn a j
  have hb := norm_nonneg (b (k - j) α)
  have hc : 0 ≤ Acomp a j * ‖b (k - j) α‖ := mul_nonneg hP hb
  have hnorm : ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ ≤ Acomp a j * weight 1 (k - j) * ‖b (k - j) α‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_dot_le a j (k - j)) hb
  have hw := weight_nn (s - 1) (k - j)
  have hw' := weight_nn (s - 1) j
  have h2p : (0 : ℝ) ≤ 2 ^ (s - 1) := by positivity
  calc weight (s - 1) k * ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖
      ≤ (2 ^ (s - 1) * (weight (s - 1) (k - j) + weight (s - 1) j)) * (Acomp a j * weight 1 (k - j) * ‖b (k - j) α‖) :=
        mul_le_mul hsplit hnorm (norm_nonneg _) (mul_nonneg h2p (add_nonneg hw hw'))
    _ = 2 ^ (s - 1) * (Acomp a j * ‖b (k - j) α‖ * (weight (s - 1) (k - j) * weight 1 (k - j)) +
          Acomp a j * ‖b (k - j) α‖ * (weight (s - 1) j * weight 1 (k - j))) := by ring
    _ ≤ 2 ^ (s - 1) * (Acomp a j * ‖b (k - j) α‖ * weight s (k - j) +
          Acomp a j * ‖b (k - j) α‖ * (weight s j + weight s (k - j))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (by rw [h1])) (mul_le_mul_of_nonneg_left h2 hc)) h2p
    _ = 2 ^ (s - 1) * (2 * (Acomp a j * (weight s (k - j) * ‖b (k - j) α‖)) + (weight s j * Acomp a j) * ‖b (k - j) α‖) := by ring

lemma l1_sq_bound (s : ℝ) (hs : 3 / 2 < s) (f : Mode → ℂ) (hf : InHsS s f) :
    Summable (fun j => ‖f j‖) ∧ (∑' j, ‖f j‖) ^ 2 ≤ K0 s * hsNormSqS s f := by
  obtain ⟨h1, h2⟩ := K2.l1_of_hs s hs f hf
  refine ⟨h1, ?_⟩
  have h2' : ∑' j, ‖f j‖ ≤ Real.sqrt (K0 s) * hsNormS s f := h2
  have hx : 0 ≤ ∑' j, ‖f j‖ := tsum_nonneg fun _ => norm_nonneg _
  have hq : 0 ≤ hsNormSqS s f := tsum_nonneg fun k => by positivity
  calc (∑' j, ‖f j‖) ^ 2 ≤ (Real.sqrt (K0 s) * hsNormS s f) ^ 2 := pow_le_pow_left₀ hx h2' 2
    _ = K0 s * hsNormSqS s f := by
        unfold hsNormS; rw [mul_pow, Real.sq_sqrt (K0_nn s), Real.sq_sqrt hq]

lemma hsNormSqS_le (s : ℝ) (b : Field) (α : Fin 3) : hsNormSqS s (fun k => b k α) ≤ hsNormSq s b := by
  unfold hsNormSq
  exact Finset.single_le_sum (f := fun i => hsNormSqS s fun k => b k i) (fun i _ => tsum_nonneg fun k => by positivity) (Finset.mem_univ α)

lemma P_bound (s : ℝ) (hs : 3 / 2 < s) (a : Field) (ha : InHs s a) :
    Summable (Acomp a) ∧ (∑' j, Acomp a j) ^ 2 ≤ 3 * K0 s * hsNormSq s a := by
  have hc : ∀ i, Summable (fun j => ‖a j i‖) ∧ (∑' j, ‖a j i‖) ^ 2 ≤ K0 s * hsNormSqS s (fun k => a k i) :=
    fun i => l1_sq_bound s hs _ (ha i)
  have hsumm : Summable (Acomp a) := by
    unfold Acomp; exact summable_sum fun i _ => (hc i).1
  refine ⟨hsumm, ?_⟩
  have e : ∑' j, Acomp a j = ∑ i, ∑' j, ‖a j i‖ := by
    unfold Acomp; exact Summable.tsum_finsetSum (fun i _ => (hc i).1)
  rw [e, Fin.sum_univ_three]
  have h0 := (hc 0).2
  have h1 := (hc 1).2
  have h2 := (hc 2).2
  have hq : hsNormSq s a = hsNormSqS s (fun k => a k 0) + hsNormSqS s (fun k => a k 1) + hsNormSqS s (fun k => a k 2) := by
    unfold hsNormSq; rw [Fin.sum_univ_three]
  rw [hq]
  nlinarith [sq_nonneg ((∑' j, ‖a j 0‖) - ∑' j, ‖a j 1‖), sq_nonneg ((∑' j, ‖a j 1‖) - ∑' j, ‖a j 2‖),
    sq_nonneg ((∑' j, ‖a j 0‖) - ∑' j, ‖a j 2‖)]

lemma Bt_bound (s : ℝ) (b : Field) (hb : InHs s b) (α : Fin 3) :
    Summable (fun m => Bt s b α m ^ 2) ∧ ∑' m, Bt s b α m ^ 2 ≤ hsNormSq s b := by
  have hga : Summable fun k => weight s k ^ 2 * ‖b k α‖ ^ 2 := hb α
  have e : (fun m => Bt s b α m ^ 2) = fun k => weight s k ^ 2 * ‖b k α‖ ^ 2 := by
    funext m; unfold Bt; rw [mul_pow]
  rw [e]
  exact ⟨hga, hsNormSqS_le s b α⟩

lemma P_sq_le (f : Field) (j : Mode) : Acomp f j ^ 2 ≤ 3 * ∑ i, ‖f j i‖ ^ 2 := by
  unfold Acomp; rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖f j 0‖ - ‖f j 1‖), sq_nonneg (‖f j 1‖ - ‖f j 2‖), sq_nonneg (‖f j 0‖ - ‖f j 2‖)]

lemma At_bound (s : ℝ) (a : Field) (ha : InHs s a) :
    Summable (fun j => At s a j ^ 2) ∧ ∑' j, At s a j ^ 2 ≤ 3 * hsNormSq s a := by
  have ha' : ∀ i, Summable fun k => weight s k ^ 2 * ‖a k i‖ ^ 2 := ha
  have hdom : Summable fun j => 3 * ∑ i, weight s j ^ 2 * ‖a j i‖ ^ 2 := (summable_sum fun i _ => ha' i).mul_left 3
  have hle : ∀ j, At s a j ^ 2 ≤ 3 * ∑ i, weight s j ^ 2 * ‖a j i‖ ^ 2 := by
    intro j
    unfold At; rw [mul_pow]
    calc weight s j ^ 2 * Acomp a j ^ 2 ≤ weight s j ^ 2 * (3 * ∑ i, ‖a j i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (P_sq_le a j) (sq_nonneg _)
      _ = 3 * ∑ i, weight s j ^ 2 * ‖a j i‖ ^ 2 := by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hs : Summable (fun j => At s a j ^ 2) := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hdom
  refine ⟨hs, ?_⟩
  calc ∑' j, At s a j ^ 2 ≤ ∑' j, 3 * ∑ i, weight s j ^ 2 * ‖a j i‖ ^ 2 := hs.tsum_le_tsum hle hdom
    _ = 3 * hsNormSq s a := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ha' i)]; rfl

lemma bt_bound (s : ℝ) (hs : 3 / 2 < s) (b : Field) (hb : InHs s b) (α : Fin 3) :
    Summable (bt b α) ∧ (∑' m, bt b α m) ^ 2 ≤ K0 s * hsNormSq s b := by
  obtain ⟨h1, h2⟩ := l1_sq_bound s hs (fun k => b k α) (hb α)
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hsNormSqS_le s b α) (K0_nn s))⟩

lemma conv_comm (k : Mode) (u v : Mode → ℝ) : ∑' j, u j * v (k - j) = ∑' j, v j * u (k - j) := by
  have h := (Equiv.subLeft k).tsum_eq (fun j => v j * u (k - j))
  rw [← h]
  refine tsum_congr fun j => ?_
  simp [Equiv.subLeft_apply, mul_comm]

noncomputable def Xf (s : ℝ) (a b : Field) (α : Fin 3) (k : Mode) : ℝ := ∑' j, Acomp a j * Bt s b α (k - j)
noncomputable def Yf (s : ℝ) (a b : Field) (α : Fin 3) (k : Mode) : ℝ := ∑' j, bt b α j * At s a (k - j)

lemma sum_bound (s : ℝ) (hs : 3 / 2 < s) (a b : Field) (ha : InHs s a) (hb : InHs s b) (α : Fin 3) (k : Mode) :
    weight (s - 1) k * ‖Nform k α a b‖ ≤ 2 ^ (s - 1) * (2 * Xf s a b α k + Yf s a b α k) := by
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hP1, _⟩ := P_bound s hs a ha
  obtain ⟨hB2, _⟩ := Bt_bound s b hb α
  obtain ⟨hA2, _⟩ := At_bound s a ha
  obtain ⟨hb1, _⟩ := bt_bound s hs b hb α
  have hX := K2.conv_l1_l2 (Acomp a) (Bt s b α) (Acomp_nn a) (Bt_nn s b α) hP1 hB2
  have hY := K2.conv_l1_l2 (bt b α) (At s a) (bt_nn b α) (At_nn s a) hb1 hA2
  have hXs : Summable fun j => Acomp a j * Bt s b α (k - j) := hX.1 k
  have hYs : Summable fun j => bt b α j * At s a (k - j) := hY.1 k
  have hYs' : Summable fun j => At s a j * bt b α (k - j) := K2.reflect_summable k (bt b α) (At s a) hYs
  have hY' : ∑' j, At s a j * bt b α (k - j) = Yf s a b α k := by
    unfold Yf; exact conv_comm k (At s a) (bt b α)
  have hRs : Summable fun j => 2 ^ (s - 1) * (2 * (Acomp a j * Bt s b α (k - j)) + At s a j * bt b α (k - j)) :=
    ((hXs.mul_left 2).add hYs').mul_left _
  have hwk := weight_pos (s - 1) k
  have hnorm : Summable fun j => ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hRs.div_const (weight (s - 1) k))
    rw [le_div_iff₀ hwk, mul_comm]
    exact pointwise s hs1 a b α k j
  have hN : ‖Nform k α a b‖ ≤ ∑' j, ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ := by
    unfold Nform; exact norm_tsum_le_tsum_norm hnorm
  have hsum : ∑' j, 2 ^ (s - 1) * (2 * (Acomp a j * Bt s b α (k - j)) + At s a j * bt b α (k - j)) =
      2 ^ (s - 1) * (2 * Xf s a b α k + Yf s a b α k) := by
    rw [tsum_mul_left, Summable.tsum_add (hXs.mul_left 2) hYs', tsum_mul_left, hY']
    rfl
  calc weight (s - 1) k * ‖Nform k α a b‖
      ≤ weight (s - 1) k * ∑' j, ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ := mul_le_mul_of_nonneg_left hN hwk.le
    _ = ∑' j, weight (s - 1) k * ‖(∑ i, a j i * ((k - j) i : ℂ)) * b (k - j) α‖ := by rw [tsum_mul_left]
    _ ≤ ∑' j, 2 ^ (s - 1) * (2 * (Acomp a j * Bt s b α (k - j)) + At s a j * bt b α (k - j)) :=
        (hnorm.mul_left _).tsum_le_tsum (fun j => pointwise s hs1 a b α k j) hRs
    _ = 2 ^ (s - 1) * (2 * Xf s a b α k + Yf s a b α k) := hsum

lemma component_bound (s : ℝ) (hs : 3 / 2 < s) (a b : Field) (ha : InHs s a) (hb : InHs s b) (α : Fin 3) :
    Summable (fun k => (weight (s - 1) k * ‖Nform k α a b‖) ^ 2) ∧
    ∑' k, (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 ≤ (2 ^ (s - 1)) ^ 2 * (30 * K0 s * hsNormSq s a * hsNormSq s b) := by
  obtain ⟨hP1, hP2⟩ := P_bound s hs a ha
  obtain ⟨hB2, hB3⟩ := Bt_bound s b hb α
  obtain ⟨hA2, hA3⟩ := At_bound s a ha
  obtain ⟨hb1, hb2⟩ := bt_bound s hs b hb α
  have hX := K2.conv_l1_l2 (Acomp a) (Bt s b α) (Acomp_nn a) (Bt_nn s b α) hP1 hB2
  have hY := K2.conv_l1_l2 (bt b α) (At s a) (bt_nn b α) (At_nn s a) hb1 hA2
  have hXsq : Summable fun k => Xf s a b α k ^ 2 := hX.2.1
  have hYsq : Summable fun k => Yf s a b α k ^ 2 := hY.2.1
  have hc : (0 : ℝ) ≤ (2 ^ (s - 1)) ^ 2 := sq_nonneg _
  have hpt : ∀ k, (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 ≤ (2 ^ (s - 1)) ^ 2 * (8 * Xf s a b α k ^ 2 + 2 * Yf s a b α k ^ 2) := by
    intro k
    have h0 : 0 ≤ weight (s - 1) k * ‖Nform k α a b‖ := mul_nonneg (weight_nn _ _) (norm_nonneg _)
    have h1 := sum_bound s hs a b ha hb α k
    have h3 : (2 * Xf s a b α k + Yf s a b α k) ^ 2 ≤ 8 * Xf s a b α k ^ 2 + 2 * Yf s a b α k ^ 2 := by
      nlinarith [sq_nonneg (2 * Xf s a b α k - Yf s a b α k)]
    calc (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 ≤ (2 ^ (s - 1) * (2 * Xf s a b α k + Yf s a b α k)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (2 ^ (s - 1)) ^ 2 * (2 * Xf s a b α k + Yf s a b α k) ^ 2 := by rw [mul_pow]
      _ ≤ (2 ^ (s - 1)) ^ 2 * (8 * Xf s a b α k ^ 2 + 2 * Yf s a b α k ^ 2) := mul_le_mul_of_nonneg_left h3 hc
  have hdom : Summable fun k => (2 ^ (s - 1)) ^ 2 * (8 * Xf s a b α k ^ 2 + 2 * Yf s a b α k ^ 2) :=
    ((hXsq.mul_left 8).add (hYsq.mul_left 2)).mul_left _
  have hS : Summable fun k => (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hpt hdom
  refine ⟨hS, ?_⟩
  have hQa := hsNormSq_nn s a
  have hQb := hsNormSq_nn s b
  have hK := K0_nn s
  have hXt : ∑' k, Xf s a b α k ^ 2 ≤ 3 * K0 s * hsNormSq s a * hsNormSq s b := by
    refine hX.2.2.trans ?_
    exact mul_le_mul hP2 hB3 (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
  have hYt : ∑' k, Yf s a b α k ^ 2 ≤ K0 s * hsNormSq s b * (3 * hsNormSq s a) := by
    refine hY.2.2.trans ?_
    exact mul_le_mul hb2 hA3 (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
  calc ∑' k, (weight (s - 1) k * ‖Nform k α a b‖) ^ 2
      ≤ ∑' k, (2 ^ (s - 1)) ^ 2 * (8 * Xf s a b α k ^ 2 + 2 * Yf s a b α k ^ 2) := hS.tsum_le_tsum hpt hdom
    _ = (2 ^ (s - 1)) ^ 2 * (8 * ∑' k, Xf s a b α k ^ 2 + 2 * ∑' k, Yf s a b α k ^ 2) := by
        rw [tsum_mul_left, Summable.tsum_add (hXsq.mul_left 8) (hYsq.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ (2 ^ (s - 1)) ^ 2 * (30 * K0 s * hsNormSq s a * hsNormSq s b) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        nlinarith [hXt, hYt]

/-- THE LEAF. The non-conservative bilinear estimate (also the bilinear difference estimate, applied to `u - v`). -/
theorem nonconservative_estimate (s : ℝ) (hs : 3 / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Field, InHs s a → InHs s b →
      InHs (s - 1) (nonlin2 a b) ∧ hsNormSq (s - 1) (nonlin2 a b) ≤ C * hsNormSq s a * hsNormSq s b := by
  refine ⟨360 * π ^ 2 * (2 ^ (s - 1)) ^ 2 * K0 s + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (K0_nn s)) one_pos, fun a b ha hb => ?_⟩
  have e : ∀ α : Fin 3, hsNormSqS (s - 1) (fun k => nonlin2 a b k α) = (2 * π) ^ 2 * ∑' k, (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 := by
    intro α
    unfold hsNormSqS
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    show weight (s - 1) k ^ 2 * ‖(2 * π * Complex.I) * Nform k α a b‖ ^ 2 = _
    rw [norm_mul, norm_two_pi_I]; ring
  refine ⟨fun α => ?_, ?_⟩
  · obtain ⟨hs_α, _⟩ := component_bound s hs a b ha hb α
    have hfun : (fun k => weight (s - 1) k ^ 2 * ‖nonlin2 a b k α‖ ^ 2) =
        fun k => (2 * π) ^ 2 * (weight (s - 1) k * ‖Nform k α a b‖) ^ 2 := by
      funext k
      show weight (s - 1) k ^ 2 * ‖(2 * π * Complex.I) * Nform k α a b‖ ^ 2 = _
      rw [norm_mul, norm_two_pi_I]; ring
    show Summable fun k => weight (s - 1) k ^ 2 * ‖nonlin2 a b k α‖ ^ 2
    rw [hfun]; exact hs_α.mul_left _
  · have hterm : ∀ α : Fin 3, hsNormSqS (s - 1) (fun k => nonlin2 a b k α) ≤
        (2 * π) ^ 2 * ((2 ^ (s - 1)) ^ 2 * (30 * K0 s * hsNormSq s a * hsNormSq s b)) := by
      intro α
      obtain ⟨_, hb_α⟩ := component_bound s hs a b ha hb α
      rw [e α]
      exact mul_le_mul_of_nonneg_left hb_α (by positivity)
    have h0 := hterm 0
    have h1 := hterm 1
    have h2 := hterm 2
    have hQ := mul_nonneg (hsNormSq_nn s a) (hsNormSq_nn s b)
    have hsum : hsNormSq (s - 1) (nonlin2 a b) = hsNormSqS (s - 1) (fun k => nonlin2 a b k 0) +
        hsNormSqS (s - 1) (fun k => nonlin2 a b k 1) + hsNormSqS (s - 1) (fun k => nonlin2 a b k 2) := by
      show ∑ i, hsNormSqS (s - 1) (fun k => nonlin2 a b k i) = _
      rw [Fin.sum_univ_three]
    rw [hsum]
    set Q := hsNormSq s a * hsNormSq s b with hQdef
    have hQ' : 0 ≤ Q := hQ
    have e3 : (2 * π) ^ 2 * ((2 ^ (s - 1)) ^ 2 * (30 * K0 s * hsNormSq s a * hsNormSq s b)) =
        120 * π ^ 2 * (2 ^ (s - 1)) ^ 2 * K0 s * Q := by rw [hQdef]; ring
    rw [e3] at h0 h1 h2
    have e4 : (360 * π ^ 2 * (2 ^ (s - 1)) ^ 2 * K0 s + 1) * hsNormSq s a * hsNormSq s b =
        (360 * π ^ 2 * (2 ^ (s - 1)) ^ 2 * K0 s + 1) * Q := by rw [hQdef]; ring
    rw [e4]
    have hkk : 0 ≤ 120 * π ^ 2 * (2 ^ (s - 1)) ^ 2 * K0 s * Q := by
      have := K0_nn s; positivity
    nlinarith [h0, h1, h2, hQ', hkk]

#print axioms nonconservative_estimate

end OpenObligations.Torus.NC
