import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Uniq
import OpenObligations.K5.HeatCont
import OpenObligations.K5.K5c
import OpenObligations.K5.Picard1

/-!
# Picard iteration: the limit path (S498, Stream A; toward Core's `K5_local_existence`).

`seq ν u₀ n` is the Picard iterate (`seq 0 t = heat ν t u₀`, `seq (n+1) = Phi ν u₀ (seq n)`).
From the ball bound `Ball s T R (seq n)` and the contraction bound `hsNormSq s (seq (n+1) t - seq n t) ≤ 4R²/4ⁿ` the modes of `seq n t` form a Cauchy sequence (geometric), the limit path `u` exists,
lies in `H^s` with `hsNormSq s (u t) ≤ R²` (a Fatou lemma for the mode sums) and `hsNormSq s (u t - seq n t) ≤ (4R/2ⁿ)²` (triangle inequality + Fatou).
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Picard (Phi Cont Ball hsNorm_add_le)

namespace OpenObligations.Torus.Picard2

/-- Fatou for the `H^s` mode sums: a mode-wise limit of fields bounded in `H^s` is bounded in `H^s` by the same constant. -/
theorem fatou (s C : ℝ) (f : ℕ → Field) (g : Field)
    (hf : ∀ n, InHs s (f n)) (hC : ∀ n, hsNormSq s (f n) ≤ C)
    (hlim : ∀ k i, Tendsto (fun n => f n k i) atTop (𝓝 (g k i))) :
    InHs s g ∧ hsNormSq s g ≤ C := by
  have hf' : ∀ n i, Summable fun k => weight s k ^ 2 * ‖f n k i‖ ^ 2 := fun n => hf n
  have eq : ∀ u : Field, (∀ i, Summable fun k => weight s k ^ 2 * ‖u k i‖ ^ 2) →
      hsNormSq s u = ∑' k, ∑ i : Fin 3, weight s k ^ 2 * ‖u k i‖ ^ 2 := fun u hu =>
    (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hu i)).symm
  have hfin : ∀ F : Finset Mode, ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2 ≤ C := by
    intro F
    have hT : Tendsto (fun n => ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖f n k i‖ ^ 2) atTop
        (𝓝 (∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2)) := by
      refine tendsto_finset_sum _ (fun k _ => tendsto_finset_sum _ (fun i _ => ?_))
      exact ((hlim k i).norm.pow 2).const_mul (weight s k ^ 2)
    refine le_of_tendsto' hT (fun n => ?_)
    calc ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖f n k i‖ ^ 2
        ≤ ∑' k, ∑ i : Fin 3, weight s k ^ 2 * ‖f n k i‖ ^ 2 :=
          Summable.sum_le_tsum F (fun k _ => Finset.sum_nonneg fun i _ => by positivity) (summable_sum fun i _ => hf' n i)
      _ = hsNormSq s (f n) := (eq (f n) (hf' n)).symm
      _ ≤ C := hC n
  have hgs : ∀ i, Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := by
    intro i
    refine summable_of_sum_le (fun k => by positivity) (c := C) fun F => ?_
    calc ∑ k ∈ F, weight s k ^ 2 * ‖g k i‖ ^ 2 ≤ ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.single_le_sum
            (f := fun i : Fin 3 => weight s k ^ 2 * ‖g k i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
      _ ≤ C := hfin F
  refine ⟨hgs, ?_⟩
  rw [eq g hgs]
  exact Summable.tsum_le_of_sum_le (summable_sum fun i _ => hgs i) hfin

/-- A single mode is bounded by the `H^s` norm (for `s ≥ 0`). -/
lemma comp_le_norm (s : ℝ) (hs0 : 0 ≤ s) {Δ : Field} (hΔ : InHs s Δ) (k : Mode) (i : Fin 3) :
    ‖Δ k i‖ ≤ Real.sqrt (hsNormSq s Δ) := by
  have hΔ' : ∀ i, Summable fun k => weight s k ^ 2 * ‖Δ k i‖ ^ 2 := hΔ
  have h1 : weight s k ^ 2 * ‖Δ k i‖ ^ 2 ≤ hsNormSq s Δ := by
    calc weight s k ^ 2 * ‖Δ k i‖ ^ 2 ≤ ∑' k', weight s k' ^ 2 * ‖Δ k' i‖ ^ 2 :=
          (hΔ' i).le_tsum k (fun j _ => by positivity)
      _ ≤ hsNormSq s Δ := by
          unfold hsNormSq hsNormSqS
          exact Finset.single_le_sum (f := fun i' => ∑' k', weight s k' ^ 2 * ‖Δ k' i'‖ ^ 2)
            (fun i' _ => tsum_nonneg fun _ => by positivity) (Finset.mem_univ i)
  have hw : 1 ≤ weight s k ^ 2 := by have := one_le_weight hs0 k; nlinarith
  have h2 : ‖Δ k i‖ ^ 2 ≤ hsNormSq s Δ := by nlinarith [sq_nonneg ‖Δ k i‖]
  have := Real.abs_le_sqrt h2
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- The Picard iterates. -/
noncomputable def seq (ν : ℝ) (u₀ : Field) : ℕ → ℝ → Field
  | 0 => fun t => heat ν t u₀
  | n + 1 => Phi ν u₀ (seq ν u₀ n)

lemma seq_succ (ν : ℝ) (u₀ : Field) (n : ℕ) : seq ν u₀ (n + 1) = Phi ν u₀ (seq ν u₀ n) := rfl

lemma four_pow (n : ℕ) : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih]; ring

/-- The limit path of the Picard iterates. -/
theorem picard_limit_core (s T R ν : ℝ) (u₀ : Field) (hs0 : 0 ≤ s) (hR : 0 ≤ R)
    (hBall : ∀ n, Ball s T R (seq ν u₀ n))
    (hdiff : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (seq ν u₀ (n + 1) t - seq ν u₀ n t) ≤ 4 * R ^ 2 / 4 ^ n) :
    ∃ u : ℝ → Field,
      (∀ t ∈ Icc (0 : ℝ) T, InHs s (u t) ∧ hsNormSq s (u t) ≤ R ^ 2) ∧
      (∀ n, ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t - seq ν u₀ n t) ≤ (4 * R / 2 ^ n) ^ 2) := by
  have hn : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, Real.sqrt (hsNormSq s (seq ν u₀ (n + 1) t - seq ν u₀ n t)) ≤ 2 * R / 2 ^ n := by
    intro n t ht
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hdiff n t ht).trans (le_of_eq ?_)⟩
    rw [div_pow, mul_pow, ← four_pow n]; ring
  have hchain : ∀ n k : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (hsNormSq s (seq ν u₀ (n + k) t - seq ν u₀ n t)) ≤ 4 * R / 2 ^ n * (1 - (1 / 2 : ℝ) ^ k) := by
    intro n k t ht
    induction k with
    | zero => simp [K5c.hsNormSq_zero]
    | succ k ih =>
      have e : seq ν u₀ (n + (k + 1)) t - seq ν u₀ n t =
          (seq ν u₀ (n + k + 1) t - seq ν u₀ (n + k) t) + (seq ν u₀ (n + k) t - seq ν u₀ n t) := by
        rw [← add_assoc]; abel
      have h1 := inHs_sub ((hBall (n + k + 1)).1.1 t ht) ((hBall (n + k)).1.1 t ht)
      have h2 := inHs_sub ((hBall (n + k)).1.1 t ht) ((hBall n).1.1 t ht)
      rw [e]
      refine (hsNorm_add_le s h1 h2).trans ?_
      have hh := hn (n + k) t ht
      have e2 : 2 * R / 2 ^ (n + k) = 2 * R / 2 ^ n * (1 / 2 : ℝ) ^ k := by
        rw [pow_add, one_div, inv_pow]; field_simp
      calc Real.sqrt (hsNormSq s (seq ν u₀ (n + k + 1) t - seq ν u₀ (n + k) t)) +
            Real.sqrt (hsNormSq s (seq ν u₀ (n + k) t - seq ν u₀ n t))
          ≤ 2 * R / 2 ^ (n + k) + 4 * R / 2 ^ n * (1 - (1 / 2 : ℝ) ^ k) := add_le_add hh ih
        _ = 4 * R / 2 ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by rw [e2, pow_succ]; ring
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) T, ∀ k i, CauchySeq fun n => seq ν u₀ n t k i := by
    intro t ht k i
    refine cauchySeq_of_le_geometric_two (C := 4 * R) (fun n => ?_)
    rw [dist_eq_norm, norm_sub_rev]
    have hΔ := inHs_sub ((hBall (n + 1)).1.1 t ht) ((hBall n).1.1 t ht)
    have h1 := comp_le_norm s hs0 hΔ k i
    have h2 := hn n t ht
    calc ‖seq ν u₀ (n + 1) t k i - seq ν u₀ n t k i‖ = ‖(seq ν u₀ (n + 1) t - seq ν u₀ n t) k i‖ := rfl
      _ ≤ Real.sqrt (hsNormSq s (seq ν u₀ (n + 1) t - seq ν u₀ n t)) := h1
      _ ≤ 2 * R / 2 ^ n := h2
      _ = 4 * R / 2 / 2 ^ n := by ring
  have hex : ∀ t ∈ Icc (0 : ℝ) T, ∀ k i, ∃ L : ℂ, Tendsto (fun n => seq ν u₀ n t k i) atTop (𝓝 L) :=
    fun t ht k i => cauchySeq_tendsto_of_complete (hcauchy t ht k i)
  refine ⟨fun t k i => limUnder atTop (fun n => seq ν u₀ n t k i), ?_, ?_⟩
  · intro t ht
    exact fatou s (R ^ 2) (fun n => seq ν u₀ n t) (fun k i => limUnder atTop (fun n => seq ν u₀ n t k i))
      (fun n => (hBall n).1.1 t ht) (fun n => (hBall n).2 t ht) (fun k i => tendsto_nhds_limUnder (hex t ht k i))
  · intro n t ht
    have hlim : ∀ k i, Tendsto (fun m => (seq ν u₀ (n + m) t - seq ν u₀ n t) k i) atTop
        (𝓝 ((fun k i => limUnder atTop (fun n => seq ν u₀ n t k i)) k i - seq ν u₀ n t k i)) := by
      intro k i
      have h1 := (tendsto_nhds_limUnder (hex t ht k i)).comp (tendsto_atTop_mono (fun m : ℕ => Nat.le_add_left m n) tendsto_id)
      exact h1.sub_const (seq ν u₀ n t k i)
    have hf : ∀ m, InHs s (seq ν u₀ (n + m) t - seq ν u₀ n t) := fun m =>
      inHs_sub ((hBall (n + m)).1.1 t ht) ((hBall n).1.1 t ht)
    have hC : ∀ m, hsNormSq s (seq ν u₀ (n + m) t - seq ν u₀ n t) ≤ (4 * R / 2 ^ n) ^ 2 := by
      intro m
      have h1 := hchain n m t ht
      have h0 : 0 ≤ 4 * R / 2 ^ n * (1 - (1 / 2 : ℝ) ^ m) := by
        have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have : 0 ≤ 4 * R / 2 ^ n := by positivity
        nlinarith
      have h2 : hsNormSq s (seq ν u₀ (n + m) t - seq ν u₀ n t) ≤ (4 * R / 2 ^ n * (1 - (1 / 2 : ℝ) ^ m)) ^ 2 := by
        have hn0 := hsNormSq_nn s (seq ν u₀ (n + m) t - seq ν u₀ n t)
        calc hsNormSq s (seq ν u₀ (n + m) t - seq ν u₀ n t)
            = Real.sqrt (hsNormSq s (seq ν u₀ (n + m) t - seq ν u₀ n t)) ^ 2 := (Real.sq_sqrt hn0).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      refine h2.trans (pow_le_pow_left₀ h0 ?_ 2)
      have : (1 / 2 : ℝ) ^ m ≥ 0 := by positivity
      have h4 : 0 ≤ 4 * R / 2 ^ n := by positivity
      nlinarith
    exact (fatou s _ (fun m => seq ν u₀ (n + m) t - seq ν u₀ n t)
      (fun k i => limUnder atTop (fun n => seq ν u₀ n t k i) - seq ν u₀ n t k i) hf hC hlim).2

#print axioms fatou
#print axioms picard_limit_core

end OpenObligations.Torus.Picard2
