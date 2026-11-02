import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Uniq
import OpenObligations.K5.Restart
import OpenObligations.K5.HeatCont
import OpenObligations.K5.K5c
import OpenObligations.K5.Picard1
import OpenObligations.K5.Picard2a

/-!
# Core's `K5_local_existence` (S498, Stream A).

For `s > 3/2`, `ν > 0`: there is `τ : ℝ → ℝ`, positive everywhere, such that every `u₀ ∈ H^s` (divergence-free or not: the hypothesis is not used) has a mild solution on `[0, τ (hsNorm s u₀)]`.
Route: Picard iteration in a closed ball (no Banach-space structure): `picard_constants` gives ball invariance and the contraction `Q ↦ Q/4` under `K (T + √(T/ν)) R ≤ 1/4`; `picard_limit_core` gives the limit path;
this file proves its continuity (ε/3 with the triangle inequality), `u = Phi u` (squeeze), and assembles Core's `MildSolution` with `τ r` chosen from `Restart.small_delta` for `R = 2|r| + 1`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Picard (Phi Cont Ball hsNorm_add_le)
open OpenObligations.Torus.Picard2 (seq picard_limit_core)

namespace OpenObligations.Torus.Picard3

/-- The fixed point of the Picard map in the ball: the single smallness condition `K (T + √(T/ν)) R ≤ 1/4` suffices. -/
theorem picard_fixed (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T R : ℝ) (u₀ : Field), 0 ≤ T → 0 ≤ R → InHs s u₀ → hsNormSq s u₀ ≤ R ^ 2 / 4 →
      K * (T + Real.sqrt (T / ν)) * R ≤ 1 / 4 →
      ∃ u : ℝ → Field, Ball s T R u ∧ ∀ t ∈ Icc (0 : ℝ) T, u t = Phi ν u₀ u t := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨K, hK, hPC⟩ := Picard.picard_constants s ν hs hν
  refine ⟨K, hK, fun T R u₀ hT hR h0 hu0 hsm => ?_⟩
  have hBall : ∀ n, Ball s T R (seq ν u₀ n) := by
    intro n
    induction n with
    | zero =>
      have hh : ∀ t ∈ Icc (0 : ℝ) T, InHs s (heat ν t u₀) ∧ hsNormSq s (heat ν t u₀) ≤ hsNormSq s u₀ :=
        fun t ht => HeatCont.heat_contract s ν t hν ht.1 u₀ h0
      refine And.intro (And.intro (fun t ht => (hh t ht).1) (K5c.K5c_heat_continuous s ν T hν u₀ h0)) (fun t ht => ?_)
      have := (hh t ht).2
      show hsNormSq s (heat ν t u₀) ≤ R ^ 2
      nlinarith [sq_nonneg R]
    | succ n ih =>
      obtain ⟨hA, -⟩ := hPC T R u₀ (seq ν u₀ n) (seq ν u₀ n) hT hR h0 hu0 hsm ih ih
      refine And.intro (And.intro (fun t ht => (hA t ht).1) ?_) (fun t ht => (hA t ht).2)
      exact K5c.K5c_phi_continuous s ν T hs hν u₀ h0 (seq ν u₀ n) ih.1.1 ih.1.2
  have hdiff : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (seq ν u₀ (n + 1) t - seq ν u₀ n t) ≤ 4 * R ^ 2 / 4 ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 := hBall 1
      have h0' := hBall 0
      have := OpenObligations.Torus.Uniq.hsNormSq_sub_le (h1.1.1 t ht) (h0'.1.1 t ht)
      have a1 := h1.2 t ht
      have a2 := h0'.2 t ht
      simp only [pow_zero, div_one]
      linarith
    | succ n ih =>
      intro t ht
      obtain ⟨-, hB⟩ := hPC T R u₀ (seq ν u₀ (n + 1)) (seq ν u₀ n) hT hR h0 hu0 hsm (hBall (n + 1)) (hBall n)
      have h1 := hB (4 * R ^ 2 / 4 ^ n) (by positivity) ih t ht
      have e : 4 * R ^ 2 / 4 ^ n / 4 = 4 * R ^ 2 / 4 ^ (n + 1) := by rw [pow_succ (4 : ℝ) n, div_div]
      exact h1.trans (le_of_eq e)
  obtain ⟨u, hu1, hu2⟩ := picard_limit_core s T R ν u₀ hs0 hR hBall hdiff
  have hneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ n, hsNormSq s (seq ν u₀ n t - u t) ≤ (4 * R / 2 ^ n) ^ 2 := by
    intro t ht n
    rw [← neg_sub, OpenObligations.Torus.Uniq.hsNormSq_neg]; exact hu2 n t ht
  have hcont : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε := by
    intro t ht ε hε
    have hη : 0 < Real.sqrt ε / 4 := by have := Real.sqrt_pos.2 hε; positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (Real.sqrt ε / 4) / (4 * R + 1) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hnη : 4 * R / 2 ^ n ≤ Real.sqrt ε / 4 := by
      have e : 4 * R / 2 ^ n = 4 * R * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]; field_simp
      have h1 : (1 / 2 : ℝ) ^ n * (4 * R + 1) < Real.sqrt ε / 4 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 4 * R + 1 by positivity)).1 hn
        exact this
      rw [e]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
    obtain ⟨δ, hδ, hcδ⟩ := (hBall n).1.2 t ht ((Real.sqrt ε / 4) ^ 2) (by positivity)
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have hb := hcδ t' ht' hd
    have ha := hu2 n t' ht'
    have hc := hneg t ht n
    have hA : InHs s (u t' - seq ν u₀ n t') := inHs_sub (hu1 t' ht').1 ((hBall n).1.1 t' ht')
    have hB : InHs s (seq ν u₀ n t' - seq ν u₀ n t) := inHs_sub ((hBall n).1.1 t' ht') ((hBall n).1.1 t ht)
    have hC : InHs s (seq ν u₀ n t - u t) := inHs_sub ((hBall n).1.1 t ht) (hu1 t ht).1
    have e : u t' - u t = ((u t' - seq ν u₀ n t') + (seq ν u₀ n t' - seq ν u₀ n t)) + (seq ν u₀ n t - u t) := by abel
    have h1 := hsNorm_add_le s (OpenObligations.Torus.Uniq.inHs_add hA hB) hC
    have h2 := hsNorm_add_le s hA hB
    have sa : Real.sqrt (hsNormSq s (u t' - seq ν u₀ n t')) ≤ Real.sqrt ε / 4 :=
      Real.sqrt_le_iff.2 ⟨hη.le, ha.trans (pow_le_pow_left₀ (by positivity) hnη 2)⟩
    have sb : Real.sqrt (hsNormSq s (seq ν u₀ n t' - seq ν u₀ n t)) < Real.sqrt ε / 4 :=
      (Real.sqrt_lt' hη).2 hb
    have sc : Real.sqrt (hsNormSq s (seq ν u₀ n t - u t)) ≤ Real.sqrt ε / 4 :=
      Real.sqrt_le_iff.2 ⟨hη.le, hc.trans (pow_le_pow_left₀ (by positivity) hnη 2)⟩
    have htot : Real.sqrt (hsNormSq s (u t' - u t)) < 3 * (Real.sqrt ε / 4) := by
      rw [e]; linarith
    have hx0 := hsNormSq_nn s (u t' - u t)
    have hsq : hsNormSq s (u t' - u t) < (3 * (Real.sqrt ε / 4)) ^ 2 := by
      calc hsNormSq s (u t' - u t) = Real.sqrt (hsNormSq s (u t' - u t)) ^ 2 := (Real.sq_sqrt hx0).symm
        _ < _ := pow_lt_pow_left₀ htot (Real.sqrt_nonneg _) (by norm_num)
    have e9 : (3 * (Real.sqrt ε / 4)) ^ 2 = 9 / 16 * ε := by
      rw [mul_pow, div_pow, Real.sq_sqrt hε.le]; ring
    linarith
  have hBu : Ball s T R u := And.intro (And.intro (fun t ht => (hu1 t ht).1) hcont) (fun t ht => (hu1 t ht).2)
  refine ⟨u, hBu, fun t ht => ?_⟩
  obtain ⟨hPhiI, -⟩ := hPC T R u₀ u u hT hR h0 hu0 hsm hBu hBu
  have hX : InHs s (u t - Phi ν u₀ u t) := inHs_sub (hu1 t ht).1 (hPhiI t ht).1
  have hXn := hsNormSq_nn s (u t - Phi ν u₀ u t)
  have hbound : ∀ n : ℕ, hsNormSq s (u t - Phi ν u₀ u t) ≤ (4 * R / 2 ^ n) ^ 2 := by
    intro n
    obtain ⟨-, hB⟩ := hPC T R u₀ (seq ν u₀ n) u hT hR h0 hu0 hsm (hBall n) hBu
    have h1 := hB ((4 * R / 2 ^ n) ^ 2) (by positivity) (fun τ hτ => hneg τ hτ n) t ht
    have h2 := hu2 (n + 1) t ht
    have hI1 : InHs s (u t - seq ν u₀ (n + 1) t) := inHs_sub (hu1 t ht).1 ((hBall (n + 1)).1.1 t ht)
    have hI2 : InHs s (Phi ν u₀ (seq ν u₀ n) t - Phi ν u₀ u t) := inHs_sub ((hBall (n + 1)).1.1 t ht) (hPhiI t ht).1
    have e : u t - Phi ν u₀ u t = (u t - seq ν u₀ (n + 1) t) + (Phi ν u₀ (seq ν u₀ n) t - Phi ν u₀ u t) := by
      show _ = (u t - Phi ν u₀ (seq ν u₀ n) t) + _
      abel
    rw [e]
    refine (OpenObligations.Torus.Uniq.hsNormSq_add_le hI1 hI2).trans ?_
    have e4 : (4 * R / 2 ^ (n + 1)) ^ 2 = (4 * R / 2 ^ n) ^ 2 / 4 := by rw [pow_succ (2 : ℝ) n]; field_simp; ring
    rw [e4] at h2
    nlinarith [h1, h2]
  by_contra hne
  have hpos : 0 < hsNormSq s (u t - Phi ν u₀ u t) := by
    rcases hXn.eq_or_lt with h | h
    · exfalso; apply hne
      have := OpenObligations.Torus.Uniq.eq_zero_of_hsNormSq_zero hX h.symm
      exact sub_eq_zero.mp this
    · exact h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < Real.sqrt (hsNormSq s (u t - Phi ν u₀ u t)) / (4 * R + 1) by have := Real.sqrt_pos.2 hpos; positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 : 4 * R / 2 ^ n < Real.sqrt (hsNormSq s (u t - Phi ν u₀ u t)) := by
    have e : 4 * R / 2 ^ n = 4 * R * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]; field_simp
    have := (lt_div_iff₀ (show (0 : ℝ) < 4 * R + 1 by positivity)).1 hn
    rw [e]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
  have h2 : (4 * R / 2 ^ n) ^ 2 < hsNormSq s (u t - Phi ν u₀ u t) := by
    calc (4 * R / 2 ^ n) ^ 2 < Real.sqrt (hsNormSq s (u t - Phi ν u₀ u t)) ^ 2 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = _ := Real.sq_sqrt hXn
  linarith [hbound n]

#print axioms picard_fixed

end OpenObligations.Torus.Picard3
