import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed

/-!
# Core fidelity (S492): `MildSolution.continuous` implies the integrability `duhamelTerm` needs, for every `s ≥ 1`.

Lean's `∫ τ in 0..t, F τ` is `0` when `F` is not interval integrable, so a `MildSolution` whose integrand is not integrable would assert `u t = heat u₀` for the wrong reason.
This file proves that cannot happen: for `s ≥ 1`, `τ ↦ nonlin (u τ) k a` is continuous on `[0,T]` as soon as `u` is continuous into `H^s` (the `continuous` field of `MildSolution`), hence the Duhamel integrand is continuous and interval integrable.
Route (no 3D summability, no divergence-free): at a fixed mode `k`, `N(f,g) = Σ_j (Σ_i f_j,i (k-j)_i) g_(k-j),a` is a bounded bilinear form on `H⁰ × H¹`: one Cauchy-Schwarz over `j` gives `‖N(f,g)‖ ≤ √(3‖f‖²_{H^s}) √(‖g‖²_{H^s})`.
The bilinear difference `N(u',u') - N(u,u) = N(u'-u,u') + N(u,u'-u)` then turns continuity of `u` into continuity of `nonlin`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory OpenObligations.Torus
open OpenObligations.Torus.K5.Closed (abs_comp_le weight_nn modeSq_nn)

namespace OpenObligations.Torus.Fidelity

lemma cs_tsum {ι : Type*} (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfs : Summable fun i => f i ^ 2) (hgs : Summable fun i => g i ^ 2) :
    Summable (fun i => f i * g i) ∧ ∑' i, f i * g i ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two hf hg
    (by simpa [Real.rpow_two] using hfs) (by simpa [Real.rpow_two] using hgs)
  have hsum : Summable fun i => f i * g i :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i) (hg i)) (fun i => by nlinarith [sq_nonneg (f i - g i)]) ((hfs.add hgs).mul_left (1 / 2))
  refine ⟨hsum, ?_⟩
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [Real.rpow_two] using h

lemma weight_mono {a s : ℝ} (h : a ≤ s) (m : Mode) : weight a m ≤ weight s m := by
  unfold weight
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [modeSq_nn m]) (by linarith)

lemma weight_zero (m : Mode) : weight 0 m = 1 := by
  unfold weight; simp

lemma one_le_weight {s : ℝ} (hs : 0 ≤ s) (m : Mode) : 1 ≤ weight s m := by
  rw [← weight_zero m]; exact weight_mono hs m

lemma comp_le_weight1 (m : Mode) (i : Fin 3) : ‖((m i : ℤ) : ℂ)‖ ≤ weight 1 m := by
  have h := abs_comp_le m i
  have e : weight 1 m = (1 + modeSq m) ^ ((1 : ℝ) / 2) := by unfold weight; norm_num
  rw [e, Complex.norm_intCast]; exact h

lemma hsNormSq_nn (s : ℝ) (u : Field) : 0 ≤ hsNormSq s u :=
  Finset.sum_nonneg fun a _ => tsum_nonneg fun k => by positivity

lemma inHs_sub {s : ℝ} {f g : Field} (hf : InHs s f) (hg : InHs s g) : InHs s (f - g) := by
  intro i
  have hf' : Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf i
  have hg' : Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg i
  show Summable fun k => weight s k ^ 2 * ‖(f - g) k i‖ ^ 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((hf'.mul_left 2).add (hg'.mul_left 2))
  have h1 : ‖(f - g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := by simpa [Pi.sub_apply] using norm_sub_le (f k i) (g k i)
  have h2 : ‖(f - g) k i‖ ^ 2 ≤ 2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
    nlinarith [norm_nonneg (f k i), norm_nonneg (g k i), norm_nonneg ((f - g) k i), sq_nonneg (‖f k i‖ - ‖g k i‖)]
  calc weight s k ^ 2 * ‖(f - g) k i‖ ^ 2 ≤ weight s k ^ 2 * (2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) := by ring

lemma hsNormSq_le_two {s : ℝ} {f g : Field} (hf : InHs s f) (hg : InHs s g) :
    hsNormSq s f ≤ 2 * hsNormSq s g + 2 * hsNormSq s (f - g) := by
  have hd := inHs_sub hf hg
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hg' : ∀ i, Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg
  have hd' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(f - g) k i‖ ^ 2 := hd
  unfold hsNormSq hsNormSqS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsum : Summable fun k => 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖(f - g) k i‖ ^ 2) :=
    ((hg' i).mul_left 2).add ((hd' i).mul_left 2)
  calc ∑' k, weight s k ^ 2 * ‖f k i‖ ^ 2
      ≤ ∑' k, (2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖(f - g) k i‖ ^ 2)) := by
        refine (hf' i).tsum_le_tsum (fun k => ?_) hsum
        have h1 : ‖f k i‖ ≤ ‖g k i‖ + ‖(f - g) k i‖ := by
          have := norm_add_le (g k i) ((f - g) k i)
          simpa [Pi.sub_apply] using this
        have h2 : ‖f k i‖ ^ 2 ≤ 2 * ‖g k i‖ ^ 2 + 2 * ‖(f - g) k i‖ ^ 2 := by
          nlinarith [norm_nonneg (f k i), norm_nonneg (g k i), norm_nonneg ((f - g) k i), sq_nonneg (‖g k i‖ - ‖(f - g) k i‖)]
        calc weight s k ^ 2 * ‖f k i‖ ^ 2 ≤ weight s k ^ 2 * (2 * ‖g k i‖ ^ 2 + 2 * ‖(f - g) k i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by ring
    _ = 2 * ∑' k, weight s k ^ 2 * ‖g k i‖ ^ 2 + 2 * ∑' k, weight s k ^ 2 * ‖(f - g) k i‖ ^ 2 := by
        rw [Summable.tsum_add ((hg' i).mul_left 2) ((hd' i).mul_left 2), tsum_mul_left, tsum_mul_left]

/-- The bilinear form at a fixed mode `k` and output component `a`. -/
noncomputable def Nform (k : Mode) (a : Fin 3) (f g : Field) : ℂ :=
  ∑' j : Mode, (∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a

lemma nonlin_eq_N (u : Field) (k : Mode) (a : Fin 3) : nonlin u k a = (2 * π * Complex.I) * Nform k a u u := rfl

noncomputable def Acomp (f : Field) (j : Mode) : ℝ := ∑ i, ‖f j i‖
noncomputable def Bcomp (g : Field) (a : Fin 3) (m : Mode) : ℝ := weight 1 m * ‖g m a‖

lemma Acomp_nn (f : Field) (j : Mode) : 0 ≤ Acomp f j := Finset.sum_nonneg fun i _ => norm_nonneg _
lemma Bcomp_nn (g : Field) (a : Fin 3) (m : Mode) : 0 ≤ Bcomp g a m := mul_nonneg (weight_nn 1 m) (norm_nonneg _)

lemma Acomp_sq_le (s : ℝ) (hs : 0 ≤ s) (f : Field) (j : Mode) :
    Acomp f j ^ 2 ≤ 3 * ∑ i, weight s j ^ 2 * ‖f j i‖ ^ 2 := by
  have hw : 1 ≤ weight s j ^ 2 := by nlinarith [one_le_weight hs j]
  have hx : ∀ i, ‖f j i‖ ^ 2 ≤ weight s j ^ 2 * ‖f j i‖ ^ 2 := fun i => le_mul_of_one_le_left (sq_nonneg _) hw
  unfold Acomp
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [hx 0, hx 1, hx 2, sq_nonneg (‖f j 0‖ - ‖f j 1‖), sq_nonneg (‖f j 1‖ - ‖f j 2‖), sq_nonneg (‖f j 0‖ - ‖f j 2‖)]

lemma Acomp_sq_summable (s : ℝ) (hs : 0 ≤ s) (f : Field) (hf : InHs s f) :
    Summable (fun j => Acomp f j ^ 2) ∧ ∑' j, Acomp f j ^ 2 ≤ 3 * hsNormSq s f := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hsum : Summable fun j => 3 * ∑ i, weight s j ^ 2 * ‖f j i‖ ^ 2 := (summable_sum fun i _ => hf' i).mul_left 3
  have hsA : Summable fun j => Acomp f j ^ 2 :=
    Summable.of_nonneg_of_le (fun j => by positivity) (Acomp_sq_le s hs f) hsum
  refine ⟨hsA, ?_⟩
  calc ∑' j, Acomp f j ^ 2 ≤ ∑' j, 3 * ∑ i, weight s j ^ 2 * ‖f j i‖ ^ 2 := hsA.tsum_le_tsum (Acomp_sq_le s hs f) hsum
    _ = 3 * hsNormSq s f := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hf' i)]; rfl

lemma Bcomp_sq_summable (s : ℝ) (hs : 1 ≤ s) (g : Field) (a : Fin 3) (hg : InHs s g) :
    Summable (fun m => Bcomp g a m ^ 2) ∧ ∑' m, Bcomp g a m ^ 2 ≤ hsNormSq s g := by
  have hga : Summable fun k => weight s k ^ 2 * ‖g k a‖ ^ 2 := hg a
  have hle : ∀ m, Bcomp g a m ^ 2 ≤ weight s m ^ 2 * ‖g m a‖ ^ 2 := by
    intro m; unfold Bcomp
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nn 1 m) (weight_mono hs m) 2) (sq_nonneg _)
  have hsB : Summable fun m => Bcomp g a m ^ 2 := Summable.of_nonneg_of_le (fun m => sq_nonneg _) hle hga
  refine ⟨hsB, ?_⟩
  calc ∑' m, Bcomp g a m ^ 2 ≤ ∑' m, weight s m ^ 2 * ‖g m a‖ ^ 2 := hsB.tsum_le_tsum hle hga
    _ ≤ hsNormSq s g := by
      unfold hsNormSq
      exact Finset.single_le_sum (f := fun i => hsNormSqS s fun k => g k i) (fun i _ => tsum_nonneg fun k => by positivity) (Finset.mem_univ a)

lemma Nform_bound (s : ℝ) (hs : 1 ≤ s) (k : Mode) (a : Fin 3) (f g : Field) (hf : InHs s f) (hg : InHs s g) :
    Summable (fun j : Mode => (∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a) ∧
    ‖Nform k a f g‖ ≤ Real.sqrt (3 * hsNormSq s f) * Real.sqrt (hsNormSq s g) := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨hAs, hAt⟩ := Acomp_sq_summable s hs0 f hf
  obtain ⟨hBs, hBt⟩ := Bcomp_sq_summable s hs g a hg
  have hB's : Summable fun j : Mode => Bcomp g a (k - j) ^ 2 := by
    have e : (fun j : Mode => Bcomp g a (k - j) ^ 2) = (fun m => Bcomp g a m ^ 2) ∘ (Equiv.subLeft k) := by
      funext j; simp [Equiv.subLeft_apply]
    rw [e]; exact (Equiv.summable_iff (Equiv.subLeft k)).mpr hBs
  have hB't : ∑' j : Mode, Bcomp g a (k - j) ^ 2 = ∑' m, Bcomp g a m ^ 2 := by
    simpa [Equiv.subLeft_apply] using (Equiv.subLeft k).tsum_eq (fun m => Bcomp g a m ^ 2)
  have hcs := cs_tsum (fun j => Acomp f j) (fun j => Bcomp g a (k - j)) (fun j => Acomp_nn f j) (fun j => Bcomp_nn g a (k - j)) hAs hB's
  have hterm : ∀ j, ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a‖ ≤ Acomp f j * Bcomp g a (k - j) := by
    intro j
    rw [norm_mul]
    have h1 : ‖∑ i, f j i * ((k - j) i : ℂ)‖ ≤ Acomp f j * weight 1 (k - j) := by
      calc ‖∑ i, f j i * ((k - j) i : ℂ)‖ ≤ ∑ i, ‖f j i * ((k - j) i : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖f j i‖ * weight 1 (k - j) := Finset.sum_le_sum fun i _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (comp_le_weight1 (k - j) i) (norm_nonneg _)
        _ = Acomp f j * weight 1 (k - j) := by unfold Acomp; rw [Finset.sum_mul]
    calc ‖∑ i, f j i * ((k - j) i : ℂ)‖ * ‖g (k - j) a‖ ≤ (Acomp f j * weight 1 (k - j)) * ‖g (k - j) a‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = Acomp f j * Bcomp g a (k - j) := by unfold Bcomp; ring
  have hAB : Summable fun j => Acomp f j * Bcomp g a (k - j) := hcs.1
  have hnorm_s : Summable fun j => ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a‖ :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hterm hAB
  refine ⟨hnorm_s.of_norm, ?_⟩
  unfold Nform
  calc ‖∑' j, (∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a‖
      ≤ ∑' j, ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) a‖ := norm_tsum_le_tsum_norm hnorm_s
    _ ≤ ∑' j, Acomp f j * Bcomp g a (k - j) := hnorm_s.tsum_le_tsum hterm hAB
    _ ≤ Real.sqrt (∑' j, Acomp f j ^ 2) * Real.sqrt (∑' j, Bcomp g a (k - j) ^ 2) := hcs.2
    _ ≤ Real.sqrt (3 * hsNormSq s f) * Real.sqrt (hsNormSq s g) := by
        rw [hB't]
        exact mul_le_mul (Real.sqrt_le_sqrt hAt) (Real.sqrt_le_sqrt hBt) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma Nform_diff (s : ℝ) (hs : 1 ≤ s) (k : Mode) (a : Fin 3) (f1 f2 g1 g2 : Field)
    (hf1 : InHs s f1) (hf2 : InHs s f2) (hg1 : InHs s g1) (hg2 : InHs s g2) :
    Nform k a f1 g1 - Nform k a f2 g2 = Nform k a (f1 - f2) g1 + Nform k a f2 (g1 - g2) := by
  have s11 := (Nform_bound s hs k a f1 g1 hf1 hg1).1
  have s22 := (Nform_bound s hs k a f2 g2 hf2 hg2).1
  have sd1 := (Nform_bound s hs k a (f1 - f2) g1 (inHs_sub hf1 hf2) hg1).1
  have sd2 := (Nform_bound s hs k a f2 (g1 - g2) hf2 (inHs_sub hg1 hg2)).1
  unfold Nform
  rw [← Summable.tsum_sub s11 s22, ← Summable.tsum_add sd1 sd2]
  refine tsum_congr fun j => ?_
  have hsub : ∑ i, (f1 - f2) j i * ((k - j) i : ℂ) = (∑ i, f1 j i * ((k - j) i : ℂ)) - ∑ i, f2 j i * ((k - j) i : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply, sub_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  ring

lemma norm_two_pi_I : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
  have e : (2 * π * Complex.I : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- THE FIDELITY LEMMA. Continuity of `u` into `H^s` (`MildSolution.continuous`) makes `τ ↦ nonlin (u τ) k a` continuous on `[0,T]`, for every `s ≥ 1`. -/
theorem nonlin_continuousOn (s : ℝ) (hs : 1 ≤ s) (T : ℝ) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε)
    (k : Mode) (a : Fin 3) : ContinuousOn (fun τ => nonlin (u τ) k a) (Icc 0 T) := by
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set Q0 := hsNormSq s (u t0) with hQ0
  have hQ0n : 0 ≤ Q0 := hsNormSq_nn s _
  set L : ℝ := 2 * π * (Real.sqrt 3 * Real.sqrt (2 * Q0 + 2) + Real.sqrt 3 * Real.sqrt Q0) with hL
  have hL0 : 0 ≤ L := by positivity
  have hε1 : 0 < (ε / (L + 1)) ^ 2 := by positivity
  obtain ⟨δ, hδ, hcδ⟩ := hc t0 ht0 (min 1 ((ε / (L + 1)) ^ 2)) (lt_min one_pos hε1)
  refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
  have hΔ := hcδ t' ht' (by simpa [Real.dist_eq] using hd)
  set Δ := hsNormSq s (u t' - u t0) with hΔdef
  have hΔn : 0 ≤ Δ := hsNormSq_nn s _
  have hΔ1 : Δ < 1 := lt_of_lt_of_le hΔ (min_le_left _ _)
  have hΔ2 : Δ < (ε / (L + 1)) ^ 2 := lt_of_lt_of_le hΔ (min_le_right _ _)
  have hQ' : hsNormSq s (u t') ≤ 2 * Q0 + 2 := by
    have := hsNormSq_le_two (hin t' ht') (hin t0 ht0)
    linarith
  have hdiff := Nform_diff s hs k a (u t') (u t0) (u t') (u t0) (hin t' ht') (hin t0 ht0) (hin t' ht') (hin t0 ht0)
  have b1 := (Nform_bound s hs k a (u t' - u t0) (u t') (inHs_sub (hin t' ht') (hin t0 ht0)) (hin t' ht')).2
  have b2 := (Nform_bound s hs k a (u t0) (u t' - u t0) (hin t0 ht0) (inHs_sub (hin t' ht') (hin t0 ht0))).2
  have hsq3 : Real.sqrt (3 * Δ) = Real.sqrt 3 * Real.sqrt Δ := Real.sqrt_mul (by norm_num) _
  have hsq3' : Real.sqrt (3 * Q0) = Real.sqrt 3 * Real.sqrt Q0 := Real.sqrt_mul (by norm_num) _
  have hQs : Real.sqrt (hsNormSq s (u t')) ≤ Real.sqrt (2 * Q0 + 2) := Real.sqrt_le_sqrt hQ'
  have hN : ‖Nform k a (u t') (u t') - Nform k a (u t0) (u t0)‖ ≤ (Real.sqrt 3 * Real.sqrt (2 * Q0 + 2) + Real.sqrt 3 * Real.sqrt Q0) * Real.sqrt Δ := by
    rw [hdiff]
    calc ‖Nform k a (u t' - u t0) (u t') + Nform k a (u t0) (u t' - u t0)‖
        ≤ ‖Nform k a (u t' - u t0) (u t')‖ + ‖Nform k a (u t0) (u t' - u t0)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (3 * Δ) * Real.sqrt (hsNormSq s (u t')) + Real.sqrt (3 * Q0) * Real.sqrt Δ := add_le_add b1 b2
      _ ≤ (Real.sqrt 3 * Real.sqrt Δ) * Real.sqrt (2 * Q0 + 2) + (Real.sqrt 3 * Real.sqrt Q0) * Real.sqrt Δ := by
          rw [hsq3, hsq3']
          exact add_le_add (mul_le_mul_of_nonneg_left hQs (by positivity)) le_rfl
      _ = (Real.sqrt 3 * Real.sqrt (2 * Q0 + 2) + Real.sqrt 3 * Real.sqrt Q0) * Real.sqrt Δ := by ring
  have hsΔ : Real.sqrt Δ < ε / (L + 1) := by
    calc Real.sqrt Δ < Real.sqrt ((ε / (L + 1)) ^ 2) := Real.sqrt_lt_sqrt hΔn hΔ2
      _ = ε / (L + 1) := Real.sqrt_sq (by positivity)
  rw [dist_eq_norm]
  have e1 : nonlin (u t') k a - nonlin (u t0) k a = (2 * π * Complex.I) * (Nform k a (u t') (u t') - Nform k a (u t0) (u t0)) := by
    rw [nonlin_eq_N, nonlin_eq_N]; ring
  rw [e1, norm_mul, norm_two_pi_I]
  have hc2 : 2 * π * ‖Nform k a (u t') (u t') - Nform k a (u t0) (u t0)‖ ≤ L * Real.sqrt Δ := by
    calc 2 * π * ‖Nform k a (u t') (u t') - Nform k a (u t0) (u t0)‖
        ≤ 2 * π * ((Real.sqrt 3 * Real.sqrt (2 * Q0 + 2) + Real.sqrt 3 * Real.sqrt Q0) * Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = L * Real.sqrt Δ := by rw [hL]; ring
  have hlt : L * Real.sqrt Δ < ε := by
    have hLle : L * Real.sqrt Δ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hsΔ.le hL0
    have hfin : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

/-- The Duhamel integrand is continuous on `[0,T]` for each `t` and mode `k`. -/
theorem duhamel_integrand_continuousOn (s ν : ℝ) (hs : 1 ≤ s) (T : ℝ) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε)
    (t : ℝ) (k : Mode) :
    ContinuousOn (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a) : Vec)) (Icc 0 T) := by
  have hN : ∀ a, ContinuousOn (fun τ => nonlin (u τ) k a) (Icc 0 T) := fun a => nonlin_continuousOn s hs T u hin hc k a
  have hH : Continuous fun τ : ℝ => (heatMult ν (t - τ) k : ℂ) := by
    unfold heatMult
    exact Complex.continuous_ofReal.comp (by fun_prop)
  rw [continuousOn_pi]
  intro a
  have hL : ContinuousOn (fun τ => (lerayField (nonlin (u τ))) k a) (Icc 0 T) := by
    unfold lerayField leray
    by_cases hk : k = 0
    · simp only [hk, ite_true]; exact continuousOn_const
    · simp only [hk, hk, ite_false]
      refine (hN a).sub (ContinuousOn.mul ?_ continuousOn_const)
      refine ContinuousOn.div_const ?_ _
      exact continuousOn_finsetSum _ fun i _ => ContinuousOn.mul continuousOn_const (hN i)
  exact hH.continuousOn.mul hL

/-- THE FIDELITY THEOREM: for `s ≥ 1` a `MildSolution` has an interval-integrable Duhamel integrand, so Core's `∫ τ in 0..t, ...` is a genuine integral and never the junk value `0`. -/
theorem mild_duhamel_integrable (s ν T : ℝ) (hs : 1 ≤ s) (u₀ : Field) (u : ℝ → Field) (h : MildSolution s ν T u₀ u)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : Mode) :
    IntervalIntegrable (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a) : Vec)) volume 0 t := by
  have hcont := duhamel_integrand_continuousOn s ν hs T u h.inHs h.continuous t k
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht.1]
  exact hcont.mono (Icc_subset_Icc_right ht.2)

#print axioms nonlin_continuousOn
#print axioms mild_duhamel_integrable

end OpenObligations.Torus.Fidelity
