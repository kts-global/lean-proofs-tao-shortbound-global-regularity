import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.K5bClosed
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K4s.K4s
import OpenObligations.Closed.K3

/-!
# Short-time uniqueness (S497, Stream A).

Two mild solutions `u v` of Core's `MildSolution` with the same data coincide on `[0,T]` as soon as `K (T + √(T/ν)) M ≤ 1/2`, where `M` bounds both `hsNorm s` on `[0,T]` (the larger sup norm).
No Gronwall lemma: `w = u - v` satisfies `w(t) = -Duhamel(nonlin u - nonlin v)` (`mild_diff`), `nonlin u - nonlin v = nonlin2 w u + nonlin2 v w` (`nonlin_sub`, from the NC bilinear estimate's `Nform_diff`),
the general-integrand Duhamel bound (`duhamel_general`, K5(b)'s proof with K3 in place of the divergence-free step) gives `‖w(t)‖² ≤ (CD (t+√(t/ν)) B)²` with `B² = 4 CN M² Q`, `Q = sup ‖w‖²`, hence `Q ≤ Q/4`, so `Q = 0`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (abs_comp_le weight_nn modeSq_nn sqrt_inv_mul int_rpow_sub ii_rpow_sub minkowski_fin)

namespace OpenObligations.Torus.Uniq

lemma wpos (s : ℝ) (k : Mode) : 0 < weight s k := by
  unfold weight; exact Real.rpow_pos_of_pos (by linarith [modeSq_nn k]) _

lemma hsNormSq_sub_le {s : ℝ} {f g : Field} (hf : InHs s f) (hg : InHs s g) :
    hsNormSq s (f - g) ≤ 2 * hsNormSq s f + 2 * hsNormSq s g := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hg' : ∀ i, Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg
  have hd' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(f - g) k i‖ ^ 2 := inHs_sub hf hg
  unfold hsNormSq hsNormSqS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsum : Summable fun k => 2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) :=
    ((hf' i).mul_left 2).add ((hg' i).mul_left 2)
  calc ∑' k, weight s k ^ 2 * ‖(f - g) k i‖ ^ 2
      ≤ ∑' k, (2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2)) := by
        refine (hd' i).tsum_le_tsum (fun k => ?_) hsum
        have h1 : ‖(f - g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := by simpa [Pi.sub_apply] using norm_sub_le (f k i) (g k i)
        have h2 : ‖(f - g) k i‖ ^ 2 ≤ 2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
          nlinarith [norm_nonneg ((f - g) k i), norm_nonneg (f k i), norm_nonneg (g k i), sq_nonneg (‖f k i‖ - ‖g k i‖)]
        calc weight s k ^ 2 * ‖(f - g) k i‖ ^ 2 ≤ weight s k ^ 2 * (2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by ring
    _ = 2 * ∑' k, weight s k ^ 2 * ‖f k i‖ ^ 2 + 2 * ∑' k, weight s k ^ 2 * ‖g k i‖ ^ 2 := by
        rw [Summable.tsum_add ((hf' i).mul_left 2) ((hg' i).mul_left 2), tsum_mul_left, tsum_mul_left]

lemma inHs_add {s : ℝ} {f g : Field} (hf : InHs s f) (hg : InHs s g) : InHs s (f + g) := by
  intro i
  have hf' : Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf i
  have hg' : Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg i
  show Summable fun k => weight s k ^ 2 * ‖(f + g) k i‖ ^ 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((hf'.mul_left 2).add (hg'.mul_left 2))
  have h1 : ‖(f + g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := by simpa [Pi.add_apply] using norm_add_le (f k i) (g k i)
  have h2 : ‖(f + g) k i‖ ^ 2 ≤ 2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
    nlinarith [norm_nonneg (f k i), norm_nonneg (g k i), norm_nonneg ((f + g) k i), sq_nonneg (‖f k i‖ - ‖g k i‖)]
  calc weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 ≤ weight s k ^ 2 * (2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) := by ring

lemma hsNormSq_add_le {s : ℝ} {f g : Field} (hf : InHs s f) (hg : InHs s g) :
    hsNormSq s (f + g) ≤ 2 * hsNormSq s f + 2 * hsNormSq s g := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hg' : ∀ i, Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg
  have hd' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 := inHs_add hf hg
  unfold hsNormSq hsNormSqS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsum : Summable fun k => 2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2) :=
    ((hf' i).mul_left 2).add ((hg' i).mul_left 2)
  calc ∑' k, weight s k ^ 2 * ‖(f + g) k i‖ ^ 2
      ≤ ∑' k, (2 * (weight s k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight s k ^ 2 * ‖g k i‖ ^ 2)) := by
        refine (hd' i).tsum_le_tsum (fun k => ?_) hsum
        have h1 : ‖(f + g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := by simpa [Pi.add_apply] using norm_add_le (f k i) (g k i)
        have h2 : ‖(f + g) k i‖ ^ 2 ≤ 2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
          nlinarith [norm_nonneg ((f + g) k i), norm_nonneg (f k i), norm_nonneg (g k i), sq_nonneg (‖f k i‖ - ‖g k i‖)]
        calc weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 ≤ weight s k ^ 2 * (2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by ring
    _ = 2 * ∑' k, weight s k ^ 2 * ‖f k i‖ ^ 2 + 2 * ∑' k, weight s k ^ 2 * ‖g k i‖ ^ 2 := by
        rw [Summable.tsum_add ((hf' i).mul_left 2) ((hg' i).mul_left 2), tsum_mul_left, tsum_mul_left]

lemma hsNormSq_neg (s : ℝ) (f : Field) : hsNormSq s (-f) = hsNormSq s f := by
  unfold hsNormSq hsNormSqS; simp [norm_neg]

lemma eq_zero_of_hsNormSq_zero {s : ℝ} {f : Field} (hf : InHs s f) (h : hsNormSq s f = 0) : f = 0 := by
  have hnn : ∀ i, 0 ≤ hsNormSqS s fun k => f k i := fun i => tsum_nonneg fun k => by positivity
  have hi : ∀ i, hsNormSqS s (fun k => f k i) = 0 := by
    unfold hsNormSq at h
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h i (Finset.mem_univ i)
  funext k i
  have hle : weight s k ^ 2 * ‖f k i‖ ^ 2 ≤ ∑' k', weight s k' ^ 2 * ‖f k' i‖ ^ 2 := by
    simpa using Summable.sum_le_tsum ({k} : Finset Mode) (fun j _ => by positivity) (hf i)
  have h0 : weight s k ^ 2 * ‖f k i‖ ^ 2 ≤ 0 := by
    have := hi i; unfold hsNormSqS at this; linarith
  have hw := pow_pos (wpos s k) 2
  have hn : ‖f k i‖ ^ 2 ≤ 0 := by
    by_contra hneg; push_neg at hneg; have := mul_pos hw hneg; linarith
  have : ‖f k i‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hn (sq_nonneg _))
  exact norm_eq_zero.mp this

/-- A continuous path (Core's `continuous` clause) is bounded: `M` is the sup norm on `[0,T]`. -/
lemma bounded_on_Icc (s T : ℝ) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t) ≤ M ^ 2 := by
  have key : ∃ M0 : ℝ, ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t) ≤ M0 := by
    refine IsCompact.induction_on (isCompact_Icc (a := (0 : ℝ)) (b := T)) (p := fun S => ∃ M0 : ℝ, ∀ t ∈ S, hsNormSq s (u t) ≤ M0) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro S S' hSS' ⟨M0, hM⟩; exact ⟨M0, fun t ht => hM t (hSS' ht)⟩
    · rintro S S' ⟨M1, h1⟩ ⟨M2, h2⟩
      exact ⟨max M1 M2, fun t ht => ht.elim (fun h => (h1 t h).trans (le_max_left _ _)) (fun h => (h2 t h).trans (le_max_right _ _))⟩
    · intro x hx
      obtain ⟨δ, hδ, hcδ⟩ := hc x hx 1 one_pos
      refine ⟨Icc 0 T ∩ Metric.ball x δ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ), 2 * hsNormSq s (u x) + 2, fun t ht => ?_⟩
      have h1 := hcδ t ht.1 (by simpa [Real.dist_eq] using ht.2)
      have h2 := hsNormSq_le_two (hin t ht.1) (hin x hx)
      linarith
  obtain ⟨M0, hM0⟩ := key
  refine ⟨Real.sqrt (max M0 0), Real.sqrt_nonneg _, fun t ht => ?_⟩
  rw [Real.sq_sqrt (le_max_right _ _)]; exact (hM0 t ht).trans (le_max_left _ _)

/-- The Duhamel integral of a general source `G` (Leray-projected, heat-propagated), as in Core's `MildSolution.duhamel`. -/
noncomputable def duhamelOf (ν t : ℝ) (G : ℝ → Field) : Field := fun k =>
  ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (G τ)) k a) : Vec)

lemma pointwise_G (s ν C4 : ℝ) (hν : 0 < ν) (hC4 : 0 < C4)
    (h4 : ∀ x > 0, ∀ u : Field, InHs (s - 1) u → InHs s (heat ν x u) ∧ hsNormSq s (heat ν x u) ≤ C4 * (1 + (ν * x)⁻¹) * hsNormSq (s - 1) u)
    (G : Field) (B x : ℝ) (hx : 0 < x) (hG : InHs (s - 1) G) (hB : hsNormSq (s - 1) G ≤ B ^ 2) :
    InHs s (heat ν x (lerayField G)) ∧
      hsNormSq s (heat ν x (lerayField G)) ≤ (Real.sqrt C4 * B * (1 + ν ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  obtain ⟨hL, hLn, -⟩ := OpenObligations.Torus.Closed.K3_leray_bounded_closed (s - 1) G hG
  obtain ⟨hI4, hN4⟩ := h4 x hx _ hL
  refine ⟨hI4, ?_⟩
  have h2 : hsNormSq s (heat ν x (lerayField G)) ≤ C4 * (1 + (ν * x)⁻¹) * B ^ 2 :=
    hN4.trans (mul_le_mul_of_nonneg_left (hLn.trans hB) (by positivity))
  have hr2 : Real.sqrt ((ν * x)⁻¹) ^ 2 = (ν * x)⁻¹ := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ C4 * B ^ 2 := by positivity
  have e : C4 * (1 + (ν * x)⁻¹) * B ^ 2 = (C4 * B ^ 2) * (1 + Real.sqrt ((ν * x)⁻¹) ^ 2) := by rw [hr2]; ring
  have e2 : (Real.sqrt C4 * B * (1 + Real.sqrt ((ν * x)⁻¹))) ^ 2 = (C4 * B ^ 2) * (1 + Real.sqrt ((ν * x)⁻¹)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC4.le]
  have key : C4 * (1 + (ν * x)⁻¹) * B ^ 2 ≤ (Real.sqrt C4 * B * (1 + Real.sqrt ((ν * x)⁻¹))) ^ 2 := by
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg ((ν * x)⁻¹)]) hp
  rw [sqrt_inv_mul ν x hν hx] at key
  exact h2.trans key

/-- The general √t Duhamel bound: a source bounded in `H^(s-1)` by `B` gives a Duhamel integral in `H^s` bounded by `C (t + √(t/ν)) B`. -/
theorem duhamel_general (s ν : ℝ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ → Field) (T B : ℝ), 0 ≤ T → 0 ≤ B →
      (∀ τ ∈ Icc (0 : ℝ) T, InHs (s - 1) (G τ) ∧ hsNormSq (s - 1) (G τ) ≤ B ^ 2) →
      ∀ t ∈ Icc (0 : ℝ) T, InHs s (duhamelOf ν t G) ∧
        hsNormSq s (duhamelOf ν t G) ≤ (C * (t + Real.sqrt (t / ν)) * B) ^ 2 := by
  classical
  obtain ⟨C4, hC4, h4raw⟩ := OpenObligations.Torus.K4s.K4_heat_smoothing_closed (s - 1) 1 ν zero_le_one hν
  have h4 : ∀ x > 0, ∀ u : Field, InHs (s - 1) u →
      InHs s (heat ν x u) ∧ hsNormSq s (heat ν x u) ≤ C4 * (1 + (ν * x)⁻¹) * hsNormSq (s - 1) u := by
    intro x hx u hu
    have := h4raw x hx u hu
    rw [sub_add_cancel, Real.rpow_one] at this
    exact this
  refine ⟨2 * Real.sqrt C4, by positivity, fun G T B hT hB hG t ht => ?_⟩
  obtain ⟨ht0, htT⟩ := ht
  have hc0 : 0 ≤ Real.sqrt C4 := Real.sqrt_nonneg _
  set c := Real.sqrt C4 with hc
  let g : ℝ → ℝ := fun τ => c * B * (1 + ν ^ (-(1 / 2 : ℝ)) * (t - τ) ^ (-(1 / 2 : ℝ)))
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun τ : ℝ => ν ^ (-(1 / 2 : ℝ)) * (t - τ) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (ii_rpow_sub t).const_mul _
  have hg_int : IntervalIntegrable g volume 0 t := (h1.add h2).const_mul (c * B)
  have hgval : ∫ τ in (0 : ℝ)..t, g τ = c * B * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, int_rpow_sub t ht0]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    ring
  have hq : Real.sqrt (t / ν) = t ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow ht0 hν.le, div_eq_mul_inv, Real.rpow_neg hν.le]
  have hg0 : ∀ τ ∈ Ioo (0 : ℝ) t, 0 ≤ g τ := by
    intro τ hτ
    have : 0 ≤ t - τ := by linarith [hτ.2]
    exact mul_nonneg (mul_nonneg hc0 hB)
      (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg this _)))
  let F : ℝ → Mode → Vec := fun τ k a => (heatMult ν (t - τ) k : ℂ) * (lerayField (G τ)) k a
  have hpoint : ∀ τ ∈ Ioo (0 : ℝ) t, InHs s (F τ) ∧ hsNormSq s (F τ) ≤ g τ ^ 2 := by
    intro τ hτ
    have hmem : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.le.trans htT⟩
    obtain ⟨hGI, hGB⟩ := hG τ hmem
    exact pointwise_G s ν C4 hν hC4 h4 (G τ) B (t - τ) (by linarith [hτ.2]) hGI hGB
  have hbound_all : ∀ Fk : Finset Mode, ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2
      ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
    intro Fk
    let Fk' := Fk.filter (fun k => IntervalIntegrable (fun τ => ((fun a => F τ k a : Vec))) volume 0 t)
    have hmink := minkowski_fin (Fk' ×ˢ (Finset.univ : Finset (Fin 3))) (fun p => weight s p.1)
      (fun p τ => F τ p.1 p.2) t ht0
      (fun p hp => by
        have hvec := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) p.2
        have this : IntervalIntegrable (fun τ => L (fun a => F τ p.1 a)) volume 0 t :=
          ⟨L.integrable_comp hvec.1, L.integrable_comp hvec.2⟩
        simpa [L] using this)
      g hg_int
      (fun τ hτ => by
        have hFI := (hpoint τ hτ).1
        calc ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖F τ p.1 p.2‖ ^ 2
            = ∑ a : Fin 3, ∑ k ∈ Fk', weight s k ^ 2 * ‖F τ k a‖ ^ 2 := by
              rw [Finset.sum_product, Finset.sum_comm]
          _ ≤ ∑ a : Fin 3, ∑' k, weight s k ^ 2 * ‖F τ k a‖ ^ 2 :=
              Finset.sum_le_sum fun a _ => Summable.sum_le_tsum Fk' (fun k _ => by positivity) (hFI a)
          _ = hsNormSq s (F τ) := rfl
          _ ≤ g τ ^ 2 := (hpoint τ hτ).2)
      hg0
    calc ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2
        = ∑ k ∈ Fk', ∑ a : Fin 3, weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hk' => ?_)
          have hni : ¬ IntervalIntegrable (fun τ => ((fun a => F τ k a : Vec))) volume 0 t := fun h =>
            hk' (Finset.mem_filter.mpr ⟨hk, h⟩)
          have hz : duhamelOf ν t G k = 0 := intervalIntegral.integral_undef hni
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hz]; simp
      _ = ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖∫ τ in (0 : ℝ)..t, F τ p.1 p.2‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ => ?_
          have hvec := (Finset.mem_filter.mp hk).2
          have hcomm := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).intervalIntegral_comp_comm hvec
          have : duhamelOf ν t G k a = ∫ τ in (0 : ℝ)..t, F τ k a := by
            show (∫ τ in (0 : ℝ)..t, ((fun a => F τ k a : Vec))) a = _
            simpa using hcomm.symm
          rw [this]
      _ ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := hmink
  have hD0 : ∀ k a, 0 ≤ weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2 := fun k a => by positivity
  have hsumm : ∀ a, Summable fun k => weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2 := fun a =>
    summable_of_sum_le (fun k => hD0 k a) (c := (∫ τ in (0 : ℝ)..t, g τ) ^ 2) fun Fk =>
      (Finset.sum_le_sum (fun k _ => Finset.single_le_sum (f := fun a => weight s k ^ 2 * ‖duhamelOf ν t G k a‖ ^ 2)
        (fun a' _ => hD0 k a') (Finset.mem_univ a))).trans (hbound_all Fk)
  refine ⟨hsumm, ?_⟩
  have hnorm : hsNormSq s (duhamelOf ν t G) ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
    unfold hsNormSq hsNormSqS
    rw [← Summable.tsum_finsetSum (fun a _ => hsumm a)]
    exact Summable.tsum_le_of_sum_le (summable_sum fun a _ => hsumm a) hbound_all
  refine hnorm.trans ?_
  rw [hgval, hq]
  have hB0 : 0 ≤ c * B * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
    have : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg ht0 _)
    exact mul_nonneg (mul_nonneg hc0 hB) (by linarith)
  have hle : c * B * (t + 2 * (ν ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) ≤
      2 * c * (t + t ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ))) * B := by
    nlinarith [mul_nonneg (mul_nonneg hc0 hB) ht0, mul_comm (ν ^ (-(1 / 2 : ℝ))) (t ^ (1 / 2 : ℝ))]
  exact pow_le_pow_left₀ hB0 hle 2

lemma leray_sub (k : Mode) (w w' : Vec) : leray k (w - w') = leray k w - leray k w' := by
  unfold leray
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, if_false]
    funext a
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div, sub_mul]
    ring

lemma lerayField_sub (A B : Field) : lerayField (A - B) = lerayField A - lerayField B := by
  funext k; exact leray_sub k (A k) (B k)

/-- The difference of two mild solutions with the same data is minus the Duhamel integral of the difference of the nonlinearities. -/
theorem mild_diff (s ν T : ℝ) (hs : 1 ≤ s) (u₀ : Field) (u v : ℝ → Field)
    (hu : MildSolution s ν T u₀ u) (hv : MildSolution s ν T u₀ v) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    u t - v t = -(duhamelOf ν t (fun τ => nonlin (u τ) - nonlin (v τ))) := by
  funext k
  have iu := mild_duhamel_integrable s ν T hs u₀ u hu t ht k
  have iv := mild_duhamel_integrable s ν T hs u₀ v hv t ht k
  have e1 := hu.duhamel t ht k
  have e2 := hv.duhamel t ht k
  show u t k - v t k = -(∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ) - nonlin (v τ))) k a) : Vec))
  have hint : (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ) - nonlin (v τ))) k a) : Vec)) =
      fun τ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a) : Vec) -
        ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (v τ))) k a) : Vec) := by
    funext τ; funext a
    simp [lerayField_sub, Pi.sub_apply, mul_sub]
  rw [hint, intervalIntegral.integral_sub iu iv, e1, e2]
  abel

lemma nonlin_sub (s : ℝ) (hs : 1 ≤ s) (f g : Field) (hf : InHs s f) (hg : InHs s g) :
    nonlin f - nonlin g = NC.nonlin2 (f - g) f + NC.nonlin2 g (f - g) := by
  funext k a
  have h := Nform_diff s hs k a f g f g hf hg hf hg
  show (2 * π * Complex.I) * Nform k a f f - (2 * π * Complex.I) * Nform k a g g =
    (2 * π * Complex.I) * Nform k a (f - g) f + (2 * π * Complex.I) * Nform k a g (f - g)
  rw [← mul_sub, h, mul_add]

/-- SHORT-TIME UNIQUENESS (no Gronwall): two mild solutions with the same data coincide on `[0,T]` when `K (T + √(T/ν)) M ≤ 1/2`, `M` bounding both `hsNorm s` on `[0,T]`. -/
theorem short_time_uniqueness (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T M : ℝ) (u₀ : Field) (u v : ℝ → Field), 0 ≤ T → 0 ≤ M →
      MildSolution s ν T u₀ u → MildSolution s ν T u₀ v →
      (∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t) ≤ M ^ 2 ∧ hsNormSq s (v t) ≤ M ^ 2) →
      K * (T + Real.sqrt (T / ν)) * M ≤ 1 / 2 → ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨CD, hCD, hD⟩ := duhamel_general s ν hν
  obtain ⟨CN, hCN, hN⟩ := NC.nonconservative_estimate s hs
  refine ⟨2 * CD * Real.sqrt CN, by positivity, fun T M u₀ u v hT hM hu hv hM' hsmall => ?_⟩
  let S : Set ℝ := (fun t => hsNormSq s (u t - v t)) '' Icc 0 T
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  have hbdS : ∀ y ∈ S, y ≤ 4 * M ^ 2 := by
    rintro y ⟨t, ht, rfl⟩
    have h1 := hsNormSq_sub_le (hu.inHs t ht) (hv.inHs t ht)
    have h2 := hM' t ht
    linarith [h2.1, h2.2]
  set Q := sSup S with hQ
  have hfQ : ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t - v t) ≤ Q := fun t ht => le_csSup ⟨4 * M ^ 2, hbdS⟩ ⟨t, ht, rfl⟩
  have hQ0 : 0 ≤ Q := (hsNormSq_nn s _).trans (hfQ 0 ⟨le_rfl, hT⟩)
  have hKX : ∀ t ∈ Icc (0 : ℝ) T, 2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M ≤ 1 / 2 := by
    intro t ht
    have h1 : t + Real.sqrt (t / ν) ≤ T + Real.sqrt (T / ν) := by
      have : t / ν ≤ T / ν := div_le_div_of_nonneg_right ht.2 hν.le
      linarith [Real.sqrt_le_sqrt this, ht.2]
    have hpos : 0 ≤ 2 * CD * Real.sqrt CN := by positivity
    calc 2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M ≤ 2 * CD * Real.sqrt CN * (T + Real.sqrt (T / ν)) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hpos) hM
      _ ≤ 1 / 2 := hsmall
  set G : ℝ → Field := fun τ => nonlin (u τ) - nonlin (v τ) with hG
  have hGeq : ∀ τ ∈ Icc (0 : ℝ) T, G τ = NC.nonlin2 (u τ - v τ) (u τ) + NC.nonlin2 (v τ) (u τ - v τ) :=
    fun τ hτ => nonlin_sub s hs1 (u τ) (v τ) (hu.inHs τ hτ) (hv.inHs τ hτ)
  have hGb : ∀ τ ∈ Icc (0 : ℝ) T, InHs (s - 1) (G τ) ∧ hsNormSq (s - 1) (G τ) ≤ (2 * Real.sqrt CN * M * Real.sqrt Q) ^ 2 := by
    intro τ hτ
    have hwI := inHs_sub (hu.inHs τ hτ) (hv.inHs τ hτ)
    obtain ⟨hA, hAn⟩ := hN (u τ - v τ) (u τ) hwI (hu.inHs τ hτ)
    obtain ⟨hB, hBn⟩ := hN (v τ) (u τ - v τ) (hv.inHs τ hτ) hwI
    rw [hGeq τ hτ]
    refine ⟨inHs_add hA hB, (hsNormSq_add_le hA hB).trans ?_⟩
    have hq := hfQ τ hτ
    have hm := hM' τ hτ
    have hn1 := hsNormSq_nn s (u τ - v τ); have hn2 := hsNormSq_nn s (u τ); have hn3 := hsNormSq_nn s (v τ)
    have c1 : CN * hsNormSq s (u τ - v τ) * hsNormSq s (u τ) ≤ CN * Q * M ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq hCN.le) hm.1 hn2 (by positivity)
    have c2 : CN * hsNormSq s (v τ) * hsNormSq s (u τ - v τ) ≤ CN * M ^ 2 * Q :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hCN.le) hq hn1 (by positivity)
    have e : (2 * Real.sqrt CN * M * Real.sqrt Q) ^ 2 = 4 * CN * M ^ 2 * Q := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCN.le, Real.sq_sqrt hQ0]; ring
    rw [e]; nlinarith [c1, c2]
  have hBnn : 0 ≤ 2 * Real.sqrt CN * M * Real.sqrt Q := by positivity
  have hmain : ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t - v t) ≤ Q / 4 := by
    intro t ht
    obtain ⟨-, hbd⟩ := hD G T (2 * Real.sqrt CN * M * Real.sqrt Q) hT hBnn hGb t ht
    have hd := mild_diff s ν T hs1 u₀ u v hu hv t ht
    have e1 : hsNormSq s (u t - v t) = hsNormSq s (duhamelOf ν t G) := by rw [hd, hsNormSq_neg]
    rw [e1]
    refine hbd.trans ?_
    have e2 : (CD * (t + Real.sqrt (t / ν)) * (2 * Real.sqrt CN * M * Real.sqrt Q)) ^ 2 =
        (2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M) ^ 2 * Q := by
      have : (CD * (t + Real.sqrt (t / ν)) * (2 * Real.sqrt CN * M * Real.sqrt Q)) =
          (2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M) * Real.sqrt Q := by ring
      rw [this, mul_pow, Real.sq_sqrt hQ0]
    rw [e2]
    have hk0 : 0 ≤ 2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M := by
      have := Real.sqrt_nonneg (t / ν); have := ht.1; positivity
    have hk := hKX t ht
    have hsq : (2 * CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * M) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [hsq, hQ0]
  have hQle : Q ≤ Q / 4 := by
    refine csSup_le hSne ?_
    rintro y ⟨t, ht, rfl⟩
    exact hmain t ht
  have hQz : Q = 0 := by linarith
  intro t ht
  have h0 : hsNormSq s (u t - v t) = 0 := le_antisymm (by have := hfQ t ht; linarith) (hsNormSq_nn s _)
  have := eq_zero_of_hsNormSq_zero (inHs_sub (hu.inHs t ht) (hv.inHs t ht)) h0
  exact sub_eq_zero.mp this

#print axioms short_time_uniqueness
#print axioms bounded_on_Icc
#print axioms duhamel_general
#print axioms mild_diff

end OpenObligations.Torus.Uniq
