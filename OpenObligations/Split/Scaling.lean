import Mathlib
import OpenObligations.Torus.Core

/-!
# ViscosityScaling (S487), proved. On the FIXED torus (no spatial rescaling, the period is untouched).

If `w` is a mild solution with viscosity `μ` on `[0, λT]`, then `t ↦ λ · w(λ t)` is a mild solution with viscosity `λ μ` on `[0, T]` from `λ · w₀`
(`mild_scale`). Two instances:
* `mild_scale_up`   (μ = 1, λ = ν):   a ν = 1 solution on `[0, νT]` gives a viscosity-ν solution on `[0, T]`.
* `mild_scale_down` (μ = ν, λ = ν⁻¹): a viscosity-ν solution on `[0, T]` gives the ν = 1 solution `v(s) = ν⁻¹ u(s/ν)` on `[0, νT]` from `ν⁻¹ u₀`
  (the rescaling `v(x,s) = ν⁻¹ u(x, s/ν)`: the time window is STRETCHED by ν, and the H^s norm is multiplied by ν⁻¹: `hsNorm_fscale`).
Hence a bound of the form `‖u(T)‖_{H¹} ≤ G(‖u₀‖_{H¹})` for T ≤ 1 at viscosity ν is a bound for T ≤ ν at viscosity 1 with `G̃(r) = ν⁻¹ G(ν r)`; the function must carry ν or the window must change.
The qualitative statement has no window, so `qualitative_implies_core_global` needs no bound: ν = 1 global regularity gives all-ν `GlobalRegularityTorus` (data class: smooth, divergence-free, real; Core's extra mean-zero hypothesis is not needed).
-/

set_option maxHeartbeats 800000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral OpenObligations.Torus

namespace OpenObligations.Torus.Scaling

/-- Real scalar multiple of a field. -/
def fscale (c : ℝ) (u : Field) : Field := fun k a => (c : ℂ) * u k a

lemma fscale_sub (c : ℝ) (u v : Field) : fscale c u - fscale c v = fscale c (u - v) := by
  funext k a; simp [fscale, mul_sub]

lemma hsNormSq_fscale (s c : ℝ) (u : Field) : hsNormSq s (fscale c u) = c ^ 2 * hsNormSq s u := by
  unfold hsNormSq hsNormSqS fscale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

lemma hsNorm_fscale (s c : ℝ) (u : Field) : hsNorm s (fscale c u) = |c| * hsNorm s u := by
  unfold hsNorm
  rw [hsNormSq_fscale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma inHs_fscale (s c : ℝ) (u : Field) (h : InHs s u) : InHs s (fscale c u) := by
  intro i
  have := (h i).mul_left (c ^ 2)
  refine this.congr fun k => ?_
  show c ^ 2 * (weight s k ^ 2 * ‖u k i‖ ^ 2) = weight s k ^ 2 * ‖(c : ℂ) * u k i‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

lemma nonlin_fscale (c : ℝ) (u : Field) : nonlin (fscale c u) = fscale (c ^ 2) (nonlin u) := by
  funext k a
  unfold nonlin fscale
  have e : ∀ j, (∑ i, (c : ℂ) * u j i * ((k - j) i : ℂ)) * ((c : ℂ) * u (k - j) a)
      = (c : ℂ) ^ 2 * ((∑ i, u j i * ((k - j) i : ℂ)) * u (k - j) a) := by
    intro j
    have : (∑ i, (c : ℂ) * u j i * ((k - j) i : ℂ)) = (c : ℂ) * ∑ i, u j i * ((k - j) i : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  simp_rw [e]
  rw [tsum_mul_left]
  push_cast
  ring

lemma leray_smul (c : ℝ) (k : Mode) (w : Vec) :
    leray k (fun a => (c : ℂ) * w a) = fun a => (c : ℂ) * leray k w a := by
  unfold leray
  split_ifs with h
  · funext a; simp
  · funext a
    have : (∑ i, (k i : ℂ) * ((c : ℂ) * w i)) = (c : ℂ) * ∑ i, (k i : ℂ) * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

lemma lerayField_fscale (c : ℝ) (u : Field) : lerayField (fscale c u) = fscale c (lerayField u) := by
  funext k
  exact leray_smul c k (u k)

lemma heatMult_scale (l μ t τ : ℝ) (k : Mode) :
    heatMult (l * μ) (t - τ) k = heatMult μ (l * t - l * τ) k := by
  unfold heatMult; congr 1; ring

/-- THE SCALING NODE. A viscosity-μ mild solution on `[0, λT]` gives a viscosity-`λμ` mild solution on `[0, T]`: `u t = λ w(λ t)`, `u₀ = λ w₀`. -/
theorem mild_scale (s μ l T : ℝ) (hl : 0 < l) (hT : 0 ≤ T) (w₀ : Field) (w : ℝ → Field)
    (h : MildSolution s μ (l * T) w₀ w) :
    MildSolution s (l * μ) T (fscale l w₀) (fun t => fscale l (w (l * t))) where
  initial := by
    show fscale l (w (l * 0)) = fscale l w₀
    rw [mul_zero, h.initial]
  inHs := fun t ht =>
    inHs_fscale s l _ (h.inHs (l * t) ⟨mul_nonneg hl.le ht.1, mul_le_mul_of_nonneg_left ht.2 hl.le⟩)
  continuous := by
    intro t ht ε hε
    obtain ⟨δ, hδ, hc⟩ := h.continuous (l * t) ⟨mul_nonneg hl.le ht.1, mul_le_mul_of_nonneg_left ht.2 hl.le⟩ (ε / l ^ 2) (by positivity)
    refine ⟨δ / l, by positivity, fun t' ht' hd => ?_⟩
    have hd' : |l * t' - l * t| < δ := by
      rw [← mul_sub, abs_mul, abs_of_pos hl]
      calc l * |t' - t| < l * (δ / l) := mul_lt_mul_of_pos_left hd hl
        _ = δ := by field_simp
    have h1 := hc (l * t') ⟨mul_nonneg hl.le ht'.1, mul_le_mul_of_nonneg_left ht'.2 hl.le⟩ hd'
    show hsNormSq s (fscale l (w (l * t')) - fscale l (w (l * t))) < ε
    rw [fscale_sub, hsNormSq_fscale]
    calc l ^ 2 * hsNormSq s (w (l * t') - w (l * t)) < l ^ 2 * (ε / l ^ 2) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by field_simp
  duhamel := by
    intro t ht k
    have hmem : l * t ∈ Icc (0 : ℝ) (l * T) := ⟨mul_nonneg hl.le ht.1, mul_le_mul_of_nonneg_left ht.2 hl.le⟩
    have hd := h.duhamel (l * t) hmem k
    set J : Vec := ∫ σ in (0 : ℝ)..(l * t), ((fun a => (heatMult μ (l * t - σ) k : ℂ) * (lerayField (nonlin (w σ))) k a) : Vec) with hJ
    have hI : (∫ τ in (0 : ℝ)..t, ((fun a => (heatMult (l * μ) (t - τ) k : ℂ) * (lerayField (nonlin (fscale l (w (l * τ))))) k a) : Vec))
        = l • J := by
      have e : ∀ τ, ((fun a => (heatMult (l * μ) (t - τ) k : ℂ) * (lerayField (nonlin (fscale l (w (l * τ))))) k a) : Vec)
          = (l ^ 2) • ((fun a => (heatMult μ (l * t - l * τ) k : ℂ) * (lerayField (nonlin (w (l * τ)))) k a) : Vec) := by
        intro τ; funext a
        simp only [nonlin_fscale, lerayField_fscale, fscale, Pi.smul_apply, Complex.real_smul, heatMult_scale]
        push_cast; ring
      rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (fun τ _ => e τ)]
      have key := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
        (fun σ : ℝ => ((fun a => (heatMult μ (l * t - σ) k : ℂ) * (lerayField (nonlin (w σ))) k a) : Vec)) hl.ne'
      rw [intervalIntegral.integral_smul, key, smul_smul, mul_zero, ← hJ]
      congr 1
      field_simp
    rw [hI]
    funext a
    have ha := congrFun hd a
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul] at ha ⊢
    show (l : ℂ) * w (l * t) k a = _
    rw [ha]
    have hh : heatMult (l * μ) t k = heatMult μ (l * t) k := by unfold heatMult; congr 1; ring
    simp only [fscale, hh]
    ring

theorem mild_scale_up (s ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (w₀ : Field) (w : ℝ → Field)
    (h : MildSolution s 1 (ν * T) w₀ w) :
    MildSolution s ν T (fscale ν w₀) (fun t => fscale ν (w (ν * t))) := by
  have := mild_scale s 1 ν T hν hT w₀ w h
  rwa [mul_one] at this

/-- The rescaling `v(x,s) = ν⁻¹ u(x, s/ν)`: a viscosity-ν solution on `[0,T]` becomes the ν = 1 solution on `[0, νT]` from `ν⁻¹ u₀`. -/
theorem mild_scale_down (s ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (u : ℝ → Field)
    (h : MildSolution s ν T u₀ u) :
    MildSolution s 1 (ν * T) (fscale ν⁻¹ u₀) (fun σ => fscale ν⁻¹ (u (ν⁻¹ * σ))) := by
  have hT' : 0 ≤ ν * T := mul_nonneg hν.le hT
  have h' : MildSolution s ν (ν⁻¹ * (ν * T)) u₀ u := by rwa [inv_mul_cancel_left₀ hν.ne']
  have := mild_scale s ν ν⁻¹ (ν * T) (inv_pos.mpr hν) hT' u₀ u h'
  rwa [inv_mul_cancel₀ hν.ne'] at this

/-- ν = 1 global regularity (Tao's Conjecture 1.1 in Core's class: s = 2, smooth divergence-free real data, no mean-zero hypothesis). -/
def QualitativeUnit : Prop :=
  ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u

/-- The fidelity row: ν = 1 regularity implies the all-ν `GlobalRegularityTorus` (Core). No bound, no window. -/
theorem qualitative_implies_core_global (hQ : QualitativeUnit) : GlobalRegularityTorus := by
  intro ν hν u₀ hs hd _ hr
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  obtain ⟨w, hw⟩ := hQ (fscale ν⁻¹ u₀) (fun r => inHs_fscale r _ _ (hs r))
    (fun k => by
      have : (∑ i, (k i : ℂ) * (fscale ν⁻¹ u₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u₀ k i := by
        unfold fscale; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hd k, mul_zero])
    (fun k i => by
      show (ν⁻¹ : ℝ) * u₀ (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u₀ k i)
      rw [hr k i]; simp [star_mul'])
  refine ⟨fun t => fscale ν (w (ν * t)), fun T hT => ?_⟩
  have := mild_scale_up 2 ν T hν hT (fscale ν⁻¹ u₀) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : fscale ν (fscale ν⁻¹ u₀) = u₀ := by
    funext k a
    simp only [fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  rwa [e] at this

#print axioms mild_scale
#print axioms mild_scale_down
#print axioms qualitative_implies_core_global
#print axioms hsNorm_fscale

end OpenObligations.Torus.Scaling
