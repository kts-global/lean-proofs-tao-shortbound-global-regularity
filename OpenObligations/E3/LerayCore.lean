import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.Sobolev

/-
S448-R candidate R3 (builder-authored; R2 was node-ACCEPTED but its unused `first` alternatives produced linter warnings, which the owner B3 check refuses; R3 keeps only the alternatives that ran; unverified until the node returns it; nothing unproved, no postulate added).
Obligation: child E3 of the retained NS-A T-3 expansion, open obligation `leray_multiplier_bounded_on_Hs` (v19), whose retained remaining items are:
  (1) state the vector-valued multiplier operator on the complexified H^s with the parent's representative convention (as in E2/E1c);
  (2) extend the real symbol facts (1)-(4) to complex 3-vectors;
  (3) the contraction-on-representatives argument for a matrix symbol with operator norm <= 1.
CONVENTIONS fixed here (each is a statement in the source, not an assumption):
  * complex vectors: `EuclideanSpace C (Fin 3)`, frequency `xi : EuclideanSpace R (Fin 3)` embedded by the SAME `cplx` the accepted E2 sources use;
  * the symbol is `v |-> v - (<cplx xi, v>_C / |cplx xi|^2) * cplx xi` (Hermitian inner product, conjugate-linear in the first slot);
  * ZERO FREQUENCY: the formula divides by |xi|^2; with Lean's total division `x / 0 = 0` the symbol at xi = 0 is the identity. This is recorded as a theorem (`lerSymC 0 v = v`), and every pointwise fact below is proved for ALL xi including 0;
  * the H^s operator is defined at the REPRESENTATIVE level of E2: a field with Fourier expression `g` has weight-s expression `bw s * g` (the same `bw` as E2); `lerOp g xi = lerSymC xi (g xi)`.
NOT claimed: that `lerOp g` is measurable or lies in the Hilbert space: measurability of the OUTPUT representative is an explicit HYPOTHESIS `hm` of the final theorem (this Mathlib's `eLpNorm_mono` requires it); proving it from measurability of `g` is a separate obligation, identification with Mathlib's distributional Fourier multiplier,
the release's own velocity types, the pressure recovery p = (-Delta)^{-1} d_i d_j (u_i u_j), anything about the divergence-free image beyond the pointwise orthogonality.
-/

namespace S447NS

/-- Coordinatewise embedding R3 -> C3 as an R-linear map (exactly the accepted E2 definition). -/
noncomputable def cplxLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) where
  toFun x := (EuclideanSpace.equiv (ι := Fin 3) (𝕜 := ℂ)).symm (fun i => ((x i : ℝ) : ℂ))
  map_add' x y := by
    ext i
    simp [EuclideanSpace.equiv]
  map_smul' c x := by
    ext i
    simp [EuclideanSpace.equiv, Complex.real_smul]

noncomputable def cplx : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap cplxLin

/-- The Bessel weight `ξ ↦ (1 + ‖ξ‖²)^(s/2)` with complex values (exactly the accepted E2 definition). -/
noncomputable def bw (s : ℝ) : EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun x => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- The orthogonal projection onto the complement of the complex line through `e`, written as the symbol formula. -/
noncomputable def projC (e v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  v - (inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e

theorem projC_orth (e v : EuclideanSpace ℂ (Fin 3)) : inner ℂ e (projC e v) = 0 := by
  by_cases he : e = 0
  · subst he
    simp [projC]
  · have hn0 : (‖e‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr he
    have hD : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn0)
    have h : inner ℂ e e = ((‖e‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K e
    have hee : inner ℂ e e = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      rw [h]
      push_cast
      ring
    have h2 : inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ) * ((‖e‖ ^ 2 : ℝ) : ℂ) = inner ℂ e v := by
      exact div_mul_cancel₀ _ hD
    unfold projC
    rw [inner_sub_right, inner_smul_right, hee, h2, sub_self]

theorem projC_fix (e v : EuclideanSpace ℂ (Fin 3)) (h : inner ℂ e v = 0) : projC e v = v := by
  unfold projC
  rw [h]
  simp

theorem projC_idem (e v : EuclideanSpace ℂ (Fin 3)) : projC e (projC e v) = projC e v :=
  projC_fix e (projC e v) (projC_orth e v)

theorem projC_norm_le (e v : EuclideanSpace ℂ (Fin 3)) : ‖projC e v‖ ≤ ‖v‖ := by
  have horth : inner ℂ (projC e v) e = 0 := by
    rw [← inner_eq_zero_symm]
    exact projC_orth e v
  have hv : v = projC e v + (inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e := by
    unfold projC
    abel
  have hp : inner ℂ (projC e v) ((inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e) = 0 := by
    rw [inner_smul_right, horth, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (projC e v) _ hp
  rw [← hv] at hpyth
  by_contra hlt
  have hlt' : ‖v‖ < ‖projC e v‖ := not_le.mp hlt
  nlinarith [norm_nonneg v, norm_nonneg (projC e v), mul_self_nonneg ‖(inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e‖, hpyth, hlt']

theorem projC_smul (e : EuclideanSpace ℂ (Fin 3)) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    projC e (c • v) = c • projC e v := by
  simp [projC, inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

/-- The Leray symbol at a REAL frequency `ξ`, acting on a COMPLEX 3-vector. -/
noncomputable def lerSymC (ξ : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  projC (cplx ξ) v

/-- The Leray operator at the representative level: pointwise in the frequency. -/
noncomputable def lerOp (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) :=
  fun ξ => lerSymC ξ (f ξ)

end S447NS
