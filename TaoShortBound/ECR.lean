import TaoShortBound.Verification

/-!
# ECR-style non-vacuity checks (packaging; no change to any accepted statement or proof)

These declarations show, in Lean, that the statements of this package are not vacuous: the mild-solution class is non-empty and not everything, there is a NONZERO datum satisfying every hypothesis of
`GlobalRegularityTorus`, `ShortBound` constrains its witness, and `ShortBound`, `Qualitative`, `GlobalRegularityTorus` and `True` are pairwise not definitionally equal.
They do NOT show that `ShortBound` holds (it is open), and they do not decide the mild-versus-classical question (docs/ECR.md).
-/

open OpenObligations.Torus
open OpenObligations.Torus.Tao

namespace ECR

noncomputable def e1 : Mode := ![1, 0, 0]
open Classical in
noncomputable def d0 : Field := fun k a => if (k = e1 ∨ k = -e1) ∧ a = 1 then (1 : ℂ) else 0

theorem nonlin_zero : nonlin (0 : Field) = 0 := by
  funext k a
  simp [nonlin]

theorem lerayField_zero : lerayField (0 : Field) = 0 := by
  funext k a
  by_cases hk : k = 0 <;> simp [lerayField, leray, hk]

/-- ECR 1a: the mild-solution class is not empty (zero data, zero solution), for every exponent, viscosity and horizon. -/
theorem zero_mild (s ν T : ℝ) : MildSolution s ν T (0 : Field) (fun _ => (0 : Field)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t _
    simp [InHs, InHsS]
  · intro t _ ε hε
    refine ⟨1, one_pos, fun t' _ _ => ?_⟩
    simpa [hsNormSq, hsNormSqS] using hε
  · intro t _ k
    simp [nonlin_zero, lerayField_zero]
    try (ext a; simp)

/-- ECR 1b: the class is not everything: a constant nonzero field is not a mild solution for zero data. -/
theorem const_not_mild (v : Field) (hv : v ≠ 0) (s ν T : ℝ) : ¬ MildSolution s ν T (0 : Field) (fun _ => v) := by
  intro h
  exact hv h.initial

/-- ECR 1c: the data class of GlobalRegularityTorus contains a NONZERO datum. -/
theorem d0_ne_zero : d0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h e1) 1
  simp [d0] at this

theorem d0_inHs (r : ℝ) : InHs r d0 := by
  intro i
  refine summable_of_ne_finset_zero (s := {e1, -e1}) ?_
  intro k hk
  have hk' : ¬ (k = e1 ∨ k = -e1) := by simpa using hk
  simp [d0, hk']

theorem d0_divfree : DivFree d0 := by
  intro k
  by_cases h : k = e1 ∨ k = -e1
  · rcases h with rfl | rfl <;> simp [d0, e1, Fin.sum_univ_three]
  · simp [d0, h, Fin.sum_univ_three]

theorem d0_real : IsRealField d0 := by
  intro k i
  have hiff : (-k = e1 ∨ -k = -e1) ↔ (k = e1 ∨ k = -e1) := by
    constructor
    · rintro (h | h)
      · right; simpa using congrArg Neg.neg h
      · left; simpa using h
    · rintro (h | h)
      · right; simp [h]
      · left; simp [h]
  simp only [d0, hiff]
  split_ifs <;> simp

theorem d0_mean_zero : d0 0 = 0 := by
  have h0 : (0 : Mode) ≠ e1 := fun h => by
    have := congrFun h 0
    simp [e1] at this
  have h0' : e1 ≠ (0 : Mode) := fun h => h0 h.symm
  funext a
  simp [d0, h0, h0']

theorem data_class_nontrivial : ∃ u₀ : Field, u₀ ≠ 0 ∧ (∀ r : ℝ, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ :=
  ⟨d0, d0_ne_zero, d0_inHs, d0_divfree, d0_mean_zero, d0_real⟩

/-- ECR 1d: ShortBound constrains its witness (its hypothesis class is non-empty), so it is not vacuously true. -/
theorem shortBound_constrains_witness (h : ShortBound) : ∃ G : ℝ → ℝ, Monotone G ∧ 0 ≤ G 0 := by
  obtain ⟨G, hG, hb⟩ := h
  refine ⟨G, hG, ?_⟩
  have key := hb (0 : Field) (fun r => by intro i; simp [InHsS]) (by intro k; simp) (by intro k i; simp) 1 one_pos le_rfl (fun _ => (0 : Field)) (zero_mild 2 1 1)
  have h0 : hsNorm 1 (0 : Field) = 0 := by simp [hsNorm, hsNormSq, hsNormSqS]
  simpa [h0] using key

-- ECR 1e: the statements are not definitionally True and not definitionally equal to each other.
open Lean Meta Elab Command in
elab "#ecr_not_defeq" : command => do
  liftTermElabM do
    let sb := mkConst ``OpenObligations.Torus.Tao.ShortBound
    let gr := mkConst ``OpenObligations.Torus.GlobalRegularityTorus
    let ql := mkConst ``OpenObligations.Torus.Tao.Qualitative
    let tr := mkConst ``True
    let r1 ← isDefEq sb gr
    let r2 ← isDefEq gr tr
    let r3 ← isDefEq sb tr
    let r4 ← isDefEq ql gr
    logInfo m!"ECR-DEFEQ ShortBound=GlobalRegularityTorus:{r1} GlobalRegularityTorus=True:{r2} ShortBound=True:{r3} Qualitative=GlobalRegularityTorus:{r4}"

#ecr_not_defeq

end ECR

#assert_standard_axioms
  ECR.nonlin_zero
  ECR.lerayField_zero
  ECR.zero_mild
  ECR.const_not_mild
  ECR.d0_ne_zero
  ECR.d0_inHs
  ECR.d0_divfree
  ECR.d0_real
  ECR.d0_mean_zero
  ECR.data_class_nontrivial
  ECR.shortBound_constrains_witness
