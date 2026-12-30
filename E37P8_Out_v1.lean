import E37P8_Cont_v1

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P8

noncomputable section

def mzOutputs (R : ℝ) : Set ℝ :=
  {y | ∃ u₀ : Field, (∀ r : ℝ, InHs r u₀) ∧ DivFree u₀ ∧ IsRealField u₀ ∧ u₀ 0 = 0 ∧ hsNorm 1 u₀ ≤ R ∧
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∃ u : ℝ → Field, MildSolution 2 1 T u₀ u ∧ y = hsNorm 1 (u T)}

theorem globalRegularityTorus_of_meanZero (h : MeanZeroShortBound) : GlobalRegularityTorus :=
  OpenObligations.Torus.Tao.core_global_of_shortBound (shortBound_of_meanZero galTransport_holds h)

theorem meanZero_iff_bddAbove : MeanZeroShortBound ↔ ∀ R : ℝ, BddAbove (mzOutputs R) := by
  constructor
  · rintro ⟨G, hG, h⟩ R
    refine ⟨G R, ?_⟩
    rintro y ⟨v, hv, hd, hr, hz, hR, t, ht, ht1, u, hu, rfl⟩
    exact (h v hv hd hr hz t ht ht1 u hu).trans (hG hR)
  · intro hb
    have bound (R : ℝ) : BddAbove (insert (0 : ℝ) (mzOutputs R)) := by
      obtain ⟨b, h⟩ := hb R
      refine ⟨max 0 b, ?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with h0 | h1
      · exact h0.le.trans (le_max_left _ _)
      · exact (h h1).trans (le_max_right _ _)
    refine ⟨fun R => sSup (insert (0 : ℝ) (mzOutputs R)), ?_, ?_⟩
    · intro a b hab
      apply csSup_le (Set.insert_nonempty _ _)
      intro y hy
      apply le_csSup (bound b)
      rcases Set.mem_insert_iff.mp hy with h0 | h1
      · exact Set.mem_insert_iff.mpr (Or.inl h0)
      · obtain ⟨v, hv, hd, hr, hz, ha, t, ht, ht1, u, hu, he⟩ := h1
        exact Set.mem_insert_iff.mpr (Or.inr ⟨v, hv, hd, hr, hz, ha.trans hab, t, ht, ht1, u, hu, he⟩)
    · intro v hv hd hr hz t ht ht1 u hu
      apply le_csSup (bound (hsNorm 1 v))
      exact Set.mem_insert_iff.mpr (Or.inr ⟨v, hv, hd, hr, hz, le_rfl, t, ht, ht1, u, hu, rfl⟩)

theorem not_meanZero_iff_fixed_radius_escape :
    ¬ MeanZeroShortBound ↔ ∃ k : ℕ, ∀ n : ℕ, ∃ y ∈ mzOutputs (k : ℝ), (n : ℝ) < y := by
  rw [meanZero_iff_bddAbove, not_forall]
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨k, hk⟩ := exists_nat_gt R
    refine ⟨k, fun n => ?_⟩
    by_contra h
    apply hR
    refine ⟨(n : ℝ), ?_⟩
    rintro y ⟨v, hv, hd, hr, hz, ha, t, ht, ht1, u, hu, he⟩
    exact le_of_not_gt (fun hy => h ⟨y, ⟨v, hv, hd, hr, hz, ha.trans hk.le, t, ht, ht1, u, hu, he⟩, hy⟩)
  · rintro ⟨k, h⟩
    refine ⟨(k : ℝ), ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨y, hy, hny⟩ := h n
    exact (not_lt_of_ge (hb hy)) (hn.trans hny)

theorem globalRegularityTorus_of_meanZero_bdd (h : ∀ R : ℝ, BddAbove (mzOutputs R)) : GlobalRegularityTorus :=
  globalRegularityTorus_of_meanZero (meanZero_iff_bddAbove.mpr h)

theorem fixed_energy_history {u0 : Field} {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hd : DivFree u0)
    (hz : u0 0 = 0) {u : ℝ → Field} (hu : MildSolution 2 1 T u0 u) (b : Fin 3 → ℝ) :
    ∃ v : ℝ → Field, MildSolution 2 1 T (galF b 0 u0) v ∧
      ∀ t ∈ Icc (0 : ℝ) T, gradSq (v t) = gradSq (u t) ∧ hsNormSq 0 (v t) = hsNormSq 0 (u t) + ∑ a, (b a) ^ 2 := by
  refine ⟨fun t => galF b t (u t), galTransport_holds b u0 T hT0 hT1 hd u hu, fun t ht => ⟨gradSq_galF b t (u t), ?_⟩⟩
  have hz' : u t 0 = 0 := by
    funext a
    rw [mean_conserved hu ht a, hz]
  exact energy_add_constant 0 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs t ht)) hz' b t

end

end E37P8

#print axioms E37P8.globalRegularityTorus_of_meanZero
#print axioms E37P8.meanZero_iff_bddAbove
#print axioms E37P8.not_meanZero_iff_fixed_radius_escape
#print axioms E37P8.globalRegularityTorus_of_meanZero_bdd
#print axioms E37P8.fixed_energy_history
