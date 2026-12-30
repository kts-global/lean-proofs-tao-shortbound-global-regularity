import E37P4_Bridge_v1
import E37P11_Conv_v2
import E37P12_Gron_v1

open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def QuadraticSeverity : Prop :=
  ∃ c : ℝ → ℝ, Monotone c ∧ (∀ a, 0 ≤ c a) ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) - lapSq (u t) ≤ c (hsNorm 1 u₀) * gradSq (u t) ^ 2

theorem gradSq_quadratic_comparison {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      gradSq (u t) ≤ gradSq (u 0) * Real.exp (2 * C * ∫ s in (0 : ℝ)..t, gradSq (u s)) :=
  E37P12.quad_comparison_int (G := fun t => gradSq (u t)) (D := fun s => stretching (u s) - lapSq (u s))
    hT hC (gradSq_cont hu) (fun t _ => gradSq_nn _) (E37P11.D_intervalIntegrable hu hd hr hT)
    (fun t ht => E37P11.gradSq_increment hu hd hr (le_refl 0) ht.1 ht.2) hsev

theorem gradSq_zero_stays {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hsev : ∀ t ∈ Icc (0 : ℝ) T, stretching (u t) - lapSq (u t) ≤ C * gradSq (u t) ^ 2)
    (h0 : gradSq u₀ = 0) : ∀ t ∈ Icc (0 : ℝ) T, gradSq (u t) = 0 := by
  intro t ht
  have h := gradSq_quadratic_comparison hu hd hr hT hC hsev t ht
  rw [hu.initial, h0, zero_mul] at h
  exact le_antisymm h (gradSq_nn _)

theorem shortBound_of_severity : QuadraticSeverity → OpenObligations.Torus.Tao.ShortBound := by
  rintro ⟨c, hcm, hc0, hq⟩
  refine ⟨fun a => Real.sqrt (max a 0 ^ 2 + max a 0 ^ 2 * Real.exp (c a * max a 0 ^ 2)), ?_, ?_⟩
  · intro a b hab
    apply Real.sqrt_le_sqrt
    have h1 : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
    have h2 : c a * max a 0 ^ 2 ≤ c b * max b 0 ^ 2 := mul_le_mul (hcm hab) h1 (by positivity) (hc0 b)
    have h3 : Real.exp (c a * max a 0 ^ 2) ≤ Real.exp (c b * max b 0 ^ 2) := Real.exp_le_exp.2 h2
    have h4 := mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
    linarith
  · intro u₀ hs hd hr T hT hT1 u hu
    obtain ⟨hL, hR, hE, hET, -, hIle⟩ := shortBound_data hs hd hr hT.le hu
    have hq' := hq u₀ hs hd hr T hT hT1 u hu
    have hmain := gradSq_quadratic_comparison hu hd hr hT.le (hc0 (hsNorm 1 u₀)) hq' T ⟨hT.le, le_rfl⟩
    rw [hu.initial] at hmain
    have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
    have hnn : 0 ≤ hsNorm 1 u₀ := by rw [hR]; exact Real.sqrt_nonneg _
    have hA2 : hsNorm 1 u₀ ^ 2 = hsNormSq 0 u₀ + gradSq u₀ / (4 * π ^ 2) := by
      rw [hR, Real.sq_sqrt (add_nonneg (hsNormSq_nn 0 u₀) (div_nonneg (gradSq_nn u₀) hp.le))]
    have hG0nn : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn u₀) hp.le
    have hE0le : hsNormSq 0 u₀ ≤ hsNorm 1 u₀ ^ 2 := by linarith
    have hG0le : gradSq u₀ / (4 * π ^ 2) ≤ hsNorm 1 u₀ ^ 2 := by
      have := hsNormSq_nn 0 u₀
      linarith
    have hexp : Real.exp (2 * c (hsNorm 1 u₀) * ∫ s in (0 : ℝ)..T, gradSq (u s)) ≤
        Real.exp (c (hsNorm 1 u₀) * hsNorm 1 u₀ ^ 2) := by
      apply Real.exp_le_exp.2
      have h1 := mul_le_mul_of_nonneg_left hE0le (hc0 (hsNorm 1 u₀))
      have h2 := mul_le_mul_of_nonneg_left hIle (hc0 (hsNorm 1 u₀))
      linarith
    have h1 : gradSq (u T) / (4 * π ^ 2) ≤
        (gradSq u₀ / (4 * π ^ 2)) * Real.exp (2 * c (hsNorm 1 u₀) * ∫ s in (0 : ℝ)..T, gradSq (u s)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hmain hp.le
    have h2 := mul_le_mul hG0le hexp (Real.exp_pos _).le (sq_nonneg _)
    show hsNorm 1 (u T) ≤ Real.sqrt (max (hsNorm 1 u₀) 0 ^ 2 + max (hsNorm 1 u₀) 0 ^ 2 *
      Real.exp (c (hsNorm 1 u₀) * max (hsNorm 1 u₀) 0 ^ 2))
    rw [max_eq_left hnn, hL]
    apply Real.sqrt_le_sqrt
    linarith

theorem gradSq_doubling_cost {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀)
    {a b q K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hq : 0 ≤ q) (hK : 0 < K)
    (hsev : ∀ t ∈ Icc a b, stretching (u t) - lapSq (u t) ≤ q * gradSq (u t) ^ 2)
    (hGa : gradSq (u a) = K) (hGb : gradSq (u b) = 2 * K) :
    Real.log 2 ≤ 2 * q * ∫ t in a..b, gradSq (u t) := by
  have hT : 0 ≤ T := ha.trans (hab.trans hbT)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T := fun s hs => ⟨ha.trans hs.1, hs.2.trans hbT⟩
  have hDab : IntervalIntegrable (fun s => stretching (u s) - lapSq (u s)) volume a b :=
    (E37P11.D_intervalIntegrable hu hd hr hT).mono_set
      (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact ⟨ha, hab.trans hbT⟩)
        (by rw [Set.uIcc_of_le hT]; exact ⟨ha.trans hab, hbT⟩))
  exact E37P12.doubling_cost_int (G := fun t => gradSq (u t)) (D := fun s => stretching (u s) - lapSq (u s))
    hab hq hK ((gradSq_cont hu).mono hsub) (fun t _ => gradSq_nn _) hDab
    (fun t ht => E37P11.gradSq_increment hu hd hr ha ht.1 (ht.2.trans hbT)) hsev hGa hGb

theorem gradSq_disjoint_doublings {T : ℝ} {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    (n : ℕ) (a b q K : ℕ → ℝ)
    (hmem : ∀ j, j ≤ n → a j ∈ Icc (0 : ℝ) T)
    (hchain : ∀ j, j < n → a j ≤ b j ∧ b j ≤ a (j + 1))
    (hq : ∀ j, j < n → 0 < q j) (hK : ∀ j, j < n → 0 < K j)
    (hGa : ∀ j, j < n → gradSq (u (a j)) = K j) (hGb : ∀ j, j < n → gradSq (u (b j)) = 2 * K j)
    (hsev : ∀ j, j < n → ∀ t ∈ Icc (a j) (b j),
      stretching (u t) - lapSq (u t) ≤ q j * gradSq (u t) ^ 2) :
    Real.log 2 * ∑ j ∈ Finset.range n, 1 / q j ≤ hsNormSq 0 u₀ := by
  obtain ⟨hGi, hen⟩ := energy_identity hT one_pos hu hd hr
  have hE := hsNormSq_nn 0 (u T)
  have hbud : (∫ t in (0 : ℝ)..T, gradSq (u t)) ≤ hsNormSq 0 u₀ / 2 := by linarith
  exact E37P12.disjoint_doubling_sum (G := fun t => gradSq (u t))
    (D := fun s => stretching (u s) - lapSq (u s)) (T := T) (R2 := hsNormSq 0 u₀) hT (gradSq_cont hu)
    (fun t _ => gradSq_nn _) (E37P11.D_intervalIntegrable hu hd hr hT)
    (fun t ht => E37P11.gradSq_increment hu hd hr (le_refl 0) ht.1 ht.2) hbud n a b q K hmem hchain hq hK
    hGa hGb hsev

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.gradSq_quadratic_comparison
#print axioms OpenObligations.Torus.Energy.gradSq_zero_stays
#print axioms OpenObligations.Torus.Energy.shortBound_of_severity
#print axioms OpenObligations.Torus.Energy.gradSq_doubling_cost
#print axioms OpenObligations.Torus.Energy.gradSq_disjoint_doublings
set_option pp.fullNames true in
#print OpenObligations.Torus.Energy.QuadraticSeverity
