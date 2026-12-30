import E37P30_Wiener_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

theorem global_of_region {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    (h : eng u₀ * gradSq u₀ < 144 * π ^ 2) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have hP0 : 0 ≤ eng u₀ * gradSq u₀ := mul_nonneg (eng_nonneg _) (gradSq_nn _)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = eng u₀ * gradSq u₀ / (144 * π ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hP0 hM.le
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hM]
    exact h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt q) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ Real.sqrt_nonneg _
  have hθ4 : θ ^ 4 = q := by
    have h1 : θ ^ 2 = Real.sqrt q := by rw [hθ, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, h1, Real.sq_sqrt hq0]
  have hθ1 : θ < 1 := by
    by_contra hc
    have h1 : (1:ℝ) ≤ θ ^ 4 := one_le_pow₀ (not_lt.1 hc)
    linarith
  have hP : eng u₀ * gradSq u₀ ≤ θ ^ 4 * (144 * π ^ 2) := by
    rw [hθ4, hq, div_mul_cancel₀ _ hM.ne']
  obtain ⟨Gb, hGb⟩ : ∃ Gb : ℝ, Gb = gradSq u₀ *
      Real.exp (3 * (eng u₀ * gradSq u₀) / (512 * π ^ 2 * (1 - θ))) := ⟨_, rfl⟩
  refine h1_unbounded hs hd hr hmax htop (Real.sqrt (hsNormSq 0 u₀ + Gb / (4 * π ^ 2)))
    (fun t ht0 htlt => ?_)
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  have htI : t ∈ Icc (0:ℝ) t := ⟨ht0, le_rfl⟩
  have hg := gradSq_bound_strict hs hu hd hr ht0 hθ0 hθ1 hP t htI
  rw [← hGb] at hg
  have h2 : InHs 2 (u t) := hu.inHs t htI
  have h1' : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h2
  have h0' : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h2
  have hsplit := (h1_split h1' h0').2
  have hen := (energy_identity ht0 one_pos hu hd hr).2
  have hI : 0 ≤ ∫ s in (0:ℝ)..t, gradSq (u s) :=
    intervalIntegral.integral_nonneg ht0 (fun s _ => gradSq_nn _)
  have hpi : (0:ℝ) ≤ 4 * π ^ 2 := by positivity
  have hg4 := div_le_div_of_nonneg_right hg hpi
  unfold hsNorm
  exact Real.sqrt_le_sqrt (by linarith)

theorem global_of_radius {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    (h : hsNormSq 1 u₀ < 12) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  refine global_of_region hs hd hr ?_
  have hsplit := (h1_split (hs 1) (hs 0)).2
  have heng := eng_eq (hs 0)
  have hmean0 : 0 ≤ modeE u₀ 0 := modeE_nn _ _
  have hg0 := gradSq_nn u₀
  have he0 := eng_nonneg u₀
  have hG4 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hg0 (by positivity)
  have hsum : eng u₀ + gradSq u₀ / (4 * π ^ 2) ≤ hsNormSq 1 u₀ := by linarith
  have h12 : eng u₀ + gradSq u₀ / (4 * π ^ 2) < 12 := lt_of_le_of_lt hsum h
  have hsq : (eng u₀ + gradSq u₀ / (4 * π ^ 2)) ^ 2 < 144 := by
    have h1 := mul_self_lt_mul_self (add_nonneg he0 hG4) h12
    nlinarith
  have hprod : eng u₀ * (gradSq u₀ / (4 * π ^ 2)) < 36 := by
    nlinarith [sq_nonneg (eng u₀ - gradSq u₀ / (4 * π ^ 2))]
  have h4 := mul_lt_mul_of_pos_left hprod (show (0:ℝ) < 4 * π ^ 2 by positivity)
  have e : 4 * π ^ 2 * (eng u₀ * (gradSq u₀ / (4 * π ^ 2))) = eng u₀ * gradSq u₀ := by
    field_simp
  rw [e] at h4
  linarith

theorem global_of_grad {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    (h : gradSq u₀ < 24 * π ^ 2) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u :=
  global_of_region hs hd hr (inside_of_gradSq_lt (hs 3) (hs 0) h)

end E37P20

#print axioms E37P20.global_of_region
#print axioms E37P20.global_of_radius
#print axioms E37P20.global_of_grad
