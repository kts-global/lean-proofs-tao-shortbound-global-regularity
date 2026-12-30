import TaoShortBound.Tao_S547_filled

open Set OpenObligations.Torus

namespace OpenObligations.Torus.Tao

noncomputable section

def DatumBound : Prop :=
  ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → u₀ 0 = 0 → IsRealField u₀ →
    ∀ H : ℝ, 0 < H → ∃ M : ℝ, ∀ T : ℝ, 0 ≤ T → T ≤ H → ∀ u : ℝ → Field,
      MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ M

theorem global_of_trajectory_bound (u₀ : Field) (hs : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀)
    (hB : ∀ H : ℝ, 0 < H → ∃ M : ℝ, ∀ T : ℝ, 0 ≤ T → T ≤ H → ∀ u : ℝ → Field,
      MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ M) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  obtain ⟨Φ, hΦm, hΦ⟩ := subcriticalBootstrapMono_holds
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  by_cases htop : Tstar = ⊤
  · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  · exfalso
    have hlim := OpenObligations.Torus.Blowup.K7_blowup_alternative 2 1 (by norm_num) one_pos u₀ (hs 2) hd Tstar u hmax htop
    obtain ⟨Ts, hTs⟩ : ∃ Ts : ℝ, Ts = Tstar.toReal := ⟨_, rfl⟩
    rw [← hTs] at hlim
    have hTspos : 0 < Ts := by rw [hTs]; exact ENNReal.toReal_pos hmax.pos.ne' htop
    have hlt : ∀ t : ℝ, t < Ts → ENNReal.ofReal t < Tstar := fun t ht => by
      have : Tstar = ENNReal.ofReal Ts := by rw [hTs]; exact (ENNReal.ofReal_toReal htop).symm
      rw [this]; exact (ENNReal.ofReal_lt_ofReal_iff hTspos).2 ht
    obtain ⟨M, hMb⟩ := hB Ts hTspos
    have hM : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNorm 1 (u t) ≤ M :=
      fun t ht0 htT => hMb t ht0 htT.le u (hmax.mild t ht0 (hlt t htT))
    have hsq : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNormSq 2 (u t) ≤ (Φ Ts M (hsNorm 2 u₀)) ^ 2 := by
      intro t ht0 htT
      have h2 := hΦ u₀ hs hd hr t ht0 u (hmax.mild t ht0 (hlt t htT)) M
        (fun τ hτ => hM τ hτ.1 (lt_of_le_of_lt hτ.2 htT)) t ⟨ht0, le_rfl⟩
      have h1 : Real.sqrt (hsNormSq 2 (u t)) ≤ Φ Ts M (hsNorm 2 u₀) := h2.trans (hΦm _ _ htT.le)
      exact (Real.sqrt_le_iff.mp h1).2
    have hev := hlim.eventually (Filter.eventually_gt_atTop ((Φ Ts M (hsNorm 2 u₀)) ^ 2))
    have hIoo : Set.Ioo (0 : ℝ) Ts ∈ nhdsWithin Ts (Set.Iio Ts) := Ioo_mem_nhdsLT hTspos
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Filter.eventually_of_mem hIoo (fun x hx => hx))).exists
    exact absurd ht1 (not_lt.2 (hsq t ht2.1.le ht2.2))

theorem core_global_of_datumBound (hB : DatumBound) : GlobalRegularityTorus := by
  intro ν hν u₀ hs hd hz hr
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have ss : ∀ r, InHs r (Scaling.fscale ν⁻¹ u₀) := fun r => Scaling.inHs_fscale r _ _ (hs r)
  have sd : DivFree (Scaling.fscale ν⁻¹ u₀) := fun k => by
    have : (∑ i, (k i : ℂ) * (Scaling.fscale ν⁻¹ u₀ k i)) = (ν⁻¹ : ℝ) * ∑ i, (k i : ℂ) * u₀ k i := by
      unfold Scaling.fscale; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hd k, mul_zero]
  have sz : Scaling.fscale ν⁻¹ u₀ 0 = 0 := by
    funext i; simp [Scaling.fscale, hz]
  have sr : IsRealField (Scaling.fscale ν⁻¹ u₀) := fun k i => by
    show (ν⁻¹ : ℝ) * u₀ (-k) i = star (((ν⁻¹ : ℝ) : ℂ) * u₀ k i)
    rw [hr k i]; simp [star_mul']
  obtain ⟨w, hw⟩ := global_of_trajectory_bound _ ss sd sr (hB _ ss sd sz sr)
  refine ⟨fun t => Scaling.fscale ν (w (ν * t)), fun T hT => ?_⟩
  have := Scaling.mild_scale_up 2 ν T hν hT (Scaling.fscale ν⁻¹ u₀) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : Scaling.fscale ν (Scaling.fscale ν⁻¹ u₀) = u₀ := by
    funext k a
    simp only [Scaling.fscale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hν', one_mul]
  rwa [e] at this

theorem hsNorm_one_le_two {f : Field} (hf : InHs 2 f) : hsNormSq 1 f ≤ hsNormSq 2 f := by
  unfold hsNormSq hsNormSqS
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : ∀ k, weight 1 k ^ 2 * ‖f k i‖ ^ 2 ≤ weight 2 k ^ 2 * ‖f k i‖ ^ 2 := fun k =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (Fidelity.one_le_weight zero_le_one k))
        (Fidelity.weight_mono (by norm_num) k) 2) (sq_nonneg _)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hle (hf i)) (hf i)

theorem datumBound_of_core_global (hG : GlobalRegularityTorus) : DatumBound := by
  intro u₀ hs hd hz hr H hH
  obtain ⟨w, hw⟩ := hG 1 one_pos u₀ hs hd hz hr
  have hwH := hw H hH.le
  obtain ⟨M, hM0, hM⟩ := Uniq.bounded_on_Icc 2 H w hwH.inHs hwH.continuous
  refine ⟨M, fun T hT hTH u hu => ?_⟩
  have e : u T = w T :=
    Restart.K5_uniqueness 2 1 T (by norm_num) one_pos u₀ u w hu (hw T hT) T ⟨hT, le_rfl⟩
  rw [e]
  exact Real.sqrt_le_iff.mpr ⟨hM0, (hsNorm_one_le_two (hwH.inHs T ⟨hT, hTH⟩)).trans (hM T ⟨hT, hTH⟩)⟩

theorem core_global_iff_datumBound : GlobalRegularityTorus ↔ DatumBound :=
  ⟨datumBound_of_core_global, core_global_of_datumBound⟩

theorem datumBound_of_shortBound (h : ShortBound) : DatumBound :=
  datumBound_of_core_global (core_global_of_shortBound h)

theorem not_core_global_iff_growth :
    ¬ GlobalRegularityTorus ↔
      ∃ u₀ : Field, (∀ r, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ ∧
        ∃ H : ℝ, 0 < H ∧ ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ T ≤ H ∧ ∃ u : ℝ → Field,
          MildSolution 2 1 T u₀ u ∧ M < hsNorm 1 (u T) := by
  rw [core_global_iff_datumBound]
  unfold DatumBound
  push Not
  rfl

end

end OpenObligations.Torus.Tao

#print axioms OpenObligations.Torus.Tao.core_global_iff_datumBound
#print axioms OpenObligations.Torus.Tao.datumBound_of_shortBound
#print axioms OpenObligations.Torus.Tao.not_core_global_iff_growth
