import E35P4H
import E36_DatumBound
import E36C_LocalK12

set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Tao
open E35P4B (Ex)

namespace E36D

noncomputable section

theorem life_eq_Ici_iff (Tstar : ENNReal) : E36C.Life Tstar = Ici (0 : ℝ) ↔ Tstar = ⊤ := by
  constructor
  · intro h
    by_contra htop
    have hmem : Tstar.toReal ∈ Ici (0 : ℝ) := ENNReal.toReal_nonneg
    rw [← h] at hmem
    have hlt : ENNReal.ofReal Tstar.toReal < Tstar := hmem.2
    rw [ENNReal.ofReal_toReal htop] at hlt
    exact lt_irrefl _ hlt
  · intro h
    rw [h]
    exact E36C.life_top

theorem comparator_of_classicalOn {ν : ℝ} {u₀ : Ex → Ex} {v : Ex → ℝ → Ex} {p : Ex → ℝ → ℝ}
    (h : E36C.ClassicalOn ν (Ici (0 : ℝ)) u₀ v p) :
    NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ (f := 0) v p :=
  ⟨⟨fun x t ht => h.navier_stokes x t ht, fun x t ht => h.div_free x t ht, h.initial_condition,
    h.velocity_smooth, h.pressure_smooth⟩,
    fun t ht => h.velocity_periodic t ht, fun t ht => h.pressure_periodic t ht⟩

theorem K12_global_from_life (ν : ℝ) (hν : 0 < ν) (u₀ : Field) (hall : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (u : ℝ → Field) (hg : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) :
    ∃ p : Ex → ℝ → ℝ,
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν (synth u₀) (f := 0)
        (fun x t => synth (u t) x) p := by
  obtain ⟨p, hp⟩ := E36C.K12_life ν hν u₀ hall hd hr ⊤ (by simp) u (fun T hT _ => hg T hT)
  rw [E36C.life_top] at hp
  exact ⟨p, comparator_of_classicalOn hp⟩

theorem finite_lifespan_H1_unbounded (u₀ : Field) (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    (Tstar : ENNReal) (u : ℝ → Field) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) :
    ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tstar ∧ M < hsNorm 1 (u t) := by
  intro M
  by_contra hcon
  have hM' : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → hsNorm 1 (u t) ≤ M :=
    fun t h0 h1 => by_contra (fun hh => hcon ⟨t, h0, h1, not_le.mp hh⟩)
  obtain ⟨Φ, hΦm, hΦ⟩ := subcriticalBootstrapMono_holds
  have hlim := OpenObligations.Torus.Blowup.K7_blowup_alternative 2 1 (by norm_num) one_pos u₀ (hs 2) hd Tstar u hmax htop
  obtain ⟨Ts, hTs⟩ : ∃ Ts : ℝ, Ts = Tstar.toReal := ⟨_, rfl⟩
  rw [← hTs] at hlim
  have hTspos : 0 < Ts := by rw [hTs]; exact ENNReal.toReal_pos hmax.pos.ne' htop
  have hlt : ∀ t : ℝ, t < Ts → ENNReal.ofReal t < Tstar := fun t ht => by
    have : Tstar = ENNReal.ofReal Ts := by rw [hTs]; exact (ENNReal.ofReal_toReal htop).symm
    rw [this]; exact (ENNReal.ofReal_lt_ofReal_iff hTspos).2 ht
  have hM : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNorm 1 (u t) ≤ M :=
    fun t ht0 htT => hM' t ht0 (hlt t htT)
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

theorem classical_blowup_of_not_globalRegularity : ¬ GlobalRegularityTorus →
    ∃ u₀ : Field, (∀ r, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ ∧
      ∃ (Tstar : ENNReal) (u : ℝ → Field), Tstar ≠ ⊤ ∧ IsMaximalMild 2 1 u₀ Tstar u ∧
        (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tstar ∧ M < hsNorm 1 (u t)) ∧
        ∃ p : Ex → ℝ → ℝ, E36C.ClassicalOn 1 (E36C.Life Tstar) (synth u₀) (fun x t => synth (u t) x) p := by
  intro hn
  obtain ⟨u₀, hs, hd, hz, hr, H, hH, hgrow⟩ := not_core_global_iff_growth.mp hn
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  have htop : Tstar ≠ ⊤ := by
    intro htop
    have hglob : ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u :=
      fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)
    have hwH := hglob H hH.le
    obtain ⟨M, hM0, hM⟩ := Uniq.bounded_on_Icc 2 H u hwH.inHs hwH.continuous
    obtain ⟨T, hT0, hTH, v, hv, hlt⟩ := hgrow M
    have e : v T = u T :=
      Restart.K5_uniqueness 2 1 T (by norm_num) one_pos u₀ v u hv (hglob T hT0) T ⟨hT0, le_rfl⟩
    rw [e] at hlt
    have hle : hsNorm 1 (u T) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨hM0, (hsNorm_one_le_two (hwH.inHs T ⟨hT0, hTH⟩)).trans (hM T ⟨hT0, hTH⟩)⟩
    exact absurd hle (not_le.mpr hlt)
  exact ⟨u₀, hs, hd, hz, hr, Tstar, u, htop, hmax, finite_lifespan_H1_unbounded u₀ hs hd hr Tstar u hmax htop,
    E36C.K12_maximal 1 one_pos u₀ hs hd hr Tstar u hmax⟩

theorem classical_blowup_of_not_statementB : ¬ Clay.NavierStokes.StatementB →
    ∃ u₀ : Field, (∀ r, InHs r u₀) ∧ DivFree u₀ ∧ u₀ 0 = 0 ∧ IsRealField u₀ ∧
      ∃ (Tstar : ENNReal) (u : ℝ → Field), Tstar ≠ ⊤ ∧ IsMaximalMild 2 1 u₀ Tstar u ∧
        (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tstar ∧ M < hsNorm 1 (u t)) ∧
        ∃ p : Ex → ℝ → ℝ, E36C.ClassicalOn 1 (E36C.Life Tstar) (synth u₀) (fun x t => synth (u t) x) p :=
  fun hB => classical_blowup_of_not_globalRegularity (fun hG => hB (E35P4H.bind_discharged hG))

#print axioms life_eq_Ici_iff
#print axioms K12_global_from_life
#print axioms finite_lifespan_H1_unbounded
#print axioms classical_blowup_of_not_globalRegularity
#print axioms classical_blowup_of_not_statementB

end

end E36D
