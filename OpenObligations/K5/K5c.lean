import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K5.HeatCont
import OpenObligations.K5.Incr

/-!
# K5c: time continuity of the Picard map into `H^s` (S498, Stream A).

For `s > 3/2`, `ν > 0`, `u₀ ∈ H^s` and a path `u` continuous into `H^s` on `[0,T]` in the sense of Core's `MildSolution.continuous`,
`t ↦ heat ν t u₀ - duhamelOf ν t (nonlin ∘ u)` is continuous into `H^s` on `[0,T]` in the same ε-δ form.
Pieces: `HeatCont.heat_strong_cont` and `heat_increment` (heat part), `Incr.duhamel_increment` (Duhamel part, with `B = √CN M²` from the NC estimate and `M` from `Uniq.bounded_on_Icc`),
and `Fidelity.duhamel_integrand_continuousOn` (integrability of the integrands).
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Uniq (duhamelOf)

namespace OpenObligations.Torus.K5c

/-- The nonlinearity along a path. -/
noncomputable def Gf (u : ℝ → Field) : ℝ → Field := fun τ => nonlin (u τ)

/-- The increment bound as a function of the step `h`. -/
noncomputable def Ebound (ν CD B T h : ℝ) : ℝ :=
  2 * (Incr.Lam ν h * B * (T + 4 * T ^ (1 / 4 : ℝ))) ^ 2 + 2 * (CD * (h + Real.sqrt (h / ν)) * B) ^ 2

lemma Ebound_cont (ν CD B T : ℝ) : Continuous (Ebound ν CD B T) := by
  unfold Ebound Incr.Lam; fun_prop

lemma Ebound_zero (ν CD B T : ℝ) : Ebound ν CD B T 0 = 0 := by
  simp [Ebound, Incr.Lam]

lemma Ebound_small (ν CD B T ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, |h| < δ → Ebound ν CD B T h < ε := by
  have hcat := (Ebound_cont ν CD B T).continuousAt (x := 0)
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff).1 hcat ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := hδ' (x := h) (by rw [Real.dist_eq, sub_zero]; exact hh)
  rw [Real.dist_eq, Ebound_zero, sub_zero] at this
  exact lt_of_le_of_lt (le_abs_self _) this

lemma hsNormSq_zero (s : ℝ) : hsNormSq s (0 : Field) = 0 := by
  simp [hsNormSq, hsNormSqS]

/-- Heat part: `t ↦ heat ν t u₀` is continuous into `H^s` on `[0,T]` (Core's `continuous` form). -/
theorem K5c_heat_continuous (s ν T : ℝ) (hν : 0 < ν) (u₀ : Field) (h : InHs s u₀) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
      hsNormSq s (heat ν t' u₀ - heat ν t u₀) < ε := by
  intro t ht ε hε
  have hT := HeatCont.heat_strong_cont s ν hν u₀ h
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.tendsto_nhdsWithin_nhds).1 hT ε hε
  refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a < δ → hsNormSq s (heat ν b u₀ - heat ν a u₀) < ε := by
    intro a b ha hab hlt
    rcases hab.eq_or_lt with heq | hlt'
    · subst heq; rw [sub_self, hsNormSq_zero]; exact hε
    · have h1 := HeatCont.heat_increment s ν a b hν ha hab u₀ h
      have h2 := hδ' (x := b - a) (sub_pos.2 hlt') (by rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hlt')]; exact hlt)
      rw [Real.dist_eq, sub_zero] at h2
      have h3 : hsNormSq s (heat ν (b - a) u₀ - u₀) < ε := by
        have := le_abs_self (hsNormSq s (heat ν (b - a) u₀ - u₀)); linarith
      linarith
  rcases le_total t t' with hle | hle
  · exact key t t' ht.1 hle (by rw [abs_of_nonneg (sub_nonneg.2 hle)] at hd; exact hd)
  · have := key t' t ht'.1 hle (by rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hd; exact hd)
    rw [← neg_sub, OpenObligations.Torus.Uniq.hsNormSq_neg]; exact this

/-- The bound on the nonlinearity along a continuous path: `‖nonlin (u τ)‖_{H^(s-1)} ≤ √CN M²`. -/
lemma Gf_bound (s : ℝ) (hs : 3 / 2 < s) (T : ℝ) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc (0 : ℝ) T, InHs (s - 1) (Gf u τ) ∧ hsNormSq (s - 1) (Gf u τ) ≤ B ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := OpenObligations.Torus.Uniq.bounded_on_Icc s T u hin hc
  obtain ⟨CN, hCN, hN⟩ := NC.nonconservative_estimate s hs
  refine ⟨Real.sqrt CN * M ^ 2, by positivity, fun τ hτ => ?_⟩
  obtain ⟨h1, h2⟩ := hN (u τ) (u τ) (hin τ hτ) (hin τ hτ)
  refine ⟨h1, h2.trans ?_⟩
  have hm := hM τ hτ
  have hn := OpenObligations.Torus.Fidelity.hsNormSq_nn s (u τ)
  have e : (Real.sqrt CN * M ^ 2) ^ 2 = CN * M ^ 2 * M ^ 2 := by rw [mul_pow, Real.sq_sqrt hCN.le]; ring
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm hCN.le) hm hn (by positivity)

/-- Integrability of the Duhamel integrands along a continuous path (from the S492 fidelity theorem). -/
lemma Gf_integrable (s ν T : ℝ) (hs1 : 1 ≤ s) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ k, IntervalIntegrable
      (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (Gf u τ)) k a) : Vec)) volume 0 t := by
  intro t ht k
  have hcont := duhamel_integrand_continuousOn s ν hs1 T u hin hc t k
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht.1]
  exact hcont.mono (Icc_subset_Icc_right ht.2)

/-- Duhamel part: `t ↦ duhamelOf ν t (nonlin ∘ u)` is continuous into `H^s` on `[0,T]` (Core's `continuous` form). -/
theorem K5c_duhamel_continuous (s ν T : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
      hsNormSq s (duhamelOf ν t' (Gf u) - duhamelOf ν t (Gf u)) < ε := by
  intro t ht ε hε
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨CD, hCD, hI⟩ := Incr.duhamel_increment s ν hν
  obtain ⟨B, hB0, hGb⟩ := Gf_bound s hs T u hin hc
  have hint := Gf_integrable s ν T hs1 u hin hc
  obtain ⟨δ, hδ, hlt⟩ := Ebound_small ν CD B T ε hε
  refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
  rcases le_total t t' with hle | hle
  · have h1 := hI T B (Gf u) hB0 hint hGb t t' ht.1 hle ht'.2
    have h2 := hlt (t' - t) (by rw [abs_of_nonneg (sub_nonneg.2 hle)]; rw [abs_of_nonneg (sub_nonneg.2 hle)] at hd; exact hd)
    exact lt_of_le_of_lt h1 h2
  · have h1 := hI T B (Gf u) hB0 hint hGb t' t ht'.1 hle ht.2
    have h2 := hlt (t - t') (by rw [abs_of_nonneg (sub_nonneg.2 hle)]; rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hd; exact hd)
    have e := OpenObligations.Torus.Uniq.hsNormSq_neg s (duhamelOf ν t' (Gf u) - duhamelOf ν t (Gf u))
    rw [neg_sub] at e
    rw [← e]
    exact lt_of_le_of_lt h1 h2

/-- K5c: the Picard map `t ↦ heat ν t u₀ - duhamelOf ν t (nonlin ∘ u)` is continuous into `H^s` on `[0,T]` in the form of Core's `MildSolution.continuous`. -/
theorem K5c_phi_continuous (s ν T : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (h0 : InHs s u₀) (u : ℝ → Field)
    (hin : ∀ t ∈ Icc (0 : ℝ) T, InHs s (u t))
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (u t' - u t) < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ →
      hsNormSq s ((heat ν t' u₀ - duhamelOf ν t' (Gf u)) - (heat ν t u₀ - duhamelOf ν t (Gf u))) < ε := by
  intro t ht ε hε
  obtain ⟨CD, hCD, hD⟩ := OpenObligations.Torus.Uniq.duhamel_general s ν hν
  obtain ⟨B, hB0, hGb⟩ := Gf_bound s hs T u hin hc
  have hDI : ∀ t ∈ Icc (0 : ℝ) T, InHs s (duhamelOf ν t (Gf u)) := fun t ht =>
    (hD (Gf u) T B (ht.1.trans ht.2) hB0 hGb t ht).1
  have hheat : ∀ t, 0 ≤ t → InHs s (heat ν t u₀) := fun t ht => (HeatCont.heat_contract s ν t hν ht u₀ h0).1
  obtain ⟨δ1, hδ1, h1⟩ := K5c_heat_continuous s ν T hν u₀ h0 t ht (ε / 4) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := K5c_duhamel_continuous s ν T hs hν u hin hc t ht (ε / 4) (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t' ht' hd => ?_⟩
  have hx := h1 t' ht' (lt_of_lt_of_le hd (min_le_left _ _))
  have hy := h2 t' ht' (lt_of_lt_of_le hd (min_le_right _ _))
  have hX : InHs s (heat ν t' u₀ - heat ν t u₀) := inHs_sub (hheat t' ht'.1) (hheat t ht.1)
  have hY : InHs s (duhamelOf ν t' (Gf u) - duhamelOf ν t (Gf u)) := inHs_sub (hDI t' ht') (hDI t ht)
  have e : (heat ν t' u₀ - duhamelOf ν t' (Gf u)) - (heat ν t u₀ - duhamelOf ν t (Gf u)) =
      (heat ν t' u₀ - heat ν t u₀) - (duhamelOf ν t' (Gf u) - duhamelOf ν t (Gf u)) := by abel
  rw [e]
  have hs2 := OpenObligations.Torus.Uniq.hsNormSq_sub_le hX hY
  linarith

#print axioms K5c_heat_continuous
#print axioms K5c_duhamel_continuous
#print axioms K5c_phi_continuous

end OpenObligations.Torus.K5c
