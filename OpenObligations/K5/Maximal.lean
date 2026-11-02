import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Restart
import OpenObligations.K5.Local

/-!
# Core's `K5_maximal_exists` (S498, Stream A).

`T* = sup {T ≥ 0 | a mild solution exists on [0,T]}` (in `ENNReal`), and `u t` is the value at `t` of any mild solution defined on an interval containing `t`:
well defined by `Restart.K5_uniqueness` (restriction to the common interval by `Restart.mild_mono`).
Positivity is `Local.K5_local_existence`; `mild` is the agreement of `u` with a solution on a longer interval (`mild_congr`); `maximal` is the supremum itself.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus

namespace OpenObligations.Torus.Maximal

/-- A path that agrees with a mild solution on `[0,T]` is itself a mild solution on `[0,T]`. -/
lemma mild_congr {s ν T : ℝ} {u₀ : Field} {v u : ℝ → Field} (hv : MildSolution s ν T u₀ v)
    (hT : 0 ≤ T) (h : ∀ t ∈ Icc (0 : ℝ) T, u t = v t) : MildSolution s ν T u₀ u := by
  refine ⟨?_, fun t ht => ?_, fun t ht ε hε => ?_, fun t ht k => ?_⟩
  · rw [h 0 ⟨le_rfl, hT⟩]; exact hv.initial
  · rw [h t ht]; exact hv.inHs t ht
  · obtain ⟨δ, hδ, hc⟩ := hv.continuous t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    rw [h t' ht', h t ht]; exact hc t' ht' hd
  · have e := hv.duhamel t ht k
    rw [h t ht, e]
    congr 1
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    have hτ' : τ ∈ Icc (0 : ℝ) T := by
      rw [Set.uIcc_of_le ht.1] at hτ; exact ⟨hτ.1, hτ.2.trans ht.2⟩
    simp only [h τ hτ']

theorem K5_maximal_exists (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (h : InHs s u₀) (hd : DivFree u₀) :
    ∃ (Tstar : ENNReal) (u : ℝ → Field), IsMaximalMild s ν u₀ Tstar u := by
  classical
  obtain ⟨τ, hτ0, hτ⟩ := Local.K5_local_existence s ν hs hν
  obtain ⟨u1, hu1⟩ := hτ u₀ h hd
  let S : Set ℝ := {T | 0 ≤ T ∧ ∃ v, MildSolution s ν T u₀ v}
  have hSτ : τ (hsNorm s u₀) ∈ S := ⟨(hτ0 _).le, u1, hu1⟩
  have agree : ∀ (T₁ T₂ : ℝ) (v w : ℝ → Field), MildSolution s ν T₁ u₀ v → MildSolution s ν T₂ u₀ w →
      ∀ t : ℝ, 0 ≤ t → t ≤ T₁ → t ≤ T₂ → v t = w t := by
    intro T₁ T₂ v w hv hw t ht h1 h2
    exact Restart.K5_uniqueness s ν t hs hν u₀ v w (Restart.mild_mono hv h1) (Restart.mild_mono hw h2) t ⟨ht, le_rfl⟩
  have hex : ∀ t : ℝ, (∃ T, T ∈ S ∧ t ≤ T) → ∃ v : ℝ → Field, ∃ T, MildSolution s ν T u₀ v ∧ t ≤ T := by
    rintro t ⟨T, hT, htT⟩
    obtain ⟨v, hv⟩ := hT.2
    exact ⟨v, T, hv, htT⟩
  let u : ℝ → Field := fun t =>
    if hh : ∃ T, T ∈ S ∧ t ≤ T then (Classical.choose (hex t hh)) t else 0
  have hu_eq : ∀ (T : ℝ) (v : ℝ → Field), MildSolution s ν T u₀ v → ∀ t : ℝ, 0 ≤ t → t ≤ T → u t = v t := by
    intro T v hv t ht htT
    have hh : ∃ T', T' ∈ S ∧ t ≤ T' := ⟨T, ⟨ht.trans htT, v, hv⟩, htT⟩
    simp only [u, dif_pos hh]
    obtain ⟨T2, hw, htT2⟩ := Classical.choose_spec (hex t hh)
    exact agree T2 T (Classical.choose (hex t hh)) v hw hv t ht htT2 htT
  refine ⟨sSup ((fun T : ℝ => ENNReal.ofReal T) '' S), u, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (hτ0 _)) (le_sSup ⟨_, hSτ, rfl⟩)
  · intro T hT hlt
    obtain ⟨b, ⟨T₁, hT₁, rfl⟩, hb⟩ := lt_sSup_iff.1 hlt
    have hTT₁ : T < T₁ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT).1 hb
    obtain ⟨v, hv⟩ := hT₁.2
    exact mild_congr (Restart.mild_mono hv hTT₁.le) hT (fun t ht => hu_eq T₁ v hv t ht.1 (ht.2.trans hTT₁.le))
  · rintro T' v hlt ⟨hv, -⟩
    have hT'pos : 0 < T' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hlt)
    have : ENNReal.ofReal T' ≤ sSup ((fun T : ℝ => ENNReal.ofReal T) '' S) :=
      le_sSup ⟨T', ⟨hT'pos.le, v, hv⟩, rfl⟩
    exact absurd hlt (not_lt.2 this)

#print axioms K5_maximal_exists

end OpenObligations.Torus.Maximal
