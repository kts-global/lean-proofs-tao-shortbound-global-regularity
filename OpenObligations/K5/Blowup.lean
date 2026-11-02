import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Restart
import OpenObligations.K5.Tau
import OpenObligations.K5.Glue

/-!
# Core's `K7_blowup_alternative` (S499, Stream A).

If `Tstar < ⊤` then `hsNormSq s (u t) → ∞` as `t ↑ Tstar`. Proof by contradiction: if not, there is a bound `b` and times `t < Tstar` arbitrarily close to `Tstar` with `hsNormSq s (u t) < b`.
Take `t` within the UNIFORM existence time `τ r` of `Tstar` (`r = √(max b 0)`); `uniform_local_existence` gives a mild solution `w` from `u t` on `[0, τ r]`; `mild_glue` extends `u` to `[0, t + τ r]`, which exceeds `Tstar`;
the glued path agrees with `u` below `Tstar` by `K5_uniqueness`; this contradicts the `maximal` clause of `IsMaximalMild`. The divergence-free hypothesis is not used.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity

namespace OpenObligations.Torus.Blowup

theorem K7_blowup_alternative (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (h : InHs s u₀)
    (hd : DivFree u₀) (Tstar : ENNReal) (u : ℝ → Field) (hmax : IsMaximalMild s ν u₀ Tstar u)
    (hfin : Tstar ≠ ⊤) :
    Filter.Tendsto (fun t => hsNormSq s (u t)) (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) Filter.atTop := by
  have hs1 : 1 ≤ s := by linarith
  have hTpos : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' hfin
  have hTe : ENNReal.ofReal Tstar.toReal = Tstar := ENNReal.ofReal_toReal hfin
  by_contra hcon
  rw [Filter.tendsto_atTop] at hcon
  push_neg at hcon
  obtain ⟨b, hb⟩ := hcon
  obtain ⟨τ, hτ0, -, hτex⟩ := Tau.uniform_local_existence s ν hs hν
  set r : ℝ := Real.sqrt (max b 0) with hr
  have hrnn : 0 ≤ r := Real.sqrt_nonneg _
  have hmem : Ioo (max 0 (Tstar.toReal - τ r)) Tstar.toReal ∈ nhdsWithin Tstar.toReal (Iio Tstar.toReal) :=
    Ioo_mem_nhdsLT (max_lt hTpos (by linarith [hτ0 r]))
  obtain ⟨t, ht1, ht2⟩ := (Filter.Frequently.and_eventually hb (Filter.eventually_of_mem hmem (fun x hx => hx))).exists
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht2.1.le
  have htT : t < Tstar.toReal := ht2.2
  have htτ : Tstar.toReal - τ r < t := (le_max_right _ _).trans_lt ht2.1
  have hlt : ENNReal.ofReal t < Tstar := by
    rw [← hTe]; exact (ENNReal.ofReal_lt_ofReal_iff hTpos).2 htT
  have hu_t := hmax.mild t ht0 hlt
  have hnorm : hsNorm s (u t) ≤ r := by
    unfold hsNorm
    exact Real.sqrt_le_sqrt (by have := le_max_left b 0; linarith)
  obtain ⟨w, hw⟩ := hτex (u t) (hu_t.inHs t ⟨ht0, le_rfl⟩) r hnorm
  have hglue := Glue.mild_glue s ν t (τ r) hs1 u₀ u w ht0 (hτ0 r).le hu_t hw
  have hex : Tstar < ENNReal.ofReal (t + τ r) := by
    rw [← hTe]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hτ0 r])).2 (by linarith)
  refine hmax.maximal (t + τ r) (Glue.glue t u w) hex ⟨hglue, fun t' ht' hlt' => ?_⟩
  have ht'T : t' < Tstar.toReal := by
    rw [← hTe] at hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hTpos).1 hlt'
  by_cases hle : t' ≤ t
  · exact Glue.glue_le u w hle
  · push_neg at hle
    have hg' := Restart.mild_mono hglue (show t' ≤ t + τ r by linarith)
    have hu' := Restart.mild_mono (hmax.mild t' ht' hlt') le_rfl
    exact Restart.K5_uniqueness s ν t' hs hν u₀ _ u hg' hu' t' ⟨ht', le_rfl⟩

#print axioms K7_blowup_alternative

end OpenObligations.Torus.Blowup
