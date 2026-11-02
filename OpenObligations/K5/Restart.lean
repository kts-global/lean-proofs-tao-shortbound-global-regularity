import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Uniq

/-!
# Semigroup restart and Core's `K5_uniqueness` (S497, Stream A).

`mild_restart`: if `u` is a mild solution on `[0,T]` from `u₀` and `0 ≤ a ≤ T`, then `t ↦ u (a + t)` is a mild solution on `[0,T-a]` from `u a`.
(Uses `heatMult ν t * heatMult ν s = heatMult ν (t + s)`, the splitting `∫_0^{a+t} = ∫_0^a + ∫_a^{a+t}`, the shift `∫_a^{a+t} f = ∫_0^t f(a+·)`, and the integrability of the Duhamel integrand from the S492 fidelity theorem.)
`K5_uniqueness`: Core's statement, by FIXED-LENGTH induction on steps of length `δ` (`short_time_uniqueness` with `M` the larger sup norm of the two solutions on `[0,T]`): no Gronwall lemma, no supremum over an agreement set.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity

namespace OpenObligations.Torus.Restart

lemma heatMult_add (ν a b : ℝ) (k : Mode) : heatMult ν a k * heatMult ν b k = heatMult ν (a + b) k := by
  unfold heatMult; rw [← Real.exp_add]; congr 1; ring

lemma mild_mono {s ν T T' : ℝ} {u₀ : Field} {u : ℝ → Field} (h : MildSolution s ν T u₀ u) (hT : T' ≤ T) :
    MildSolution s ν T' u₀ u := by
  refine ⟨h.initial, fun t ht => h.inHs t ⟨ht.1, ht.2.trans hT⟩, fun t ht ε hε => ?_, fun t ht k => h.duhamel t ⟨ht.1, ht.2.trans hT⟩ k⟩
  obtain ⟨δ, hδ, hc⟩ := h.continuous t ⟨ht.1, ht.2.trans hT⟩ ε hε
  exact ⟨δ, hδ, fun t' ht' hd => hc t' ⟨ht'.1, ht'.2.trans hT⟩ hd⟩

theorem mild_restart (s ν T : ℝ) (hs : 1 ≤ s) (u₀ : Field) (u : ℝ → Field) (h : MildSolution s ν T u₀ u)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) T) :
    MildSolution s ν (T - a) (u a) (fun t => u (a + t)) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro t ht
    exact h.inHs (a + t) ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩
  · intro t ht ε hε
    obtain ⟨δ, hδ, hc⟩ := h.continuous (a + t) ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩ ε hε
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have := hc (a + t') ⟨by linarith [ht'.1, ha.1], by linarith [ht'.2]⟩ (by simpa using hd)
    simpa using this
  · intro t ht k
    have hat : a + t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩
    have e1 := h.duhamel (a + t) hat k
    have e2 := h.duhamel a ha k
    have iat := mild_duhamel_integrable s ν T hs u₀ u h (a + t) hat k
    let F : ℝ → Vec := fun τ => (fun x => (heatMult ν (a + t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k x : Vec)
    have iA : IntervalIntegrable F volume 0 a :=
      iat.mono_set (by rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hat.1]; exact Icc_subset_Icc le_rfl (by linarith [ht.1]))
    have iB : IntervalIntegrable F volume a (a + t) :=
      iat.mono_set (by rw [Set.uIcc_of_le (by linarith [ht.1] : a ≤ a + t), Set.uIcc_of_le hat.1]; exact Icc_subset_Icc ha.1 le_rfl)
    have hsplit : ∫ τ in (0 : ℝ)..(a + t), F τ = (∫ τ in (0 : ℝ)..a, F τ) + ∫ τ in a..(a + t), F τ :=
      (intervalIntegral.integral_add_adjacent_intervals iA iB).symm
    have hshift : ∫ τ in a..(a + t), F τ = ∫ τ in (0 : ℝ)..t, F (a + τ) := by
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) F a
      simpa using this.symm
    have hFa : ∫ τ in (0 : ℝ)..a, F τ = (heatMult ν t k : ℂ) • ∫ τ in (0 : ℝ)..a,
        ((fun x => (heatMult ν (a - τ) k : ℂ) * (lerayField (nonlin (u τ))) k x : Vec)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      funext x
      simp only [F, Pi.smul_apply, smul_eq_mul]
      have : (heatMult ν (a + t - τ) k : ℂ) = (heatMult ν t k : ℂ) * (heatMult ν (a - τ) k : ℂ) := by
        rw [← Complex.ofReal_mul, heatMult_add]; congr 2; ring
      rw [this]; ring
    have hFt : ∫ τ in (0 : ℝ)..t, F (a + τ) = ∫ τ in (0 : ℝ)..t,
        ((fun x => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u (a + τ)))) k x : Vec)) := by
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      simp only [F]
      have : a + t - (a + τ) = t - τ := by ring
      rw [this]
    show u (a + t) k = (fun x => (heatMult ν t k : ℂ) * u a k x) - ∫ τ in (0 : ℝ)..t,
        ((fun x => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u (a + τ)))) k x : Vec))
    rw [← hFt, e1, hsplit, hshift, hFa]
    rw [e2]
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : (heatMult ν (a + t) k : ℂ) = (heatMult ν t k : ℂ) * (heatMult ν a k : ℂ) := by
      rw [← Complex.ofReal_mul, heatMult_add, add_comm]
    rw [hc]; ring

lemma small_delta (K M ν : ℝ) (hK : 0 < K) (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) δ, K * (x + Real.sqrt (x / ν)) * M ≤ 1 / 2 := by
  have hc : ContinuousAt (fun x : ℝ => K * (x + Real.sqrt (x / ν)) * M) 0 := by fun_prop
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc (1 / 4) (by norm_num)
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  have hd : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]
  have h1 : |K * (x + Real.sqrt (x / ν)) * M| < 1 / 4 := by simpa [Real.dist_eq] using h hd
  have h0 : K * (x + Real.sqrt (x / ν)) * M ≤ |K * (x + Real.sqrt (x / ν)) * M| := le_abs_self _
  linarith

/-- Core's `K5_uniqueness`, by fixed-length induction. -/
theorem K5_uniqueness (s ν T : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (u v : ℝ → Field)
    (hu : MildSolution s ν T u₀ u) (hv : MildSolution s ν T u₀ v) : ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨K, hK, hshort⟩ := Uniq.short_time_uniqueness s ν hs hν
  by_cases hT : T < 0
  · intro t ht; exact absurd ht.2 (by linarith [ht.1])
  push_neg at hT
  obtain ⟨Mu, hMu0, hMu⟩ := Uniq.bounded_on_Icc s T u hu.inHs hu.continuous
  obtain ⟨Mv, hMv0, hMv⟩ := Uniq.bounded_on_Icc s T v hv.inHs hv.continuous
  set M := max Mu Mv with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left hMu0
  have hbd : ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (u t) ≤ M ^ 2 ∧ hsNormSq s (v t) ≤ M ^ 2 := fun t ht =>
    ⟨(hMu t ht).trans (pow_le_pow_left₀ hMu0 (le_max_left _ _) 2), (hMv t ht).trans (pow_le_pow_left₀ hMv0 (le_max_right _ _) 2)⟩
  obtain ⟨δ, hδ, hδK⟩ := small_delta K M ν hK hM0 hν
  have key : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, t ≤ n * δ → u t = v t := by
    intro n
    induction n with
    | zero =>
      intro t ht h0
      have : t = 0 := le_antisymm (by simpa using h0) ht.1
      subst this; rw [hu.initial, hv.initial]
    | succ n ih =>
      intro t ht hle
      by_cases htn : t ≤ n * δ
      · exact ih t ht htn
      · push_neg at htn
        have haT : (n : ℝ) * δ ∈ Icc (0 : ℝ) T := ⟨by positivity, by linarith [ht.2]⟩
        have hua : u ((n : ℝ) * δ) = v ((n : ℝ) * δ) := ih _ haT le_rfl
        have hru := mild_restart s ν T hs1 u₀ u hu _ haT
        have hrv := mild_restart s ν T hs1 u₀ v hv _ haT
        rw [hua] at hru
        have hT' : t - (n : ℝ) * δ ≤ T - (n : ℝ) * δ := by linarith [ht.2]
        have hru' := mild_mono hru hT'
        have hrv' := mild_mono hrv hT'
        have hdiff : t - (n : ℝ) * δ ≤ δ := by push_cast at hle; linarith
        have hpos : 0 ≤ t - (n : ℝ) * δ := by linarith
        have h2 := hshort (t - (n : ℝ) * δ) M (v ((n : ℝ) * δ)) (fun x => u ((n : ℝ) * δ + x)) (fun x => v ((n : ℝ) * δ + x)) hpos hM0 hru' hrv'
          (fun x hx => hbd _ ⟨by linarith [hx.1, haT.1], by linarith [hx.2, ht.2]⟩)
          (hδK _ ⟨hpos, hdiff⟩) (t - (n : ℝ) * δ) ⟨hpos, le_rfl⟩
        simpa using h2
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  intro t ht
  refine key n t ht ?_
  have := mul_le_mul_of_nonneg_right hn hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at this
  linarith [ht.2]

#print axioms mild_restart
#print axioms K5_uniqueness

end OpenObligations.Torus.Restart
