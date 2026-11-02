import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Restart

/-!
# Gluing of mild solutions (S499, Stream A): the converse of `mild_restart`.

If `u` is mild on `[0,a]` from `u₀` and `w` is mild on `[0,h]` from `u a`, then `glue a u w t = if t ≤ a then u t else w (t - a)` is mild on `[0,a+h]` from `u₀`.
Duhamel at `t > a`: `heat(t-a) (u a) = heat t u₀ - ∫_0^a E(t-τ) P N(u τ)`, the integral over `[0,a]` of the glued integrand is `heatMult(t-a)` times the one for `u`, and over `[a,t]` it shifts to the integral for `w` on `[0,t-a]`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity

namespace OpenObligations.Torus.Glue

noncomputable def glue (a : ℝ) (u w : ℝ → Field) : ℝ → Field := fun t => if t ≤ a then u t else w (t - a)

lemma glue_le {a t : ℝ} (u w : ℝ → Field) (h : t ≤ a) : glue a u w t = u t := by simp [glue, h]

lemma glue_gt {a t : ℝ} (u w : ℝ → Field) (h : a < t) : glue a u w t = w (t - a) := by simp [glue, not_le.2 h]

lemma glue_ge {a t : ℝ} (u w : ℝ → Field) (h0 : w 0 = u a) (h : a ≤ t) : glue a u w t = w (t - a) := by
  rcases h.eq_or_lt with heq | hlt
  · subst heq; simp [glue, h0]
  · exact glue_gt u w hlt

lemma ii_congr {f g : ℝ → Vec} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Icc a b, f x = g x) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab] at hf ⊢
  exact hf.congr_fun (fun x hx => h x ⟨hx.1.le, hx.2⟩) measurableSet_Ioc

theorem mild_glue (s ν a h : ℝ) (hs : 1 ≤ s) (u₀ : Field) (u w : ℝ → Field) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hu : MildSolution s ν a u₀ u) (hw : MildSolution s ν h (u a) w) :
    MildSolution s ν (a + h) u₀ (glue a u w) := by
  have hw0 : w 0 = u a := hw.initial
  refine ⟨?_, fun t ht => ?_, fun t ht ε hε => ?_, fun t ht k => ?_⟩
  · rw [glue_le u w ha]; exact hu.initial
  · by_cases hta : t ≤ a
    · rw [glue_le u w hta]; exact hu.inHs t ⟨ht.1, hta⟩
    · push_neg at hta
      rw [glue_gt u w hta]; exact hw.inHs (t - a) ⟨by linarith, by linarith [ht.2]⟩
  · rcases lt_trichotomy t a with hlt | heq | hgt
    · obtain ⟨δ, hδ, hc⟩ := hu.continuous t ⟨ht.1, hlt.le⟩ ε hε
      refine ⟨min δ (a - t), lt_min hδ (by linarith), fun t' ht' hd => ?_⟩
      have h1 : |t' - t| < δ := lt_of_lt_of_le hd (min_le_left _ _)
      have h2 : |t' - t| < a - t := lt_of_lt_of_le hd (min_le_right _ _)
      have h3 : t' < a := by have := (abs_lt.1 h2).2; linarith
      rw [glue_le u w h3.le, glue_le u w hlt.le]
      exact hc t' ⟨ht'.1, h3.le⟩ h1
    · subst heq
      obtain ⟨δ1, hδ1, hc1⟩ := hu.continuous t ⟨ht.1, le_rfl⟩ ε hε
      obtain ⟨δ2, hδ2, hc2⟩ := hw.continuous 0 ⟨le_rfl, hh⟩ ε hε
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t' ht' hd => ?_⟩
      have h1 : |t' - t| < δ1 := lt_of_lt_of_le hd (min_le_left _ _)
      have h2 : |t' - t| < δ2 := lt_of_lt_of_le hd (min_le_right _ _)
      by_cases hle : t' ≤ t
      · rw [glue_le u w hle, glue_le u w le_rfl]; exact hc1 t' ⟨ht'.1, hle⟩ h1
      · push_neg at hle
        rw [glue_gt u w hle, glue_le u w le_rfl, ← hw0]
        have := hc2 (t' - t) ⟨by linarith, by linarith [ht'.2]⟩ (by rw [sub_zero, abs_of_pos (by linarith)]; rwa [abs_of_pos (by linarith)] at h2)
        simpa using this
    · obtain ⟨δ, hδ, hc⟩ := hw.continuous (t - a) ⟨by linarith, by linarith [ht.2]⟩ ε hε
      refine ⟨min δ (t - a), lt_min hδ (by linarith), fun t' ht' hd => ?_⟩
      have h1 : |t' - t| < δ := lt_of_lt_of_le hd (min_le_left _ _)
      have h2 : |t' - t| < t - a := lt_of_lt_of_le hd (min_le_right _ _)
      have h3 : a < t' := by have := (abs_lt.1 h2).1; linarith
      rw [glue_gt u w h3, glue_gt u w hgt]
      exact hc (t' - a) ⟨by linarith, by linarith [ht'.2]⟩ (by rw [show t' - a - (t - a) = t' - t by ring]; exact h1)
  · by_cases hta : t ≤ a
    · rw [glue_le u w hta, hu.duhamel t ⟨ht.1, hta⟩ k]
      congr 1
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      rw [Set.uIcc_of_le ht.1] at hτ
      simp only [glue_le u w (hτ.2.trans hta)]
    · push_neg at hta
      have htw : t - a ∈ Icc (0 : ℝ) h := ⟨by linarith, by linarith [ht.2]⟩
      have e1 := hw.duhamel (t - a) htw k
      have e2 := hu.duhamel a ⟨ha, le_rfl⟩ k
      have iu := mild_duhamel_integrable s ν a hs u₀ u hu a ⟨ha, le_rfl⟩ k
      have iw := mild_duhamel_integrable s ν h hs (u a) w hw (t - a) htw k
      let Fu : ℝ → Vec := fun τ => (fun x => (heatMult ν (a - τ) k : ℂ) * (lerayField (nonlin (u τ))) k x : Vec)
      let Fw : ℝ → Vec := fun τ => (fun x => (heatMult ν (t - a - τ) k : ℂ) * (lerayField (nonlin (w τ))) k x : Vec)
      let Fv : ℝ → Vec := fun τ => (fun x => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (glue a u w τ))) k x : Vec)
      have hmul : ∀ τ : ℝ, heatMult ν (t - τ) k = heatMult ν (t - a) k * heatMult ν (a - τ) k := by
        intro τ; rw [OpenObligations.Torus.Restart.heatMult_add]; congr 1; ring
      have hAeq : ∀ τ ∈ Icc (0 : ℝ) a, Fv τ = ((heatMult ν (t - a) k : ℂ)) • Fu τ := by
        intro τ hτ
        funext x
        simp only [Fv, Fu, Pi.smul_apply, smul_eq_mul, glue_le u w hτ.2, hmul τ]
        push_cast; ring
      have iA : IntervalIntegrable Fv volume 0 a :=
        ii_congr ha (iu.smul ((heatMult ν (t - a) k : ℂ))) (fun τ hτ => (hAeq τ hτ).symm)
      have hBeq : ∀ x ∈ Icc (0 : ℝ) (t - a), Fv (a + x) = Fw x := by
        intro x hx
        funext y
        simp only [Fv, Fw]
        rw [glue_ge u w hw0 (by linarith [hx.1]), show a + x - a = x by ring, show t - (a + x) = t - a - x by ring]
      have iBsh : IntervalIntegrable (fun x => Fv (a + x)) volume 0 (t - a) :=
        ii_congr (by linarith) iw (fun x hx => (hBeq x hx).symm)
      have iB : IntervalIntegrable Fv volume a t := by
        convert iBsh.comp_add_left (-a) using 1 <;> first | (funext x; simp) | ring
      have hsplit : ∫ τ in (0 : ℝ)..t, Fv τ = (∫ τ in (0 : ℝ)..a, Fv τ) + ∫ τ in a..t, Fv τ :=
        (intervalIntegral.integral_add_adjacent_intervals iA iB).symm
      have hA : ∫ τ in (0 : ℝ)..a, Fv τ = ((heatMult ν (t - a) k : ℂ)) • ∫ τ in (0 : ℝ)..a, Fu τ := by
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr (fun τ hτ => by rw [Set.uIcc_of_le ha] at hτ; exact hAeq τ hτ)
      have hB : ∫ τ in a..t, Fv τ = ∫ τ in (0 : ℝ)..(t - a), Fw τ := by
        have e : ∫ x in (0 : ℝ)..(t - a), Fv (a + x) = ∫ x in a..t, Fv x := by
          have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t - a) Fv a
          simpa using this
        rw [← e]
        exact intervalIntegral.integral_congr (fun x hx => by rw [Set.uIcc_of_le (by linarith)] at hx; exact hBeq x hx)
      have hc : ((heatMult ν t k : ℝ) : ℂ) = ((heatMult ν (t - a) k : ℝ) : ℂ) * ((heatMult ν a k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, OpenObligations.Torus.Restart.heatMult_add, sub_add_cancel]
      rw [glue_gt u w hta]
      show w (t - a) k = (fun x => ((heatMult ν t k : ℝ) : ℂ) * u₀ k x) - ∫ τ in (0 : ℝ)..t, Fv τ
      rw [hsplit, hA, hB, e1, e2]
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc]; ring

#print axioms mild_glue

end OpenObligations.Torus.Glue
