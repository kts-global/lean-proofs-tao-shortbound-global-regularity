import E37P9_Forms_v1
import E37P10_Fail_v3
import E37P11_Core_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P11

noncomputable section

open E37P8 E37P9 E37P10

theorem mild_restrict' {s ν T T' : ℝ} (hT' : T' ≤ T) {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution s ν T u₀ u) : MildSolution s ν T' u₀ u := by
  have sub : ∀ t : ℝ, t ∈ Icc (0 : ℝ) T' → t ∈ Icc (0 : ℝ) T := fun t ht => ⟨ht.1, ht.2.trans hT'⟩
  exact
    { initial := hu.initial
      inHs := fun t ht => hu.inHs t (sub t ht)
      continuous := fun t ht ε hε => by
        obtain ⟨δ, hδ, h⟩ := hu.continuous t (sub t ht) ε hε
        exact ⟨δ, hδ, fun t' ht' hlt => h t' (sub t' ht') hlt⟩
      duhamel := fun t ht k => hu.duhamel t (sub t ht) k }

theorem balance_at {T : ℝ} {w₀ : Field} {w : ℝ → Field} (hw : MildSolution 2 1 T w₀ w)
    (hd : DivFree w₀) (hr : IsRealField w₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => stretching (w s) - lapSq (w s)) volume 0 t ∧
    gradSq (w t) = gradSq w₀ + 2 * ∫ s in (0 : ℝ)..t, (stretching (w s) - lapSq (w s)) := by
  have hwt : MildSolution 2 1 t w₀ w := mild_restrict' ht.2 hw
  obtain ⟨hl, hS, hbal⟩ := gradient_balance ht.1 one_pos hwt hd hr
  have hint : (∫ s in (0 : ℝ)..t, (stretching (w s) - lapSq (w s))) =
      (∫ s in (0 : ℝ)..t, stretching (w s)) - ∫ s in (0 : ℝ)..t, lapSq (w s) :=
    intervalIntegral.integral_sub hS hl
  exact ⟨hS.sub hl, by rw [hint]; linarith⟩

theorem D_intervalIntegrable {T : ℝ} {w₀ : Field} {w : ℝ → Field} (hw : MildSolution 2 1 T w₀ w)
    (hd : DivFree w₀) (hr : IsRealField w₀) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => stretching (w s) - lapSq (w s)) volume 0 T :=
  (balance_at hw hd hr ⟨hT, le_rfl⟩).1

theorem gradSq_increment {T : ℝ} {w₀ : Field} {w : ℝ → Field} (hw : MildSolution 2 1 T w₀ w)
    (hd : DivFree w₀) (hr : IsRealField w₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    gradSq (w b) - gradSq (w a) = 2 * ∫ s in a..b, (stretching (w s) - lapSq (w s)) := by
  have hbI : b ∈ Icc (0 : ℝ) T := ⟨ha.trans hab, hbT⟩
  have haI : a ∈ Icc (0 : ℝ) T := ⟨ha, hab.trans hbT⟩
  obtain ⟨hIb, hb⟩ := balance_at hw hd hr hbI
  obtain ⟨hIa, hA⟩ := balance_at hw hd hr haI
  have hsub : (∫ s in (0 : ℝ)..b, (stretching (w s) - lapSq (w s))) -
      (∫ s in (0 : ℝ)..a, (stretching (w s) - lapSq (w s))) =
      ∫ s in a..b, (stretching (w s) - lapSq (w s)) :=
    intervalIntegral.integral_interval_sub_left hIb hIa
  rw [← hsub]
  linarith

theorem gradSq_partition_le {T : ℝ} {w₀ : Field} {w : ℝ → Field} (hw : MildSolution 2 1 T w₀ w)
    (hd : DivFree w₀) (hr : IsRealField w₀) (hT : 0 ≤ T) {n : ℕ} {t : ℕ → ℝ} (ht : Monotone t)
    (h0 : 0 ≤ t 0) (hn : t n ≤ T) :
    ∑ i ∈ Finset.range n, |gradSq (w (t (i + 1))) - gradSq (w (t i))|
      ≤ 2 * ∫ s in (0 : ℝ)..T, |stretching (w s) - lapSq (w s)| :=
  partition_le_of_increment (G := fun s => gradSq (w s))
    (D := fun s => stretching (w s) - lapSq (w s)) hT (D_intervalIntegrable hw hd hr hT)
    (fun a b ha hab hbT => gradSq_increment hw hd hr ha hab hbT) ht h0 hn

theorem gradSq_partition_le_four_P {T : ℝ} {w₀ : Field} {w : ℝ → Field}
    (hw : MildSolution 2 1 T w₀ w) (hd : DivFree w₀) (hr : IsRealField w₀) (hT : 0 ≤ T)
    {n : ℕ} {t : ℕ → ℝ} (ht : Monotone t) (h0 : 0 ≤ t 0) (hn : t n ≤ T) :
    ∑ i ∈ Finset.range n, |gradSq (w (t (i + 1))) - gradSq (w (t i))|
      ≤ 4 * (∫ s in (0 : ℝ)..T, max (stretching (w s) - lapSq (w s)) 0) + gradSq w₀ - gradSq (w T) := by
  have h := partition_le_four_P (G := fun s => gradSq (w s))
    (D := fun s => stretching (w s) - lapSq (w s)) hT (D_intervalIntegrable hw hd hr hT)
    (fun a b ha hab hbT => gradSq_increment hw hd hr ha hab hbT) ht h0 hn
  beta_reduce at h
  rw [hw.initial] at h
  exact h

theorem gradSq_occupation_le {T K R : ℝ} {w₀ : Field} {w : ℝ → Field}
    (hw : MildSolution 2 1 T w₀ w) (hd : DivFree w₀) (hr : IsRealField w₀)
    (hT : 0 ≤ T) (hK : 0 < K) (hbud : (∫ t in (0 : ℝ)..T, gradSq (w t)) ≤ R ^ 2 / 2) :
    (volume.restrict (Icc (0 : ℝ) T)).real {t | K ≤ gradSq (w t)} ≤ R ^ 2 / (2 * K) := by
  obtain ⟨hGi, hen⟩ := energy_identity hT one_pos hw hd hr
  have h := highset_measure_le (G := fun t => gradSq (w t)) (T := T) (K := K) hT
    (fun t _ => gradSq_nn' (w t)) hGi
  beta_reduce at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith

def FailStruct : Prop :=
  ∃ R : ℝ, ∀ L : ℝ, ∃ w₀ : Field, SBAdm w₀ ∧ w₀ 0 = 0 ∧ hsNorm 1 w₀ ≤ R ∧ ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
    ∃ w : ℝ → Field, MildSolution 2 1 T w₀ w ∧ gradSq w₀ ≤ 4 * π ^ 2 * R ^ 2 ∧
      (∫ t in (0 : ℝ)..T, gradSq (w t)) ≤ R ^ 2 / 2 ∧
      L < gradSq (w T) ∧ L < ∫ t in (0 : ℝ)..T, (stretching (w t) - lapSq (w t))

theorem failStruct_imp_not_shortBound (h : FailStruct) : ¬ OpenObligations.Torus.Tao.ShortBound := by
  intro hSB
  obtain ⟨R, hR⟩ := h
  obtain ⟨B, hB⟩ := (shortBound_iff_gains_bdd.1 hSB) R
  have hB' : ∀ g ∈ gainsMZ R, g ≤ B := fun g hg => hB hg
  obtain ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, hG0b, hIGb, hGT, hexc⟩ :=
    hR ((B + R ^ 2 + 1) * (4 * π ^ 2) / 2)
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT0.le, le_rfl⟩
  obtain ⟨hl, hS, hbal⟩ := gradient_balance hT0.le one_pos hw hd hr
  obtain ⟨hGi, hen⟩ := energy_identity hT0.le one_pos hw hd hr
  have hwT1 : InHs 1 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have hwT0 : InHs 0 (w T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hw.inHs T hTT)
  have e1 := (h1_split hwT1 hwT0).2
  have e0 := (h1_split (hs 1) (hs 0)).2
  have hp : 0 < 4 * π ^ 2 := by positivity
  have hint : (∫ t in (0 : ℝ)..T, (stretching (w t) - lapSq (w t))) =
      (∫ t in (0 : ℝ)..T, stretching (w t)) - ∫ t in (0 : ℝ)..T, lapSq (w t) :=
    intervalIntegral.integral_sub hS hl
  have hEa : hsNormSq 0 (w T) + 2 * (∫ t in (0 : ℝ)..T, gradSq (w t)) = hsNormSq 0 w₀ := by linarith
  have hBa : gradSq (w T) + 2 * (∫ t in (0 : ℝ)..T, lapSq (w t)) =
      gradSq w₀ + 2 * (∫ t in (0 : ℝ)..T, stretching (w t)) := by linarith
  have hgain : hsNormSq 1 (w T) - hsNormSq 1 w₀ ≤ B :=
    hB' _ ⟨w₀, ⟨hs, hd, hr⟩, hz, hn, T, hT0, hT1, w, hw, rfl⟩
  rw [e1, e0] at hgain
  rw [hint] at hexc
  exact conv_alg hp hEa hBa hIGb hgain hexc

theorem not_shortBound_iff_failStruct : ¬ OpenObligations.Torus.Tao.ShortBound ↔ FailStruct :=
  ⟨E37P10.failure_structure, failStruct_imp_not_shortBound⟩

end

end E37P11

#print axioms E37P11.mild_restrict'
#print axioms E37P11.balance_at
#print axioms E37P11.gradSq_increment
#print axioms E37P11.gradSq_partition_le
#print axioms E37P11.gradSq_partition_le_four_P
#print axioms E37P11.gradSq_occupation_le
#print axioms E37P11.failStruct_imp_not_shortBound
#print axioms E37P11.not_shortBound_iff_failStruct
