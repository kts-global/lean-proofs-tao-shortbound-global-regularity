import E37P26_Agmon_v2
import E37P8_Cont_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology InnerProductSpace

namespace Jacobs.Geometry.Agmon

noncomputable def wN (f : Field) : ℝ := total f * (stretching f ^ 2 / D f)

noncomputable def dN (f : Field) : ℝ := stretching f ^ 2 / lapSq f

lemma zero_of_total {f : Field} (h : InHs 2 f) (ht : total f = 0) : gradSq f = 0 ∧ lapSq f = 0 := by
  have z : ∀ k, modeE f k = 0 := by
    intro k
    have le := (summable_modeE h).le_tsum k (fun j _ => modeE_nn f j)
    have : total f = ∑' k, modeE f k := rfl
    exact le_antisymm (by linarith) (modeE_nn f k)
  constructor
  · unfold gradSq; simp [z]
  · unfold lapSq; simp [z]

theorem wN_le {f : Field} (c : Cls f) : wN f ≤ ‖fB f c.h2‖ ^ 2 := by
  unfold wN
  by_cases he : total f = 0
  · rw [he, zero_mul]; exact sq_nonneg _
  rcases eq_or_lt_of_le (D_nn c) with h | h
  · rw [← h, div_zero, mul_zero]; exact sq_nonneg _
  have v := field_residual_variance c he
  have W := mul_nonneg h.le (sq_nonneg ‖Wf f c‖)
  rw [mul_div_assoc', div_le_iff₀ h]
  nlinarith

theorem wN_eq {f : Field} (c : Cls f) (he : total f ≠ 0) (hD : D f ≠ 0) :
    wN f = ‖fB f c.h2‖ ^ 2 - ‖Wf f c‖ ^ 2 := by
  have v := field_residual_variance c he
  unfold wN
  field_simp
  linarith

theorem dN_le {f : Field} (c : Cls f) : dN f ≤ ‖fB f c.h2‖ ^ 2 := by
  unfold dN
  have H0 : 0 ≤ lapSq f := by rw [← norm_fW f c.h2]; exact sq_nonneg _
  rcases eq_or_lt_of_le H0 with h | h
  · rw [← h, div_zero]; exact sq_nonneg _
  rw [div_le_iff₀ h, mul_comm]
  exact stretch_sq_le_H c

theorem fB_le_common {f : Field} (c : Cls f) : ‖fB f c.h2‖ ^ 2 ≤ (gradSq f ^ 3 + lapSq f) / (4 * π) := by
  have G0 := gradSq_nn f
  have H0 : 0 ≤ lapSq f := by rw [← norm_fW f c.h2]; exact sq_nonneg _
  have am : gradSq f * Real.sqrt (gradSq f * lapSq f) ≤ (gradSq f ^ 3 + lapSq f) / 2 := by
    have s : (gradSq f * Real.sqrt (gradSq f * lapSq f)) ^ 2 ≤ ((gradSq f ^ 3 + lapSq f) / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg G0 H0)]
      nlinarith [sq_nonneg (gradSq f ^ 3 - lapSq f)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq s (div_nonneg (add_nonneg (pow_nonneg G0 3) H0) (by norm_num)))
  refine (fB_sq_le c.h2 c.mean).trans ?_
  have := div_le_div_of_nonneg_right am (show (0:ℝ) ≤ 2 * π by positivity)
  refine this.trans (le_of_eq ?_)
  ring

noncomputable def Bnd (M e ν : ℝ) : ℝ :=
  (M ^ 2 * (e / (2 * ν)) + (M + 27 / (64 * π ^ 2 * ν ^ 3) * (M ^ 2 * (e / (2 * ν)))) / ν) / (4 * π)

lemma Bnd_nn {M e ν : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) (hν : 0 < ν) : 0 ≤ Bnd M e ν := by
  unfold Bnd
  positivity

lemma Bnd_mono {M M' e e' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M') (he : 0 ≤ e) (hee : e ≤ e') :
    Bnd M e 1 ≤ Bnd M' e' 1 := by
  unfold Bnd
  have hM' : 0 ≤ M' := hM.trans hMM
  have he' : 0 ≤ e' := he.trans hee
  gcongr

section Solution

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma vanishes_of_zero (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : total u₀ = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : total (u t) = 0 ∧ gradSq (u t) = 0 ∧ lapSq (u t) = 0 := by
  have e : total (u t) = 0 :=
    le_antisymm (h0 ▸ total_le hν hu hD ht) (total_nn _)
  exact ⟨e, zero_of_total (cls_along hν hu hD ht).h2 e⟩

lemma int_grad (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ∫ s in (0:ℝ)..T, gradSq (u s) ≤ total u₀ / (2 * ν) := by
  have h := energy_along hν hu hD (t := T) ⟨hT, le_rfl⟩
  have n := total_nn (u T)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma int_cube (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) :
    ∫ s in (0:ℝ)..T, gradSq (u s) ^ 3 ≤ M ^ 2 * (total u₀ / (2 * ν)) := by
  have GC := gradSq_cont hu
  have i1 : IntervalIntegrable (fun s => gradSq (u s) ^ 3) volume 0 T := (GC.pow 3).intervalIntegrable_of_Icc hT
  have i2 : IntervalIntegrable (fun s => M ^ 2 * gradSq (u s)) volume 0 T :=
    (GC.intervalIntegrable_of_Icc hT).const_mul _
  have le := intervalIntegral.integral_mono_on hT i1 i2 (fun s hs => by
    have g0 := gradSq_nn (u s)
    have m := pow_le_pow_left₀ g0 (hM s hs) 2
    calc gradSq (u s) ^ 3 = gradSq (u s) ^ 2 * gradSq (u s) := by ring
      _ ≤ M ^ 2 * gradSq (u s) := mul_le_mul_of_nonneg_right m g0)
  rw [intervalIntegral.integral_const_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left (int_grad hν hu hD hT) (sq_nonneg M))

theorem int_lap (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) :
    ∫ s in (0:ℝ)..T, lapSq (u s)
      ≤ (M + 27 / (64 * π ^ 2 * ν ^ 3) * (M ^ 2 * (total u₀ / (2 * ν)))) / ν := by
  obtain ⟨iH, iS, eq⟩ := gradient_balance hT hν hu hD.div hD.real
  have GC := gradSq_cont hu
  have i3 : IntervalIntegrable (fun s => gradSq (u s) ^ 3) volume 0 T := (GC.pow 3).intervalIntegrable_of_Icc hT
  have le := intervalIntegral.integral_mono_on hT (iS.const_mul 2)
    ((iH.const_mul ν).add (i3.const_mul (27 / (64 * π ^ 2 * ν ^ 3)))) (fun s hs => by
      have h := excess_le (cls_along hν hu hD hs) (half_pos hν)
      have p : π ≠ 0 := Real.pi_ne_zero
      have n := hν.ne'
      have e : 27 * gradSq (u s) ^ 3 / (1024 * π ^ 2 * (ν / 2) ^ 3)
          = 27 / (64 * π ^ 2 * ν ^ 3) * gradSq (u s) ^ 3 / 2 := by
        field_simp
        ring
      rw [e] at h
      linarith)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iH.const_mul _) (i3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at le
  have c := int_cube hν hu hD hT hM
  have K : 0 ≤ 27 / (64 * π ^ 2 * ν ^ 3) := by positivity
  have c' := mul_le_mul_of_nonneg_left c K
  have g0 := hM 0 ⟨le_rfl, hT⟩
  rw [hu.initial] at g0
  have gT := gradSq_nn (u T)
  rw [le_div_iff₀ hν]
  nlinarith

theorem int_below (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) (N : ℝ → ℝ) (iN : IntervalIntegrable N volume 0 T)
    (hN : ∀ s ∈ Icc (0:ℝ) T, N s ≤ (gradSq (u s) ^ 3 + lapSq (u s)) / (4 * π)) :
    ∫ s in (0:ℝ)..T, N s ≤ Bnd M (total u₀) ν := by
  obtain ⟨iH, _, _⟩ := gradient_balance hT hν hu hD.div hD.real
  have GC := gradSq_cont hu
  have i3 : IntervalIntegrable (fun s => gradSq (u s) ^ 3) volume 0 T := (GC.pow 3).intervalIntegrable_of_Icc hT
  have le := intervalIntegral.integral_mono_on hT iN ((i3.add iH).div_const (4 * π)) hN
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i3 iH] at le
  refine le.trans ?_
  unfold Bnd
  exact div_le_div_of_nonneg_right (add_le_add (int_cube hν hu hD hT hM) (int_lap hν hu hD hT hM))
    (by positivity)

lemma wN_integrable (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) : IntervalIntegrable (fun s => wN (u s)) volume 0 T :=
  (aligned_integrable hν hu hD h0 hT).continuousOn_mul (by
    rw [Set.uIcc_of_le hT]; exact total_cont hν hu hD hT)

lemma lap_pos (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 < lapSq (u t) := by
  have c := cls_along hν hu hD ht
  have e := energy_never_vanishes hν hu hD h0 t ht
  have a := total_le_grad c.h2 c.mean
  have b := grad_le_lap c.h2
  have G : 0 < gradSq (u t) := lt_of_lt_of_le (mul_pos (by positivity) e) a
  exact lt_of_lt_of_le (mul_pos (by positivity) G) b

lemma dN_integrable (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) : IntervalIntegrable (fun s => dN (u s)) volume 0 T :=
  (((stretching_continuous hν hu hD hT).pow 2).div (lapSq_cont hu)
    (fun s hs => (lap_pos hν hu hD h0 hs).ne')).intervalIntegrable_of_Icc hT

theorem grad_le_weighted (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) : gradSq (u T) ≤ gradSq u₀ + (1 / (2 * ν)) * ∫ s in (0:ℝ)..T, wN (u s) := by
  obtain ⟨iH, iS, eq⟩ := gradient_balance hT hν hu hD.div hD.real
  have iN := wN_integrable hν hu hD h0 hT
  have le := intervalIntegral.integral_mono_on hT ((iS.const_mul 2).sub (iH.const_mul (2 * ν)))
    (iN.const_mul (1 / (2 * ν))) (fun s hs => by
      have c := cls_along hν hu hD hs
      have es := energy_never_vanishes hν hu hD h0 s hs
      have h1 := scale_alg es hν (D_nn c) (field_single_shell c es.ne')
      have h2 := mul_le_mul_of_nonneg_left h1 es.le
      have e1 : total (u s) * (2 * (total (u s) * stretching (u s) - ν * D (u s)) / total (u s) ^ 2)
          = 2 * stretching (u s) - 2 * ν * lapSq (u s) + 2 * ν * (gradSq (u s) ^ 2 / total (u s)) := by
        have := es.ne'
        unfold D
        field_simp
        ring
      have e2 : total (u s) * (stretching (u s) ^ 2 / (2 * ν * D (u s))) = 1 / (2 * ν) * wN (u s) := by
        unfold wN
        ring
      rw [e1, e2] at h2
      have nn : 0 ≤ 2 * ν * (gradSq (u s) ^ 2 / total (u s)) :=
        mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) es.le)
      linarith)
  rw [intervalIntegral.integral_sub (iS.const_mul _) (iH.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at le
  linarith

theorem grad_le_direct (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) : gradSq (u T) ≤ gradSq u₀ + (1 / (2 * ν)) * ∫ s in (0:ℝ)..T, dN (u s) := by
  obtain ⟨iH, iS, eq⟩ := gradient_balance hT hν hu hD.div hD.real
  have iN := dN_integrable hν hu hD h0 hT
  have le := intervalIntegral.integral_mono_on hT ((iS.const_mul 2).sub (iH.const_mul (2 * ν)))
    (iN.const_mul (1 / (2 * ν))) (fun s hs => by
      have H := lap_pos hν hu hD h0 hs
      have e : 1 / (2 * ν) * dN (u s) = stretching (u s) ^ 2 / (2 * ν * lapSq (u s)) := by
        unfold dN
        ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (stretching (u s) - 2 * ν * lapSq (u s))])
  rw [intervalIntegral.integral_sub (iS.const_mul _) (iH.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at le
  linarith

theorem weighted_bounded (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) : ∫ s in (0:ℝ)..T, wN (u s) ≤ Bnd M (total u₀) ν := by
  have M0 : 0 ≤ M := (gradSq_nn _).trans (hM 0 ⟨le_rfl, hT⟩)
  rcases eq_or_lt_of_le (total_nn u₀) with h | h
  · have z : ∫ s in (0:ℝ)..T, wN (u s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      have v := (vanishes_of_zero hν hu hD h.symm hs).1
      show wN (u s) = 0
      unfold wN
      rw [v, zero_mul]
    rw [z]
    exact Bnd_nn M0 (total_nn _) hν
  refine int_below hν hu hD hT hM _ (wN_integrable hν hu hD h hT) (fun s hs => ?_)
  have c := cls_along hν hu hD hs
  exact (wN_le c).trans (fB_le_common c)

theorem direct_bounded (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) : ∫ s in (0:ℝ)..T, dN (u s) ≤ Bnd M (total u₀) ν := by
  have M0 : 0 ≤ M := (gradSq_nn _).trans (hM 0 ⟨le_rfl, hT⟩)
  rcases eq_or_lt_of_le (total_nn u₀) with h | h
  · have z : ∫ s in (0:ℝ)..T, dN (u s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      have v := (vanishes_of_zero hν hu hD h.symm hs).2.2
      show dN (u s) = 0
      unfold dN
      rw [v, div_zero]
    rw [z]
    exact Bnd_nn M0 (total_nn _) hν
  refine int_below hν hu hD hT hM _ (dN_integrable hν hu hD h hT) (fun s hs => ?_)
  have c := cls_along hν hu hD hs
  exact (dN_le c).trans (fB_le_common c)

end Solution

def BoundFor (N : Field → ℝ) : Prop :=
  ∃ Φ : ℝ → ℝ, Monotone Φ ∧ ∀ u₀ : Field, (∀ r : ℝ, InHs r u₀) → DivFree u₀ → IsRealField u₀ → u₀ 0 = 0 →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u →
      ∫ t in (0:ℝ)..T, N (u t) ≤ Φ (hsNorm 1 u₀)

lemma h1_eq {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) :
    hsNormSq 1 f = total f + gradSq f / (4 * π ^ 2) := by
  have h1 : InHs 1 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h
  have h' : InHs 0 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h
  rw [(h1_split h1 h').2, total_eq_hs0 h' h0]

lemma norm1_sq (f : Field) : hsNorm 1 f ^ 2 = hsNormSq 1 f := by
  unfold hsNorm
  rw [Real.sq_sqrt (OpenObligations.Torus.Fidelity.hsNormSq_nn 1 f)]

theorem shortBound_iff_boundFor (N : Field → ℝ)
    (up : ∀ (T : ℝ) (u₀ : Field) (u : ℝ → Field), MildSolution 2 1 T u₀ u → Data u₀ → 0 ≤ T → ∀ M : ℝ,
      (∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M) → ∫ s in (0:ℝ)..T, N (u s) ≤ Bnd M (total u₀) 1)
    (down : ∀ (T : ℝ) (u₀ : Field) (u : ℝ → Field), MildSolution 2 1 T u₀ u → Data u₀ → 0 < total u₀ → 0 ≤ T →
      gradSq (u T) ≤ gradSq u₀ + (1 / (2 * 1)) * ∫ s in (0:ℝ)..T, N (u s)) :
    OpenObligations.Torus.Tao.ShortBound ↔ BoundFor N := by
  rw [E37P8.shortBound_iff_meanZero]
  have P : (0:ℝ) < 4 * π ^ 2 := by positivity
  constructor
  · rintro ⟨Γ, hΓ, hb⟩
    obtain ⟨G', hG'⟩ : ∃ G' : ℝ → ℝ, G' = fun R => max (Γ (max R 0)) 0 := ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ : ∃ M : ℝ → ℝ, M = fun R => 4 * π ^ 2 * G' R ^ 2 + 4 * π ^ 2 * max R 0 ^ 2 := ⟨_, rfl⟩
    have g0 : ∀ R, 0 ≤ G' R := fun R => by rw [hG']; exact le_max_right _ _
    have gm : Monotone G' := fun a b h => by
      rw [hG']
      exact max_le_max (hΓ (max_le_max h le_rfl)) le_rfl
    have M0 : ∀ R, 0 ≤ M R := fun R => by rw [hMd]; positivity
    have Mm : Monotone M := fun a b h => by
      rw [hMd]
      have x := pow_le_pow_left₀ (g0 a) (gm h) 2
      have y := pow_le_pow_left₀ (le_max_right a 0) (max_le_max h le_rfl : max a 0 ≤ max b 0) 2
      exact add_le_add (mul_le_mul_of_nonneg_left x P.le) (mul_le_mul_of_nonneg_left y P.le)
    refine ⟨fun R => Bnd (M R) (max R 0 ^ 2) 1, ?_, ?_⟩
    · intro a b h
      exact Bnd_mono (M0 a) (Mm h) (sq_nonneg _)
        (pow_le_pow_left₀ (le_max_right a 0) (max_le_max h le_rfl) 2)
    intro u₀ hs hd hr h0 T T0 T1 u hu
    have hD : Data u₀ := ⟨hs, hd, hr, h0⟩
    obtain ⟨R, hR⟩ : ∃ R, R = hsNorm 1 u₀ := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
    have mx : max R 0 = R := max_eq_left R0
    have sp := h1_eq (hs 2) h0
    rw [← norm1_sq, ← hR] at sp
    have q0 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn _) P.le
    have eR : total u₀ ≤ R ^ 2 := by linarith
    have G0R : gradSq u₀ ≤ 4 * π ^ 2 * R ^ 2 := by
      have : gradSq u₀ / (4 * π ^ 2) ≤ R ^ 2 := by linarith [total_nn u₀]
      rw [div_le_iff₀ P] at this
      linarith
    have bound : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ M R := by
      intro t ht
      have gg : 0 ≤ 4 * π ^ 2 * G' R ^ 2 := by positivity
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hu.initial, hMd]
        show gradSq u₀ ≤ 4 * π ^ 2 * G' R ^ 2 + 4 * π ^ 2 * max R 0 ^ 2
        rw [mx]; linarith
      have c := cls_along one_pos hu hD ht
      have hbt := hb u₀ hs hd hr h0 t h (ht.2.trans T1) u (mild_horizon hu ht.2)
      rw [← hR] at hbt
      have le : hsNorm 1 (u t) ≤ G' R := by
        rw [hG']
        show hsNorm 1 (u t) ≤ max (Γ (max R 0)) 0
        rw [mx]; exact hbt.trans (le_max_left _ _)
      have l2 := pow_le_pow_left₀ (show (0:ℝ) ≤ hsNorm 1 (u t) from Real.sqrt_nonneg _) le 2
      have st := h1_eq c.h2 c.mean
      rw [← norm1_sq] at st
      have : gradSq (u t) / (4 * π ^ 2) ≤ G' R ^ 2 := by linarith [total_nn (u t)]
      rw [div_le_iff₀ P] at this
      rw [hMd]
      show gradSq (u t) ≤ 4 * π ^ 2 * G' R ^ 2 + 4 * π ^ 2 * max R 0 ^ 2
      have : 0 ≤ 4 * π ^ 2 * max R 0 ^ 2 := by positivity
      linarith
    refine (up T u₀ u hu hD T0.le (M R) bound).trans ?_
    rw [← hR]
    show Bnd (M R) (total u₀) 1 ≤ Bnd (M R) (max R 0 ^ 2) 1
    rw [mx]
    exact Bnd_mono (M0 R) le_rfl (total_nn _) eR
  · rintro ⟨Φ, hΦ, hb⟩
    refine ⟨fun R => Real.sqrt (max R 0 ^ 2
      + (4 * π ^ 2 * max R 0 ^ 2 + max (Φ (max R 0)) 0 / 2) / (4 * π ^ 2)), ?_, ?_⟩
    · intro a b h
      have y := pow_le_pow_left₀ (le_max_right a 0) (max_le_max h le_rfl : max a 0 ≤ max b 0) 2
      have z : max (Φ (max a 0)) 0 ≤ max (Φ (max b 0)) 0 := max_le_max (hΦ (max_le_max h le_rfl)) le_rfl
      refine Real.sqrt_le_sqrt (add_le_add y (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left y P.le) (div_le_div_of_nonneg_right z (by norm_num))) P.le))
    intro u₀ hs hd hr h0 T T0 T1 u hu
    have hD : Data u₀ := ⟨hs, hd, hr, h0⟩
    obtain ⟨R, hR⟩ : ∃ R, R = hsNorm 1 u₀ := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
    have mx : max R 0 = R := max_eq_left R0
    have sp := h1_eq (hs 2) h0
    rw [← norm1_sq, ← hR] at sp
    have q0 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn _) P.le
    have eR : total u₀ ≤ R ^ 2 := by linarith
    have G0R : gradSq u₀ ≤ 4 * π ^ 2 * R ^ 2 := by
      have : gradSq u₀ / (4 * π ^ 2) ≤ R ^ 2 := by linarith [total_nn u₀]
      rw [div_le_iff₀ P] at this
      linarith
    have TI : T ∈ Icc (0:ℝ) T := ⟨T0.le, le_rfl⟩
    have c := cls_along one_pos hu hD TI
    have Z0 : 0 ≤ max (Φ R) 0 := le_max_right _ _
    have GT : gradSq (u T) ≤ 4 * π ^ 2 * R ^ 2 + max (Φ R) 0 / 2 := by
      rcases eq_or_lt_of_le (total_nn u₀) with h | h
      · rw [(vanishes_of_zero one_pos hu hD h.symm TI).2.1]
        have : 0 ≤ 4 * π ^ 2 * R ^ 2 := by positivity
        linarith
      have d := down T u₀ u hu hD h T0.le
      have b := hb u₀ hs hd hr h0 T T0 T1 u hu
      rw [← hR] at b
      have := b.trans (le_max_left (Φ R) 0)
      linarith
    have st := h1_eq c.h2 c.mean
    show hsNorm 1 (u T) ≤ Real.sqrt (max (hsNorm 1 u₀) 0 ^ 2
      + (4 * π ^ 2 * max (hsNorm 1 u₀) 0 ^ 2 + max (Φ (max (hsNorm 1 u₀) 0)) 0 / 2) / (4 * π ^ 2))
    rw [← hR, mx]
    unfold hsNorm
    refine Real.sqrt_le_sqrt ?_
    rw [st]
    exact add_le_add ((total_le one_pos hu hD TI).trans eR) (div_le_div_of_nonneg_right GT P.le)

theorem shortBound_iff_weightedAligned : OpenObligations.Torus.Tao.ShortBound ↔ BoundFor wN :=
  shortBound_iff_boundFor wN (fun _ _ _ hu hD hT _ hM => weighted_bounded one_pos hu hD hT hM)
    (fun _ _ _ hu hD h0 hT => grad_le_weighted one_pos hu hD h0 hT)

theorem shortBound_iff_direct : OpenObligations.Torus.Tao.ShortBound ↔ BoundFor dN :=
  shortBound_iff_boundFor dN (fun _ _ _ hu hD hT _ hM => direct_bounded one_pos hu hD hT hM)
    (fun _ _ _ hu hD h0 hT => grad_le_direct one_pos hu hD h0 hT)

theorem weighted_criterion {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (M : ℝ)
    (hM : ∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → ∫ s in (0:ℝ)..t, wN (u s) ≤ M) : False := by
  refine h1_unbounded hD.smooth hD.div hD.real hmax htop
    (Real.sqrt (total u₀ + (gradSq u₀ + |M| / 2) / (4 * π ^ 2))) (fun t ht0 htlt => ?_)
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  have tI : t ∈ Icc (0:ℝ) t := ⟨ht0, le_rfl⟩
  have c := cls_along one_pos hu hD tI
  have g : gradSq (u t) ≤ gradSq u₀ + |M| / 2 := by
    refine (grad_le_weighted one_pos hu hD h0 ht0).trans ?_
    have := (hM t ht0 htlt).trans (le_abs_self M)
    linarith
  unfold hsNorm
  refine Real.sqrt_le_sqrt ?_
  rw [h1_eq c.h2 c.mean]
  exact add_le_add (total_le one_pos hu hD tI) (div_le_div_of_nonneg_right g (by positivity))

end Jacobs.Geometry.Agmon

#print axioms Jacobs.Geometry.Agmon.shortBound_iff_weightedAligned
#print axioms Jacobs.Geometry.Agmon.shortBound_iff_direct
#print axioms Jacobs.Geometry.Agmon.weighted_criterion
