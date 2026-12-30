import E37P24_JacobsFlux_v2
import E37P20_Lattice_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology InnerProductSpace

namespace Jacobs.Geometry.Agmon

noncomputable def amp (f : Field) (k : Mode) : ℝ := ‖toE (f k)‖

lemma amp_nn (f : Field) (k : Mode) : 0 ≤ amp f k := norm_nonneg _

lemma amp_sq (f : Field) (k : Mode) : amp f k ^ 2 = modeE f k := norm_mode_sq f k

lemma modeSq_nn (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma modeSq_one {k : Mode} (hk : k ≠ 0) : 1 ≤ modeSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : (1:ℤ) ≤ (k i) ^ 2 := by
    have : 0 < (k i) ^ 2 := sq_pos_iff.2 hi
    omega
  have h2 : (1:ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  exact h2.trans (Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma waveSq_nn (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq
  have := modeSq_nn k
  positivity

lemma summable_grad {f : Field} (h : InHs 2 f) : Summable fun k => waveSq k * modeE f k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (waveSq_nn k) (modeE_nn f k)) (fun k => ?_)
    ((summable_modeE h).add (summable_lap h))
  have := mul_nonneg (show (0:ℝ) ≤ waveSq k ^ 2 - waveSq k + 1 by nlinarith [sq_nonneg (waveSq k - 1), waveSq_nn k])
    (modeE_nn f k)
  nlinarith

lemma total_le_grad {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : 4 * π ^ 2 * total f ≤ gradSq f := by
  unfold total gradSq
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_modeE h).mul_left _) (summable_grad h)
  by_cases hk : k = 0
  · subst hk
    have : modeE f 0 = 0 := by unfold modeE; rw [h0]; simp
    rw [this]; simp
  refine mul_le_mul_of_nonneg_right ?_ (modeE_nn f k)
  unfold waveSq
  nlinarith [modeSq_one hk, sq_nonneg π]

lemma grad_le_lap {f : Field} (h : InHs 2 f) : 4 * π ^ 2 * gradSq f ≤ lapSq f := by
  unfold gradSq lapSq
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_grad h).mul_left _) (summable_lap h)
  by_cases hk : k = 0
  · subst hk
    have : waveSq 0 = 0 := by unfold waveSq modeSq; simp
    rw [this]; simp
  have h1 : 4 * π ^ 2 ≤ waveSq k := by
    unfold waveSq
    nlinarith [modeSq_one hk, sq_nonneg π]
  have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (waveSq_nn k) (modeE_nn f k))
  nlinarith

lemma finite_l1 {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) {K : ℝ} (hK : 0 < K) (s : Finset Mode) :
    (∑ k ∈ s, amp f k) ^ 2
      ≤ 2 * π ^ 2 / K * (lapSq f / (16 * π ^ 4) + K ^ 2 * (gradSq f / (4 * π ^ 2))) := by
  obtain ⟨g, hg⟩ : ∃ g : Mode → ℝ, g = fun k => modeSq k * (modeSq k + K ^ 2) * modeE f k := ⟨_, rfl⟩
  have gnn : ∀ k, 0 ≤ g k := fun k => by
    rw [hg]
    exact mul_nonneg (mul_nonneg (modeSq_nn k) (add_nonneg (modeSq_nn k) (sq_nonneg K))) (modeE_nn f k)
  have split : ∀ k, g k = waveSq k ^ 2 * modeE f k / (16 * π ^ 4)
      + K ^ 2 * (waveSq k * modeE f k / (4 * π ^ 2)) := by
    intro k
    have p : π ≠ 0 := Real.pi_ne_zero
    rw [hg]
    unfold waveSq
    field_simp
    ring
  have s1 : Summable fun k => waveSq k ^ 2 * modeE f k / (16 * π ^ 4) := (summable_lap h).div_const _
  have s2 : Summable fun k => K ^ 2 * (waveSq k * modeE f k / (4 * π ^ 2)) :=
    ((summable_grad h).div_const _).mul_left _
  have sg : Summable g := (s1.add s2).congr fun k => (split k).symm
  have tg : ∑' k, g k = lapSq f / (16 * π ^ 4) + K ^ 2 * (gradSq f / (4 * π ^ 2)) := by
    rw [tsum_congr split, s1.tsum_add s2, tsum_div_const, tsum_mul_left, tsum_div_const]
    rfl
  have ab : ∀ k, amp f k = Real.sqrt (E37P20.lamT K k) * Real.sqrt (g k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have z : amp f 0 = 0 := by
        unfold amp
        rw [h0]
        show ‖toE 0‖ = 0
        have : toE (0 : Vec) = 0 := rfl
        rw [this, norm_zero]
      rw [z]
      unfold E37P20.lamT
      simp
    have m1 := modeSq_one hk
    have m0 : 0 < modeSq k := lt_of_lt_of_le one_pos m1
    have prod : E37P20.lamT K k * g k = modeE f k := by
      unfold E37P20.lamT
      rw [if_neg hk, hg]
      have d : modeSq k * (modeSq k + K ^ 2) ≠ 0 := (mul_pos m0 (add_pos_of_pos_of_nonneg m0 (sq_nonneg K))).ne'
      show (modeSq k * (modeSq k + K ^ 2))⁻¹ * (modeSq k * (modeSq k + K ^ 2) * modeE f k) = modeE f k
      rw [← mul_assoc, inv_mul_cancel₀ d, one_mul]
    rw [← Real.sqrt_mul (E37P20.lamT_nonneg K k), prod, ← amp_sq, Real.sqrt_sq (amp_nn f k)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => Real.sqrt (E37P20.lamT K k)) (fun k => Real.sqrt (g k))
  have e1 : ∑ k ∈ s, Real.sqrt (E37P20.lamT K k) * Real.sqrt (g k) = ∑ k ∈ s, amp f k :=
    Finset.sum_congr rfl fun k _ => (ab k).symm
  have e2 : ∑ k ∈ s, Real.sqrt (E37P20.lamT K k) ^ 2 = ∑ k ∈ s, E37P20.lamT K k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (E37P20.lamT_nonneg K k)
  have e3 : ∑ k ∈ s, Real.sqrt (g k) ^ 2 = ∑ k ∈ s, g k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (gnn k)
  rw [e1, e2, e3] at cs
  have l1 : ∑ k ∈ s, E37P20.lamT K k ≤ 2 * π ^ 2 / K :=
    ((E37P20.lattice_sum_bound hK).1.sum_le_tsum s fun k _ => E37P20.lamT_nonneg K k).trans
      (E37P20.lattice_sum_bound hK).2
  have l2 : ∑ k ∈ s, g k ≤ lapSq f / (16 * π ^ 4) + K ^ 2 * (gradSq f / (4 * π ^ 2)) :=
    (sg.sum_le_tsum s fun k _ => gnn k).trans tg.le
  exact cs.trans (mul_le_mul l1 l2 (Finset.sum_nonneg fun k _ => gnn k) (by positivity))

theorem l1_sq_le {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) :
    Summable (amp f) ∧ (∑' k, amp f k) ^ 2 ≤ Real.sqrt (gradSq f * lapSq f) / (2 * π) := by
  have G0 := gradSq_nn f
  rcases eq_or_lt_of_le G0 with hz | hG
  · have all : ∀ k, amp f k = 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk
        unfold amp
        rw [h0]
        show ‖toE 0‖ = 0
        have : toE (0 : Vec) = 0 := rfl
        rw [this, norm_zero]
      have le := (summable_grad h).le_tsum k (fun j _ => mul_nonneg (waveSq_nn j) (modeE_nn f j))
      have z : waveSq k * modeE f k = 0 := by
        have : ∑' j, waveSq j * modeE f j = gradSq f := rfl
        exact le_antisymm (by linarith) (mul_nonneg (waveSq_nn k) (modeE_nn f k))
      have w : waveSq k ≠ 0 := by
        unfold waveSq
        have := modeSq_one hk
        have : 0 < 4 * π ^ 2 * modeSq k := mul_pos (by positivity) (by linarith)
        exact this.ne'
      have m : modeE f k = 0 := (mul_eq_zero.1 z).resolve_left w
      have a2 : amp f k ^ 2 = 0 := by rw [amp_sq, m]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 a2
    have fz : amp f = fun _ => 0 := funext all
    rw [fz]
    refine ⟨summable_zero, ?_⟩
    rw [tsum_zero]
    have : (0:ℝ) ^ 2 = 0 := by norm_num
    rw [this]
    positivity
  have gle := grad_le_lap h
  have hH : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) hG) gle
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (gradSq f) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (lapSq f) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 hG
  have b0 : 0 < b := by rw [hb]; exact Real.sqrt_pos.2 hH
  have a2 : gradSq f = a ^ 2 := by rw [ha, Real.sq_sqrt G0]
  have b2 : lapSq f = b ^ 2 := by rw [hb, Real.sq_sqrt hH.le]
  have K0 : 0 < b / (2 * π * a) := by positivity
  have val : 2 * π ^ 2 / (b / (2 * π * a)) * (lapSq f / (16 * π ^ 4)
      + (b / (2 * π * a)) ^ 2 * (gradSq f / (4 * π ^ 2))) = Real.sqrt (gradSq f * lapSq f) / (2 * π) := by
    rw [Real.sqrt_mul G0, ← ha, ← hb, a2, b2]
    have p : π ≠ 0 := Real.pi_ne_zero
    have an := a0.ne'
    have bn := b0.ne'
    field_simp
    ring
  have fin : ∀ s : Finset Mode, (∑ k ∈ s, amp f k) ^ 2 ≤ Real.sqrt (gradSq f * lapSq f) / (2 * π) := by
    intro s
    exact (finite_l1 h h0 K0 s).trans val.le
  have R0 : 0 ≤ Real.sqrt (gradSq f * lapSq f) / (2 * π) := by positivity
  have fin' : ∀ s : Finset Mode, ∑ k ∈ s, amp f k ≤ Real.sqrt (Real.sqrt (gradSq f * lapSq f) / (2 * π)) :=
    fun s => Real.le_sqrt_of_sq_le (fin s)
  refine ⟨summable_of_sum_le (amp_nn f) fin', ?_⟩
  have t := Real.tsum_le_of_sum_le (amp_nn f) fin'
  have := pow_le_pow_left₀ (tsum_nonneg (amp_nn f)) t 2
  rwa [Real.sq_sqrt R0] at this

noncomputable def der (f : Field) (k : Mode) : ℝ := Real.sqrt (waveSq k) * amp f k

lemma der_nn (f : Field) (k : Mode) : 0 ≤ der f k := mul_nonneg (Real.sqrt_nonneg _) (amp_nn f k)

lemma der_sq (f : Field) (k : Mode) : der f k ^ 2 = waveSq k * modeE f k := by
  unfold der
  rw [mul_pow, Real.sq_sqrt (waveSq_nn k), amp_sq]

lemma summable_der_sq {f : Field} (h : InHs 2 f) : Summable fun k => der f k ^ 2 :=
  (summable_grad h).congr fun k => (der_sq f k).symm

lemma tsum_der_sq (f : Field) : ∑' k, der f k ^ 2 = gradSq f := tsum_congr fun k => der_sq f k

lemma der_le {f : Field} (h : InHs 2 f) (k : Mode) : der f k ≤ Real.sqrt (gradSq f) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← tsum_der_sq]
  exact (summable_der_sq h).le_tsum k (fun j _ => sq_nonneg _)

lemma shift_sq {f : Field} (h : InHs 2 f) (j : Mode) :
    Summable (fun k => der f (k - j) ^ 2) ∧ ∑' k, der f (k - j) ^ 2 = gradSq f := by
  refine ⟨?_, ?_⟩
  · refine ((Equiv.subRight j).summable_iff.2 (summable_der_sq h)).congr fun k => ?_
    rw [Function.comp_apply, Equiv.subRight_apply]
  · have q := (Equiv.subRight j).tsum_eq (fun k => der f k ^ 2)
    simp only [Equiv.subRight_apply] at q
    rw [q, tsum_der_sq]

lemma summable_conv {f : Field} (h : InHs 2 f) (sa : Summable (amp f)) (k : Mode) :
    Summable fun j => amp f j * der f (k - j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (amp_nn f j) (der_nn f _))
    (fun j => mul_le_mul_of_nonneg_left (der_le h _) (amp_nn f j)) (sa.mul_right _)

lemma summable_conv2 {f : Field} (h : InHs 2 f) (sa : Summable (amp f)) (k : Mode) :
    Summable fun j => amp f j * der f (k - j) ^ 2 :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (amp_nn f j) (sq_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (der_nn f _) (der_le h _) 2) (amp_nn f j))
    (sa.mul_right _)

set_option maxHeartbeats 2000000 in

lemma nonlin_norm_le {f : Field} (h : InHs 2 f) (sa : Summable (amp f)) (k : Mode) :
    ‖toE (nonlin f k)‖ ≤ ∑' j, amp f j * der f (k - j) := by
  obtain ⟨c, hc⟩ : ∃ c : Mode → ℂ, c = fun j => ∑ i, f j i * ((((k - j) i : ℤ)) : ℂ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Mode → E3, g = fun j => c j • toE (f (k - j)) := ⟨_, rfl⟩
  have ck : ∀ j, c j = ⟪freq (k - j), toE (f j)⟫_ℂ := by
    intro j
    rw [inner_freq, hc]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have nz : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have wv : ∀ m : Mode, Real.sqrt (waveSq m) = 2 * π * ‖freq m‖ := by
    intro m
    have e : waveSq m = (2 * π * ‖freq m‖) ^ 2 := by
      rw [mul_pow, norm_freq_sq]
      unfold waveSq
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  have gn : ∀ j, 2 * π * ‖g j‖ ≤ amp f j * der f (k - j) := by
    intro j
    have h1 : ‖c j‖ ≤ ‖freq (k - j)‖ * ‖toE (f j)‖ := by
      rw [ck]
      exact norm_inner_le_norm _ _
    have h2 : ‖g j‖ = ‖c j‖ * ‖toE (f (k - j))‖ := by rw [hg]; exact norm_smul _ _
    rw [h2]
    unfold der amp
    rw [wv]
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (toE (f (k - j))))
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * π by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  have sm := summable_conv h sa k
  have sn : Summable fun j => ‖g j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (sm.div_const (2 * π))
    rw [le_div_iff₀ (by positivity)]
    have := gn j
    linarith
  have sg : Summable g := sn.of_norm
  have comp : ∀ a, (∑' j, g j) a = ∑' j, (∑ i, f j i * ((((k - j) i : ℤ)) : ℂ)) * f (k - j) a := by
    intro a
    have q := (PiLp.proj 2 (fun _ : Fin 3 => ℂ) a : E3 →L[ℂ] ℂ).map_tsum sg
    change (∑' j, g j) a = ∑' j, (g j) a at q
    rw [q]
    refine tsum_congr fun j => ?_
    rw [hg, hc]
    rfl
  have e1 : toE (nonlin f k) = (2 * (π:ℂ) * Complex.I) • ∑' j, g j := by
    ext a
    show nonlin f k a = (2 * (π:ℂ) * Complex.I) * (∑' j, g j) a
    rw [comp a]
    rfl
  rw [e1, norm_smul, nz]
  have t := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn) (show (0:ℝ) ≤ 2 * π by positivity)
  refine t.trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum gn (sn.mul_left _) sm

lemma conv_sq_le {f : Field} (h : InHs 2 f) (sa : Summable (amp f)) (k : Mode) :
    (∑' j, amp f j * der f (k - j)) ^ 2 ≤ (∑' j, amp f j) * ∑' j, amp f j * der f (k - j) ^ 2 := by
  have A0 : 0 ≤ ∑' j, amp f j := tsum_nonneg (amp_nn f)
  have B0 : 0 ≤ ∑' j, amp f j * der f (k - j) ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (amp_nn f j) (sq_nonneg _)
  have fin : ∀ s : Finset Mode, ∑ j ∈ s, amp f j * der f (k - j)
      ≤ Real.sqrt ((∑' j, amp f j) * ∑' j, amp f j * der f (k - j) ^ 2) := by
    intro s
    refine Real.le_sqrt_of_sq_le ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (amp f j))
      (fun j => Real.sqrt (amp f j) * der f (k - j))
    have e1 : ∑ j ∈ s, Real.sqrt (amp f j) * (Real.sqrt (amp f j) * der f (k - j))
        = ∑ j ∈ s, amp f j * der f (k - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (amp_nn f j)]
    have e2 : ∑ j ∈ s, Real.sqrt (amp f j) ^ 2 = ∑ j ∈ s, amp f j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (amp_nn f j)
    have e3 : ∑ j ∈ s, (Real.sqrt (amp f j) * der f (k - j)) ^ 2 = ∑ j ∈ s, amp f j * der f (k - j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (amp_nn f j)]
    rw [e1, e2, e3] at cs
    refine cs.trans (mul_le_mul (sa.sum_le_tsum s fun j _ => amp_nn f j)
      ((summable_conv2 h sa k).sum_le_tsum s fun j _ => mul_nonneg (amp_nn f j) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (amp_nn f j) (sq_nonneg _)) A0)
  have t := Real.tsum_le_of_sum_le (fun j => mul_nonneg (amp_nn f j) (der_nn f _)) fin
  have := pow_le_pow_left₀ (tsum_nonneg fun j => mul_nonneg (amp_nn f j) (der_nn f _)) t 2
  rwa [Real.sq_sqrt (mul_nonneg A0 B0)] at this

theorem nonlin_sum_sq_le {f : Field} (h : InHs 2 f) (sa : Summable (amp f)) (s : Finset Mode) :
    ∑ k ∈ s, ‖toE (nonlin f k)‖ ^ 2 ≤ (∑' j, amp f j) ^ 2 * gradSq f := by
  have A0 : 0 ≤ ∑' j, amp f j := tsum_nonneg (amp_nn f)
  have one : ∀ k, ‖toE (nonlin f k)‖ ^ 2 ≤ (∑' j, amp f j) * ∑' j, amp f j * der f (k - j) ^ 2 := by
    intro k
    exact (pow_le_pow_left₀ (norm_nonneg _) (nonlin_norm_le h sa k) 2).trans (conv_sq_le h sa k)
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [← Finset.mul_sum, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ A0
  rw [← Summable.tsum_finsetSum fun k _ => summable_conv2 h sa k, ← tsum_mul_right]
  have pt : ∀ j, ∑ k ∈ s, amp f j * der f (k - j) ^ 2 ≤ amp f j * gradSq f := by
    intro j
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (amp_nn f j)
    have sh := shift_sq h j
    exact (sh.1.sum_le_tsum s fun k _ => sq_nonneg _).trans sh.2.le
  refine Summable.tsum_le_tsum pt ?_ (sa.mul_right _)
  exact summable_sum fun k _ => summable_conv2 h sa k

theorem fB_sq_le {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) :
    ‖fB f h‖ ^ 2 ≤ gradSq f * Real.sqrt (gradSq f * lapSq f) / (2 * π) := by
  obtain ⟨sa, l1⟩ := l1_sq_le h h0
  have e : ∀ k, ∑ a, ‖nonlin f k a‖ ^ 2 = ‖toE (nonlin f k)‖ ^ 2 := fun k => (norm_toE_sq _).symm
  have le : ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (∑' j, amp f j) ^ 2 * gradSq f := by
    rw [tsum_congr e]
    exact Real.tsum_le_of_sum_le (fun k => sq_nonneg _) (nonlin_sum_sq_le h sa)
  refine (norm_fB_le f h).trans (le.trans ?_)
  have := mul_le_mul_of_nonneg_right l1 (gradSq_nn f)
  refine this.trans (le_of_eq ?_)
  ring

theorem stretch_sq_le_H {f : Field} (c : Cls f) : stretching f ^ 2 ≤ lapSq f * ‖fB f c.h2‖ ^ 2 := by
  have e := rin_fW_fB f c.h2 c.h3 c.div c.real c.mean
  unfold stretch at e
  have a : |rin (fW f c.h2) (fB f c.h2)| ≤ ‖fW f c.h2‖ * ‖fB f c.h2‖ := by
    unfold rin
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, mul_pow, norm_fW] at b
  have s : stretching f ^ 2 = rin (fW f c.h2) (fB f c.h2) ^ 2 := by rw [← e]; ring
  rw [s]
  exact b

lemma young34 {ν : ℝ} (hν : 0 < ν) (M y : ℝ) : M * y ^ 3 ≤ ν * y ^ 4 + 27 * M ^ 4 / (256 * ν ^ 3) := by
  have key : 0 ≤ (4 * ν * y - 3 * M) ^ 2 * ((4 * ν * y + M) ^ 2 + 2 * M ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
  have h3 : 0 < 256 * ν ^ 3 := by positivity
  rw [← sub_nonneg]
  have e : ν * y ^ 4 + 27 * M ^ 4 / (256 * ν ^ 3) - M * y ^ 3
      = ((4 * ν * y - 3 * M) ^ 2 * ((4 * ν * y + M) ^ 2 + 2 * M ^ 2)) / (256 * ν ^ 3) := by
    have := hν.ne'
    field_simp
    ring
  rw [e]
  exact div_nonneg key h3.le

theorem excess_le {f : Field} (c : Cls f) {ν : ℝ} (hν : 0 < ν) :
    stretching f - ν * lapSq f ≤ 27 * gradSq f ^ 3 / (1024 * π ^ 2 * ν ^ 3) := by
  have G0 := gradSq_nn f
  have H0 : 0 ≤ lapSq f := by rw [← norm_fW f c.h2]; exact sq_nonneg _
  obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt (Real.sqrt (gradSq f)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (Real.sqrt (lapSq f)) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have y0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have g4 : g ^ 4 = gradSq f := by
    rw [hg, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt G0]
  have y4 : y ^ 4 = lapSq f := by
    rw [hy, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt H0]
  have sq2 : Real.sqrt (gradSq f * lapSq f) = g ^ 2 * y ^ 2 := by
    rw [← g4, ← y4, show g ^ 4 * y ^ 4 = (g ^ 2 * y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have s2 := (stretch_sq_le_H c).trans (mul_le_mul_of_nonneg_left (fB_sq_le c.h2 c.mean) H0)
  rw [sq2, ← g4, ← y4] at s2
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (2 * π) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 = 2 * π := by rw [hr, Real.sq_sqrt (by positivity)]
  have s3 : stretching f ^ 2 ≤ (g ^ 3 / r * y ^ 3) ^ 2 := by
    refine s2.trans (le_of_eq ?_)
    rw [mul_pow, div_pow, r2]
    ring
  have s4 : stretching f ≤ g ^ 3 / r * y ^ 3 :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq s3 (by positivity))
  have yg := young34 hν (g ^ 3 / r) y
  have M4 : (g ^ 3 / r) ^ 4 = gradSq f ^ 3 / (4 * π ^ 2) := by
    rw [div_pow, show r ^ 4 = (r ^ 2) ^ 2 by ring, r2, ← g4]
    ring
  rw [M4, y4] at yg
  have fin : 27 * (gradSq f ^ 3 / (4 * π ^ 2)) / (256 * ν ^ 3)
      = 27 * gradSq f ^ 3 / (1024 * π ^ 2 * ν ^ 3) := by
    have p : π ≠ 0 := Real.pi_ne_zero
    have := hν.ne'
    field_simp
    ring
  rw [fin] at yg
  linarith

end Jacobs.Geometry.Agmon

#print axioms Jacobs.Geometry.Agmon.l1_sq_le
#print axioms Jacobs.Geometry.Agmon.fB_sq_le
#print axioms Jacobs.Geometry.Agmon.excess_le
