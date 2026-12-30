import E37P28_Moments_v3
import E37P26_Agmon_v2

open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Near

def Bq (a b : Field) : Field := fun k c =>
  2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, a j i * (((k - j) i : ℤ) : ℂ)) * b (k - j) c

lemma nonlin_eq_Bq (f : Field) : nonlin f = Bq f f := rfl

lemma nz_two_pi_I : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

lemma wave_freq (m : Mode) : Real.sqrt (waveSq m) = 2 * π * ‖freq m‖ := by
  have e : waveSq m = (2 * π * ‖freq m‖) ^ 2 := by
    rw [mul_pow, norm_freq_sq]
    unfold waveSq
    ring
  rw [e, Real.sqrt_sq (by positivity)]

lemma conv_summable {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) :
    Summable fun j => amp a j * der b (k - j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (amp_nn a j) (der_nn b _))
    (fun j => mul_le_mul_of_nonneg_left (der_le hb _) (amp_nn a j)) (sa.mul_right _)

lemma der_sq_le {b : Field} (hb : InHs 2 b) (m : Mode) : der b m ^ 2 ≤ gradSq b := by
  rw [← tsum_der_sq]
  exact (summable_der_sq hb).le_tsum m (fun j _ => sq_nonneg _)

lemma conv_summable2 {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) :
    Summable fun j => amp a j * der b (k - j) ^ 2 :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (amp_nn a j) (sq_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (der_sq_le hb _) (amp_nn a j)) (sa.mul_right _)

lemma term_le (a b : Field) (k j : Mode) :
    2 * π * ‖(∑ i, a j i * (((k - j) i : ℤ) : ℂ)) • toE (b (k - j))‖ ≤ amp a j * der b (k - j) := by
  have ck : (∑ i, a j i * (((k - j) i : ℤ) : ℂ)) = ⟪freq (k - j), toE (a j)⟫_ℂ := by
    rw [inner_freq]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : ‖∑ i, a j i * (((k - j) i : ℤ) : ℂ)‖ ≤ ‖freq (k - j)‖ * ‖toE (a j)‖ := by
    rw [ck]
    exact norm_inner_le_norm _ _
  rw [norm_smul]
  unfold der amp
  rw [wave_freq]
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (toE (b (k - j))))
  have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * π by positivity)
  refine this.trans (le_of_eq ?_)
  ring

lemma norm_summable {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) :
    Summable fun j => ‖(∑ i, a j i * (((k - j) i : ℤ) : ℂ)) • toE (b (k - j))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((conv_summable hb sa k).div_const (2 * π))
  rw [le_div_iff₀ (by positivity)]
  have := term_le a b k j
  linarith

lemma term_summable {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) (c : Fin 3) :
    Summable fun j => (∑ i, a j i * (((k - j) i : ℤ) : ℂ)) * b (k - j) c := by
  have sg := (norm_summable hb sa k).of_norm
  have q := (PiLp.proj 2 (fun _ : Fin 3 => ℂ) c : E3 →L[ℂ] ℂ).summable sg
  exact q

lemma bq_norm_le {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) :
    ‖toE (Bq a b k)‖ ≤ ∑' j, amp a j * der b (k - j) := by
  obtain ⟨g, hg⟩ : ∃ g : Mode → E3, g = fun j => (∑ i, a j i * (((k - j) i : ℤ) : ℂ)) • toE (b (k - j)) :=
    ⟨_, rfl⟩
  have sn : Summable fun j => ‖g j‖ := by rw [hg]; exact norm_summable hb sa k
  have sg : Summable g := sn.of_norm
  have comp : ∀ c, (∑' j, g j) c = ∑' j, (∑ i, a j i * (((k - j) i : ℤ) : ℂ)) * b (k - j) c := by
    intro c
    have q := (PiLp.proj 2 (fun _ : Fin 3 => ℂ) c : E3 →L[ℂ] ℂ).map_tsum sg
    change (∑' j, g j) c = ∑' j, (g j) c at q
    rw [q]
    refine tsum_congr fun j => ?_
    rw [hg]
    rfl
  have e1 : toE (Bq a b k) = (2 * (π:ℂ) * Complex.I) • ∑' j, g j := by
    ext c
    show Bq a b k c = (2 * (π:ℂ) * Complex.I) * (∑' j, g j) c
    rw [comp c]
    rfl
  rw [e1, norm_smul, nz_two_pi_I]
  have t := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn) (show (0:ℝ) ≤ 2 * π by positivity)
  refine t.trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (sn.mul_left _) (conv_summable hb sa k)
  rw [hg]
  exact term_le a b k j

lemma conv_sq {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (k : Mode) :
    (∑' j, amp a j * der b (k - j)) ^ 2 ≤ (∑' j, amp a j) * ∑' j, amp a j * der b (k - j) ^ 2 := by
  have A0 : 0 ≤ ∑' j, amp a j := tsum_nonneg (amp_nn a)
  have B0 : 0 ≤ ∑' j, amp a j * der b (k - j) ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (amp_nn a j) (sq_nonneg _)
  have fin : ∀ s : Finset Mode, ∑ j ∈ s, amp a j * der b (k - j)
      ≤ Real.sqrt ((∑' j, amp a j) * ∑' j, amp a j * der b (k - j) ^ 2) := by
    intro s
    refine Real.le_sqrt_of_sq_le ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (amp a j))
      (fun j => Real.sqrt (amp a j) * der b (k - j))
    have e1 : ∑ j ∈ s, Real.sqrt (amp a j) * (Real.sqrt (amp a j) * der b (k - j))
        = ∑ j ∈ s, amp a j * der b (k - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (amp_nn a j)]
    have e2 : ∑ j ∈ s, Real.sqrt (amp a j) ^ 2 = ∑ j ∈ s, amp a j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (amp_nn a j)
    have e3 : ∑ j ∈ s, (Real.sqrt (amp a j) * der b (k - j)) ^ 2 = ∑ j ∈ s, amp a j * der b (k - j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (amp_nn a j)]
    rw [e1, e2, e3] at cs
    refine cs.trans (mul_le_mul (sa.sum_le_tsum s fun j _ => amp_nn a j)
      ((conv_summable2 hb sa k).sum_le_tsum s fun j _ => mul_nonneg (amp_nn a j) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (amp_nn a j) (sq_nonneg _)) A0)
  have t := Real.tsum_le_of_sum_le (fun j => mul_nonneg (amp_nn a j) (der_nn b _)) fin
  have := pow_le_pow_left₀ (tsum_nonneg fun j => mul_nonneg (amp_nn a j) (der_nn b _)) t 2
  rwa [Real.sq_sqrt (mul_nonneg A0 B0)] at this

theorem bq_sum_sq_le {a b : Field} (hb : InHs 2 b) (sa : Summable (amp a)) (s : Finset Mode) :
    ∑ k ∈ s, ‖toE (Bq a b k)‖ ^ 2 ≤ (∑' j, amp a j) ^ 2 * gradSq b := by
  have A0 : 0 ≤ ∑' j, amp a j := tsum_nonneg (amp_nn a)
  have one : ∀ k, ‖toE (Bq a b k)‖ ^ 2 ≤ (∑' j, amp a j) * ∑' j, amp a j * der b (k - j) ^ 2 := by
    intro k
    exact (pow_le_pow_left₀ (norm_nonneg _) (bq_norm_le hb sa k) 2).trans (conv_sq hb sa k)
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [← Finset.mul_sum, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ A0
  rw [← Summable.tsum_finsetSum fun k _ => conv_summable2 hb sa k, ← tsum_mul_right]
  have pt : ∀ j, ∑ k ∈ s, amp a j * der b (k - j) ^ 2 ≤ amp a j * gradSq b := by
    intro j
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (amp_nn a j)
    have sh := shift_sq hb j
    exact (sh.1.sum_le_tsum s fun k _ => sq_nonneg _).trans sh.2.le
  refine Summable.tsum_le_tsum pt ?_ (sa.mul_right _)
  exact summable_sum fun k _ => conv_summable2 hb sa k

lemma modeE_nn (f : Field) (k : Mode) : 0 ≤ modeE f k := Finset.sum_nonneg fun a _ => sq_nonneg _

lemma summable_modeE_weight {f : Field} (h : InHs 2 f) :
    Summable fun k => (1 + modeSq k) ^ (2:ℝ) * modeE f k := by
  have e : (fun k => (1 + modeSq k) ^ (2:ℝ) * modeE f k)
      = fun k => ∑ a, weight 2 k ^ 2 * ‖f k a‖ ^ 2 := by
    funext k
    unfold modeE
    rw [Finset.mul_sum, Jacobs.Geometry.Moments.weight_sq]
  rw [e]
  exact summable_sum fun a _ => h a

lemma summable_lap {f : Field} (h : InHs 2 f) : Summable fun k => waveSq k ^ 2 * modeE f k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)) (fun k => ?_)
    ((summable_modeE_weight h).mul_left ((4 * π ^ 2) ^ 2))
  have m0 : 0 ≤ modeSq k := modeSq_nn k
  have le : waveSq k ≤ (4 * π ^ 2) * (1 + modeSq k) := by
    unfold waveSq
    nlinarith [sq_nonneg π]
  have sq : waveSq k ^ 2 ≤ (4 * π ^ 2) ^ 2 * (1 + modeSq k) ^ (2:ℝ) := by
    have := pow_le_pow_left₀ (Jacobs.Geometry.Agmon.waveSq_nn k) le 2
    rw [mul_pow] at this
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact this
  have := mul_le_mul_of_nonneg_right sq (modeE_nn f k)
  refine this.trans (le_of_eq ?_)
  ring

lemma pair_inner (v X : Field) (k : Mode) :
    (∑ c, star (v k c) * X k c) = ⟪toE (v k), toE (X k)⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem pair_le {v X : Field} (sv : Summable fun k => waveSq k ^ 2 * modeE v k) {M : ℝ} (M0 : 0 ≤ M)
    (hX : ∀ s : Finset Mode, ∑ k ∈ s, ‖toE (X k)‖ ^ 2 ≤ M ^ 2) :
    Summable (fun k => waveSq k * (∑ c, star (v k c) * X k c).re)
      ∧ |∑' k, waveSq k * (∑ c, star (v k c) * X k c).re| ≤ Real.sqrt (lapSq v) * M := by
  have pt : ∀ k, |waveSq k * (∑ c, star (v k c) * X k c).re| ≤ (waveSq k * amp v k) * ‖toE (X k)‖ := by
    intro k
    rw [abs_mul, abs_of_nonneg (Jacobs.Geometry.Agmon.waveSq_nn k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Jacobs.Geometry.Agmon.waveSq_nn k)
    rw [pair_inner]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have fin : ∀ s : Finset Mode, ∑ k ∈ s, |waveSq k * (∑ c, star (v k c) * X k c).re|
      ≤ Real.sqrt (lapSq v) * M := by
    intro s
    refine (Finset.sum_le_sum fun k _ => pt k).trans ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => waveSq k * amp v k) (fun k => ‖toE (X k)‖)
    have e : ∑ k ∈ s, (waveSq k * amp v k) ^ 2 = ∑ k ∈ s, waveSq k ^ 2 * modeE v k :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, amp_sq]
    rw [e] at cs
    have le : ∑ k ∈ s, waveSq k ^ 2 * modeE v k ≤ lapSq v :=
      sv.sum_le_tsum s fun k _ => mul_nonneg (sq_nonneg _) (modeE_nn v k)
    have l0 : 0 ≤ lapSq v := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn v k)
    have tot := cs.trans (mul_le_mul le (hX s) (Finset.sum_nonneg fun _ _ => sq_nonneg _) l0)
    have nn : 0 ≤ ∑ k ∈ s, (waveSq k * amp v k) * ‖toE (X k)‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Jacobs.Geometry.Agmon.waveSq_nn k) (amp_nn v k)) (norm_nonneg _)
    have rhs : (Real.sqrt (lapSq v) * M) ^ 2 = lapSq v * M ^ 2 := by rw [mul_pow, Real.sq_sqrt l0]
    rw [← rhs] at tot
    exact (pow_le_pow_iff_left₀ nn (mul_nonneg (Real.sqrt_nonneg _) M0) two_ne_zero).1 tot
  have sa : Summable fun k => |waveSq k * (∑ c, star (v k c) * X k c).re| :=
    summable_of_sum_le (fun _ => abs_nonneg _) fin
  refine ⟨sa.of_abs, ?_⟩
  have b := Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fin
  have c : |∑' k, waveSq k * (∑ c, star (v k c) * X k c).re|
      ≤ ∑' k, |waveSq k * (∑ c, star (v k c) * X k c).re| := by
    have h := norm_tsum_le_tsum_norm (f := fun k => waveSq k * (∑ c, star (v k c) * X k c).re)
      (by simpa only [Real.norm_eq_abs] using sa)
    simpa only [Real.norm_eq_abs] using h
  exact c.trans b

end Jacobs.Geometry.Near

end
