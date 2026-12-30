import E37P24_JacobsTransfer_v4

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer
open scoped Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Interaction

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def rin (x y : F) : ℝ := (⟪x, y⟫_ℂ).re

lemma rin_comm (x y : F) : rin x y = rin y x := by
  unfold rin
  rw [← inner_conj_symm x y, Complex.conj_re]

lemma rin_self (x : F) : rin x x = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma rin_add_left (x y z : F) : rin (x + y) z = rin x z + rin y z := by
  unfold rin; rw [inner_add_left, Complex.add_re]

lemma rin_add_right (x y z : F) : rin x (y + z) = rin x y + rin x z := by
  unfold rin; rw [inner_add_right, Complex.add_re]

lemma rin_sub_left (x y z : F) : rin (x - y) z = rin x z - rin y z := by
  unfold rin; rw [inner_sub_left, Complex.sub_re]

lemma rin_sub_right (x y z : F) : rin x (y - z) = rin x y - rin x z := by
  unfold rin; rw [inner_sub_right, Complex.sub_re]

lemma rin_neg_left (x y : F) : rin (-x) y = -rin x y := by
  unfold rin; rw [inner_neg_left, Complex.neg_re]

lemma rin_neg_right (x y : F) : rin x (-y) = -rin x y := by
  unfold rin; rw [inner_neg_right, Complex.neg_re]

lemma rin_smul_left (c : ℝ) (x y : F) : rin ((c : ℂ) • x) y = c * rin x y := by
  unfold rin; rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

lemma rin_smul_right (c : ℝ) (x y : F) : rin x ((c : ℂ) • y) = c * rin x y := by
  unfold rin; rw [inner_smul_right, Complex.re_ofReal_mul]

lemma rin_zero_right (x : F) : rin x 0 = 0 := by
  unfold rin; rw [inner_zero_right, Complex.zero_re]

lemma norm_sub_sq' (x y : F) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * rin x y + ‖y‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) x y

lemma norm_smul_sq (c : ℝ) (x : F) : ‖(c : ℂ) • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma split_alg {e G H S D ν q : ℝ} (he : e ≠ 0) (hD : D ≠ 0) (h : D = e * H - G ^ 2) :
    ν ^ 2 * H - 2 * ν * S + q - (-(2 * ν * G)) ^ 2 / (4 * e)
      - (e * (2 * S - 2 * ν * H) - G * (-(2 * ν * G))) ^ 2 / (4 * e * D) = q - e * S ^ 2 / D := by
  have hH : H = (D + G ^ 2) / e := by
    rw [eq_div_iff he, h]
    ring
  rw [hH]
  field_simp
  ring

variable (u w b : F)

def zed : F := w - ((rin u w / ‖u‖ ^ 2 : ℝ) : ℂ) • u

def gap : ℝ := ‖u‖ ^ 2 * ‖w‖ ^ 2 - rin u w ^ 2

def stretch : ℝ := -rin w b

def hidden : F := b + ((‖u‖ ^ 2 * stretch w b / gap u w : ℝ) : ℂ) • zed u w

lemma rin_u_zed (he : ‖u‖ ^ 2 ≠ 0) : rin u (zed u w) = 0 := by
  unfold zed
  rw [rin_sub_right, rin_smul_right, rin_self u, div_mul_cancel₀ _ he, sub_self]

lemma norm_zed_sq (he : ‖u‖ ^ 2 ≠ 0) : ‖zed u w‖ ^ 2 = gap u w / ‖u‖ ^ 2 := by
  have n0 : ‖u‖ ≠ 0 := fun h => he (by rw [h]; ring)
  unfold zed gap
  rw [norm_sub_sq', norm_smul_sq, rin_smul_right, rin_comm w u]
  field_simp
  ring

lemma gap_nonneg (he : ‖u‖ ^ 2 ≠ 0) : 0 ≤ gap u w := by
  have h := norm_zed_sq u w he
  have e0 : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm he)
  have : gap u w = ‖u‖ ^ 2 * ‖zed u w‖ ^ 2 := by rw [h, mul_div_cancel₀ _ he]
  rw [this]
  exact mul_nonneg e0.le (sq_nonneg _)

lemma rin_zed_b (hb : rin u b = 0) : rin (zed u w) b = -stretch w b := by
  unfold zed stretch
  rw [rin_sub_left, rin_smul_left, hb]
  ring

lemma stretch_zero_of_gap (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hg : gap u w = 0) : stretch w b = 0 := by
  have z : zed u w = 0 := by
    have h := norm_zed_sq u w he
    rw [hg, zero_div] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
  have h := rin_zed_b u w b hb
  rw [z] at h
  have h0 : rin (0 : F) b = 0 := by rw [rin_comm, rin_zero_right]
  linarith

lemma rin_u_hidden (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) : rin u (hidden u w b) = 0 := by
  unfold hidden
  rw [rin_add_right, rin_smul_right, hb, rin_u_zed u w he]
  ring

lemma rin_zed_hidden (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hg : gap u w ≠ 0) :
    rin (zed u w) (hidden u w b) = 0 := by
  have n0 : ‖u‖ ≠ 0 := fun h => he (by rw [h]; ring)
  unfold hidden
  rw [rin_add_right, rin_smul_right, rin_zed_b u w b hb, rin_self, norm_zed_sq u w he]
  field_simp
  ring

theorem residual_variance (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) :
    gap u w * ‖b‖ ^ 2 - ‖u‖ ^ 2 * stretch w b ^ 2 = gap u w * ‖hidden u w b‖ ^ 2 := by
  by_cases hg : gap u w = 0
  · rw [hg, stretch_zero_of_gap u w b he hb hg]
    ring
  have h : ‖b‖ ^ 2 = ‖hidden u w b‖ ^ 2 + ‖u‖ ^ 2 * stretch w b ^ 2 / gap u w := by
    have hb' : b = hidden u w b - ((‖u‖ ^ 2 * stretch w b / gap u w : ℝ) : ℂ) • zed u w := by
      unfold hidden
      abel
    have key : ‖hidden u w b - ((‖u‖ ^ 2 * stretch w b / gap u w : ℝ) : ℂ) • zed u w‖ ^ 2
        = ‖hidden u w b‖ ^ 2 + ‖u‖ ^ 2 * stretch w b ^ 2 / gap u w := by
      rw [← rin_self, rin_sub_left, rin_sub_right, rin_sub_right, rin_smul_left, rin_smul_left,
        rin_smul_right, rin_smul_right, rin_self, rin_self, rin_comm (hidden u w b) (zed u w),
        rin_zed_hidden u w b he hb hg, norm_zed_sq u w he]
      field_simp
      ring
    rwa [← hb'] at key
  rw [h]
  field_simp
  ring

lemma hidden_sq (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hg : gap u w ≠ 0) :
    ‖hidden u w b‖ ^ 2 = ‖b‖ ^ 2 - ‖u‖ ^ 2 * stretch w b ^ 2 / gap u w := by
  have h2 := residual_variance u w b he hb
  have : ‖u‖ ^ 2 * stretch w b ^ 2 / gap u w = ‖b‖ ^ 2 - ‖hidden u w b‖ ^ 2 := by
    rw [div_eq_iff hg]
    linear_combination -h2
  rw [this]
  ring

theorem derivative_parts (ν : ℝ) :
    -((ν : ℂ) • w) - b
      = ((-(ν * rin u w / ‖u‖ ^ 2) : ℝ) : ℂ) • u
        + ((‖u‖ ^ 2 * stretch w b / gap u w - ν : ℝ) : ℂ) • zed u w - hidden u w b := by
  unfold hidden zed
  push_cast
  module

theorem derivative_split (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hg : gap u w ≠ 0) (ν : ℝ) :
    ‖-((ν : ℂ) • w) - b‖ ^ 2 - (-(2 * ν * rin u w)) ^ 2 / (4 * ‖u‖ ^ 2)
      - (‖u‖ ^ 2 * (2 * stretch w b - 2 * ν * ‖w‖ ^ 2) - rin u w * (-(2 * ν * rin u w))) ^ 2
          / (4 * ‖u‖ ^ 2 * gap u w)
      = ‖hidden u w b‖ ^ 2 := by
  have h1 : ‖-((ν : ℂ) • w) - b‖ ^ 2 = ν ^ 2 * ‖w‖ ^ 2 - 2 * ν * stretch w b + ‖b‖ ^ 2 := by
    rw [norm_sub_sq', norm_neg, norm_smul_sq, rin_neg_left, rin_smul_left]
    unfold stretch
    ring
  rw [h1, hidden_sq u w b he hb hg]
  exact split_alg he hg (by unfold gap; rfl)

theorem balances_kill_residual (hb : rin u b = 0) (ν : ℝ) (vdot : F)
    (h1 : rin u vdot = -(ν * rin u w)) (h2 : rin w vdot = -(ν * ‖w‖ ^ 2) + stretch w b) :
    rin u (vdot + (ν : ℂ) • w + b) = 0 ∧ rin w (vdot + (ν : ℂ) • w + b) = 0 := by
  constructor
  · rw [rin_add_right, rin_add_right, rin_smul_right, h1, hb]
    ring
  · rw [rin_add_right, rin_add_right, rin_smul_right, rin_self, h2]
    unfold stretch
    ring

theorem momentum_iff (ν : ℝ) (vdot : F) :
    vdot + (ν : ℂ) • w + b = 0 ↔
      vdot - (((-(ν * rin u w / ‖u‖ ^ 2) : ℝ) : ℂ) • u
        + ((‖u‖ ^ 2 * stretch w b / gap u w - ν : ℝ) : ℂ) • zed u w) = -hidden u w b := by
  have e : vdot + (ν : ℂ) • w + b
      = (vdot - (((-(ν * rin u w / ‖u‖ ^ 2) : ℝ) : ℂ) • u
          + ((‖u‖ ^ 2 * stretch w b / gap u w - ν : ℝ) : ℂ) • zed u w)) + hidden u w b := by
    unfold hidden zed
    push_cast
    module
  rw [e, eq_neg_iff_add_eq_zero]

theorem reserve_identity (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hb0 : b ≠ 0) :
    ‖u‖ ^ 2 * stretch w b ^ 2 = gap u w * (1 - ‖hidden u w b‖ ^ 2 / ‖b‖ ^ 2) * ‖b‖ ^ 2 := by
  have hn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb0)
  have h := residual_variance u w b he hb
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hn]
  linear_combination -h

lemma hidden_le (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) : ‖hidden u w b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  by_cases hg : gap u w = 0
  · have : hidden u w b = b := by
      unfold hidden
      rw [hg, div_zero, Complex.ofReal_zero, zero_smul, add_zero]
    rw [this]
  have gp : 0 < gap u w := lt_of_le_of_ne (gap_nonneg u w he) (Ne.symm hg)
  rw [hidden_sq u w b he hb hg]
  have : 0 ≤ ‖u‖ ^ 2 * stretch w b ^ 2 / gap u w :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) gp.le
  linarith

theorem reserve_criterion (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) {K ν : ℝ} (hν : 0 ≤ ν)
    (hK : ‖b‖ ^ 2 ≤ K * ‖w‖ ^ 2 * rin u w) (hG : 0 ≤ rin u w) (hK0 : 0 ≤ K)
    (hc : (1 - ‖hidden u w b‖ ^ 2 / ‖b‖ ^ 2) * K * rin u w ≤ ν ^ 2) :
    ‖u‖ ^ 2 * stretch w b ≤ ν * (‖u‖ ^ 2 * ‖w‖ ^ 2 + rin u w ^ 2) := by
  have e0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have H0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have rhs0 : 0 ≤ ν * (‖u‖ ^ 2 * ‖w‖ ^ 2 + rin u w ^ 2) :=
    mul_nonneg hν (add_nonneg (mul_nonneg e0 H0) (sq_nonneg _))
  by_cases hb0 : b = 0
  · have : stretch w b = 0 := by unfold stretch; rw [hb0, rin_zero_right, neg_zero]
    rw [this, mul_zero]
    exact rhs0
  have D0 := gap_nonneg u w he
  have hn : 0 < ‖b‖ ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - ‖hidden u w b‖ ^ 2 / ‖b‖ ^ 2 := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by
    have h := (div_le_one hn).2 (hidden_le u w b he hb)
    rw [hr]
    linarith
  have hid := reserve_identity u w b he hb hb0
  rw [← hr] at hid hc
  have sq : (‖u‖ ^ 2 * stretch w b) ^ 2 ≤ (ν * (‖u‖ ^ 2 * ‖w‖ ^ 2 + rin u w ^ 2)) ^ 2 := by
    have s1 : (‖u‖ ^ 2 * stretch w b) ^ 2 = ‖u‖ ^ 2 * (gap u w * r * ‖b‖ ^ 2) := by
      rw [← hid]; ring
    have s2 : ‖u‖ ^ 2 * (gap u w * r * ‖b‖ ^ 2)
        ≤ ‖u‖ ^ 2 * (gap u w * r * (K * ‖w‖ ^ 2 * rin u w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (mul_nonneg D0 r0)) e0
    have s3 : ‖u‖ ^ 2 * (gap u w * r * (K * ‖w‖ ^ 2 * rin u w))
        = (r * K * rin u w) * ((‖u‖ ^ 2 * ‖w‖ ^ 2) * gap u w) := by ring
    have s4 : (r * K * rin u w) * ((‖u‖ ^ 2 * ‖w‖ ^ 2) * gap u w)
        ≤ ν ^ 2 * ((‖u‖ ^ 2 * ‖w‖ ^ 2) * gap u w) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg e0 H0) D0)
    have s5 : (‖u‖ ^ 2 * ‖w‖ ^ 2) * gap u w ≤ (‖u‖ ^ 2 * ‖w‖ ^ 2 + rin u w ^ 2) ^ 2 := by
      unfold gap
      nlinarith [mul_nonneg (mul_nonneg e0 H0) (sq_nonneg (rin u w)), sq_nonneg (rin u w ^ 2)]
    have s6 := mul_le_mul_of_nonneg_left s5 (sq_nonneg ν)
    rw [s1, mul_pow]
    exact s2.trans (s3 ▸ s4.trans s6)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq sq rhs0)

theorem balance_speed (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (ν : ℝ) :
    (‖u‖ ^ 2 * (2 * stretch w b - 2 * ν * ‖w‖ ^ 2) - rin u w * (-(2 * ν * rin u w))) ^ 2
      ≤ 4 * ‖u‖ ^ 2 * gap u w
        * (‖-((ν : ℂ) • w) - b‖ ^ 2 - (-(2 * ν * rin u w)) ^ 2 / (4 * ‖u‖ ^ 2)) := by
  by_cases hg : gap u w = 0
  · have S0 := stretch_zero_of_gap u w b he hb hg
    have z : ‖u‖ ^ 2 * (2 * stretch w b - 2 * ν * ‖w‖ ^ 2) - rin u w * (-(2 * ν * rin u w)) = 0 := by
      unfold gap at hg
      rw [S0]
      linear_combination (-(2 * ν)) * hg
    rw [z, hg]
    simp
  have e0 : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm he)
  have gp : 0 < gap u w := lt_of_le_of_ne (gap_nonneg u w he) (Ne.symm hg)
  have h := derivative_split u w b he hb hg ν
  have W0 : 0 ≤ ‖hidden u w b‖ ^ 2 := sq_nonneg _
  rw [← h] at W0
  have den : 0 < 4 * ‖u‖ ^ 2 * gap u w := by positivity
  have := (div_le_iff₀ den).1 (sub_nonneg.1 W0)
  linarith [this]

lemma unit_speed (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (ν : ℝ) :
    ‖(((‖u‖)⁻¹ : ℝ) : ℂ) • (-((ν : ℂ) • w) - b)
        - (((-(ν * rin u w)) / ‖u‖ ^ 3 : ℝ) : ℂ) • u‖ ^ 2
      = (‖-((ν : ℂ) • w) - b‖ ^ 2 - (-(2 * ν * rin u w)) ^ 2 / (4 * ‖u‖ ^ 2)) / ‖u‖ ^ 2 := by
  have n0 : ‖u‖ ≠ 0 := fun h => he (by rw [h]; ring)
  have ud : rin u (-((ν : ℂ) • w) - b) = -(ν * rin u w) := by
    rw [rin_sub_right, rin_neg_right, rin_smul_right, hb, sub_zero]
  obtain ⟨d, hd⟩ : ∃ d : F, d = -((ν : ℂ) • w) - b := ⟨_, rfl⟩
  rw [← hd] at ud ⊢
  rw [norm_sub_sq', norm_smul_sq, norm_smul_sq, rin_smul_left, rin_smul_right, rin_comm d u, ud]
  field_simp
  ring

end Abstract

lemma log_clock {e G H S ν : ℝ} (he : e ≠ 0) (hG : G ≠ 0) (hν : ν ≠ 0) :
    (-(2 * ν * G)) / e + (2 * S - 2 * ν * H) / G
      = (2 * ν * (G / e)) * (e * S / (ν * G ^ 2) - e * H / G ^ 2 - 1) := by
  field_simp
  ring

abbrev L2 := lp (fun _ : Mode => E3) 2

lemma mem_two {g : Mode → E3} (h : Summable fun k => ‖g k‖ ^ 2) : Memℓp g 2 := by
  refine memℓp_gen ?_
  simpa [Real.rpow_two] using h

lemma summable_lap {f : Field} (h : InHs 2 f) : Summable fun k => waveSq k ^ 2 * modeE f k :=
  (lap_split h).summable

def fU (f : Field) (h : InHs 2 f) : L2 :=
  ⟨fun k => toE (f k), mem_two (by simpa only [norm_mode_sq] using summable_modeE h)⟩

def fW (f : Field) (h : InHs 2 f) : L2 :=
  ⟨fun k => (waveSq k : ℂ) • toE (f k), mem_two (by
    refine (summable_lap h).congr fun k => ?_
    rw [norm_smul, mul_pow, norm_mode_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs])⟩

def fB (f : Field) (h : InHs 2 f) : L2 :=
  ⟨fun k => toE (leray k (nonlin f k)), mem_two (by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (nonlin_l2 h).1
    rw [← norm_toE_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_leray_le k _) 2)⟩

lemma lp_sq (x : L2) : ‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa [Real.rpow_two] using h

lemma lp_rin (x y : L2) : rin x y = ∑' k, (⟪x k, y k⟫_ℂ).re := by
  unfold rin
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x y)]

lemma norm_fU (f : Field) (h : InHs 2 f) : ‖fU f h‖ ^ 2 = total f := by
  rw [lp_sq]
  exact tsum_congr fun k => norm_mode_sq f k

lemma rin_fU_fW (f : Field) (h : InHs 2 f) : rin (fU f h) (fW f h) = gradSq f := by
  rw [lp_rin]
  refine tsum_congr fun k => ?_
  show (⟪toE (f k), (waveSq k : ℂ) • toE (f k)⟫_ℂ).re = waveSq k * modeE f k
  rw [inner_smul_right, Complex.re_ofReal_mul, ← norm_mode_sq]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (toE (f k))

lemma norm_fW (f : Field) (h : InHs 2 f) : ‖fW f h‖ ^ 2 = lapSq f := by
  rw [lp_sq]
  refine tsum_congr fun k => ?_
  show ‖(waveSq k : ℂ) • toE (f k)‖ ^ 2 = waveSq k ^ 2 * modeE f k
  rw [norm_smul, mul_pow, norm_mode_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma inner_leray (f : Field) (hd : DivFree f) (h0 : f 0 = 0) (k : Mode) :
    ⟪toE (f k), toE (leray k (nonlin f k))⟫_ℂ = ∑ a, star (f k a) * nonlin f k a := by
  by_cases hk : k = 0
  · subst hk
    have z : toE (f 0) = 0 := by rw [h0]; rfl
    rw [z, inner_zero_left, h0]
    simp
  have hz : ∑ a, star (f k a) * (k a : ℂ) = 0 := by
    have h := congrArg star (hd k)
    simpa [star_sum, star_mul', mul_comm] using h
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (∑ i, (k i : ℂ) * nonlin f k i) / (modeSq k : ℂ) := ⟨_, rfl⟩
  have e : ∀ a, leray k (nonlin f k) a = nonlin f k a - c * (k a : ℂ) := by
    intro a
    unfold leray
    rw [if_neg hk, hc]
  rw [PiLp.inner_apply]
  have step : ∀ a, ⟪(toE (f k)) a, (toE (leray k (nonlin f k))) a⟫_ℂ
      = star (f k a) * nonlin f k a - c * (star (f k a) * (k a : ℂ)) := by
    intro a
    show ⟪f k a, leray k (nonlin f k) a⟫_ℂ = _
    rw [e a, RCLike.inner_apply, ← starRingEnd_apply]
    ring
  rw [Finset.sum_congr rfl fun a _ => step a, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]

lemma rin_fU_fB (f : Field) (h : InHs 2 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    rin (fU f h) (fB f h) = 0 := by
  rw [lp_rin, ← (transfer_cancels h hd hr).tsum_eq]
  refine tsum_congr fun k => ?_
  show (⟪toE (f k), toE (leray k (nonlin f k))⟫_ℂ).re = transfer f k
  rw [inner_leray f hd h0 k]
  rfl

lemma rin_fW_fB (f : Field) (h : InHs 2 f) (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) : stretch (fW f h) (fB f h) = stretching f := by
  unfold stretch
  have s := (stretching_survives h3 hd hr).tsum_eq
  have e : rin (fW f h) (fB f h) = ∑' k, waveSq k * transfer f k := by
    rw [lp_rin]
    refine tsum_congr fun k => ?_
    show (⟪(waveSq k : ℂ) • toE (f k), toE (leray k (nonlin f k))⟫_ℂ).re = waveSq k * transfer f k
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_leray f hd h0 k]
    rfl
  rw [e, s, neg_neg]

lemma norm_fB_le (f : Field) (h : InHs 2 f) : ‖fB f h‖ ^ 2 ≤ ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := by
  rw [lp_sq]
  have pt : ∀ k, ‖(fB f h) k‖ ^ 2 ≤ ∑ a, ‖nonlin f k a‖ ^ 2 := by
    intro k
    show ‖toE (leray k (nonlin f k))‖ ^ 2 ≤ _
    rw [← norm_toE_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_leray_le k _) 2
  exact Summable.tsum_le_tsum pt
    (Summable.of_nonneg_of_le (fun k => sq_nonneg _) pt (nonlin_l2 h).1) (nonlin_l2 h).1

structure Cls (f : Field) : Prop where
  h3 : InHs 3 f
  div : DivFree f
  real : IsRealField f
  mean : f 0 = 0

lemma Cls.h2 {f : Field} (c : Cls f) : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) c.h3

def D (f : Field) : ℝ := total f * lapSq f - gradSq f ^ 2

def Wf (f : Field) (c : Cls f) : L2 := hidden (fU f c.h2) (fW f c.h2) (fB f c.h2)

def zf (f : Field) (c : Cls f) : L2 := zed (fU f c.h2) (fW f c.h2)

lemma gap_field (f : Field) (c : Cls f) : gap (fU f c.h2) (fW f c.h2) = D f := by
  unfold gap D
  rw [norm_fU, norm_fW, rin_fU_fW]

theorem field_residual_variance {f : Field} (c : Cls f) (he : total f ≠ 0) :
    D f * ‖fB f c.h2‖ ^ 2 - total f * stretching f ^ 2 = D f * ‖Wf f c‖ ^ 2 := by
  have h := residual_variance (fU f c.h2) (fW f c.h2) (fB f c.h2) (by rwa [norm_fU])
    (rin_fU_fB f c.h2 c.div c.real c.mean)
  rw [gap_field f c, norm_fU, rin_fW_fB f c.h2 c.h3 c.div c.real c.mean] at h
  exact h

theorem field_single_shell {f : Field} (c : Cls f) (he : total f ≠ 0) (hD : D f = 0) : stretching f = 0 := by
  have h := stretch_zero_of_gap (fU f c.h2) (fW f c.h2) (fB f c.h2) (by rwa [norm_fU])
    (rin_fU_fB f c.h2 c.div c.real c.mean) (by rw [gap_field f c]; exact hD)
  rwa [rin_fW_fB f c.h2 c.h3 c.div c.real c.mean] at h

theorem field_derivative_split {f : Field} (c : Cls f) (he : total f ≠ 0) (hD : D f ≠ 0) (ν : ℝ) :
    ‖-((ν : ℂ) • fW f c.h2) - fB f c.h2‖ ^ 2 - (-(2 * ν * gradSq f)) ^ 2 / (4 * total f)
      - (total f * (2 * stretching f - 2 * ν * lapSq f) - gradSq f * (-(2 * ν * gradSq f))) ^ 2
          / (4 * total f * D f) = ‖Wf f c‖ ^ 2 := by
  have h := derivative_split (fU f c.h2) (fW f c.h2) (fB f c.h2) (by rwa [norm_fU])
    (rin_fU_fB f c.h2 c.div c.real c.mean) (by rw [gap_field f c]; exact hD) ν
  rw [gap_field f c, norm_fU, norm_fW, rin_fU_fW, rin_fW_fB f c.h2 c.h3 c.div c.real c.mean] at h
  exact h

theorem field_reserve_criterion {f : Field} (c : Cls f) (he : total f ≠ 0) {ν : ℝ} (hν : 0 ≤ ν)
    (hc : (1 - ‖Wf f c‖ ^ 2 / ‖fB f c.h2‖ ^ 2) * (2 / 3 * cDir) * gradSq f ≤ ν ^ 2) :
    total f * stretching f ≤ ν * (total f * lapSq f + gradSq f ^ 2) := by
  have perp := (nonlin_sq_le_perp c.h2 c.mean c.div).2
  have K0 : (0 : ℝ) ≤ 2 / 3 * cDir := by
    have : (0:ℝ) ≤ cDir := by
      unfold cDir
      refine div_nonneg ?_ (by positivity)
      unfold Zlat
      exact tsum_nonneg fun k => by positivity
    positivity
  have h := reserve_criterion (fU f c.h2) (fW f c.h2) (fB f c.h2) (by rwa [norm_fU])
    (rin_fU_fB f c.h2 c.div c.real c.mean) (K := 2 / 3 * cDir) hν
    (by rw [norm_fW, rin_fU_fW]; exact (norm_fB_le f c.h2).trans perp)
    (by rw [rin_fU_fW]; exact gradSq_nn f) K0 (by rw [rin_fU_fW]; exact hc)
  rw [norm_fU, norm_fW, rin_fU_fW, rin_fW_fB f c.h2 c.h3 c.div c.real c.mean] at h
  exact h

lemma mean_zero_along {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u)
    (h0 : u₀ 0 = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : u t 0 = 0 := by
  rw [hu.duhamel t ht 0]
  have l : ∀ τ, lerayField (nonlin (u τ)) 0 = 0 := by
    intro τ
    show leray 0 (nonlin (u τ) 0) = 0
    unfold leray
    rw [if_pos rfl]
  have z : (fun τ => fun a => (heatMult ν (t - τ) 0 : ℂ) * lerayField (nonlin (u τ)) 0 a)
      = fun _ => (0 : Vec) := by
    funext τ a
    rw [l τ]
    simp
  rw [z, intervalIntegral.integral_zero, sub_zero]
  funext a
  rw [h0]
  simp

theorem solution_velocity {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) (h : InHs 2 (u t)) (k : Mode) (a : Fin 3) :
    HasDerivAt (fun s => u s k a) (((-((ν : ℂ) • fW (u t) h) - fB (u t) h : L2) k) a) t := by
  have d := mode_deriv hu k a ht
  have e : ((-((ν : ℂ) • fW (u t) h) - fB (u t) h : L2) k) a
      = -((ν * waveSq k : ℝ) : ℂ) * u t k a - lerayField (nonlin (u t)) k a := by
    show -((ν : ℂ) * ((waveSq k : ℂ) * u t k a)) - leray k (nonlin (u t) k) a = _
    show _ = -((ν * waveSq k : ℝ) : ℂ) * u t k a - leray k (nonlin (u t) k) a
    push_cast
    ring
  rw [e]
  exact d

end Jacobs.Geometry.Interaction
