import E37P32_Witness_v4
import E37P32_Energy_v2

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic (dF sco ser Sm box R3)
open Jacobs.Geometry.Dissipation (Data)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Duration

open Jacobs.Geometry.Discrim

local notation "cv" => _root_.Jacobs.Geometry.Discrim.conv

variable {f : Field} {V w : Mode → ℂ} {S R : Finset Mode}

def Npart (f : Field) : ℝ := stretchD f (-(lerayField (nonlin f)))

lemma neg_PNL_eq (f : Field) (ν : ℝ) : -(lerayField (nonlin f)) = vel ν f - gD ν f := by
  funext k a
  show -(lerayField (nonlin f) k a) = (-((ν * waveSq k : ℝ) : ℂ) * f k a - lerayField (nonlin f) k a)
    - (-((ν * waveSq k : ℝ) : ℂ) * f k a)
  ring

lemma PNL_class (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) :
    RapidF (-(lerayField (nonlin f))) ∧ DivFree (-(lerayField (nonlin f)))
      ∧ IsRealField (-(lerayField (nonlin f))) := by
  rw [neg_PNL_eq f 0]
  exact ⟨(rapid_vel hf le_rfl).sub (rapid_gD hf 0), div_sub (div_vel df 0) (div_gD df 0),
    real_sub (real_vel rf 0) (real_gD rf 0)⟩

theorem rate_split (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) {ν : ℝ} (hν : 0 ≤ ν) :
    stretchD f (vel ν f) = Npart f + stretchD f (gD ν f) := by
  obtain ⟨r, d, re⟩ := PNL_class hf df rf
  have rd := rapid_gD hf ν
  have dd := div_gD df ν
  have rr := real_gD rf ν
  have e : vel ν f = -(lerayField (nonlin f)) + gD ν f := by
    rw [neg_PNL_eq f ν]; abel
  unfold Npart
  rw [e, stretchD_eq_ip hf (r.add rd) df (div_add0 d dd) rf (real_add0 re rr),
    stretchD_eq_ip hf r df d rf re, stretchD_eq_ip hf rd df dd rf rr,
    ip_add_right (rapid_gM hf) r rd]
  ring

theorem disc_eq (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) {ν : ℝ} (hν : 0 ≤ ν) :
    stretchD f (gB ν f) = Npart f - Mpart f := by
  have a := production_split (ν := ν) hf df rf hν
  have b := rate_split hf df rf hν
  linarith

def shearD (V w : Mode → ℂ) : Field := fun k a => if a = 1 then V k else if a = 2 then w k else 0

lemma shearD_0 (V w : Mode → ℂ) (k : Mode) : shearD V w k 0 = 0 := by simp [shearD]
lemma shearD_1 (V w : Mode → ℂ) (k : Mode) : shearD V w k 1 = V k := by simp [shearD]
lemma shearD_2 (V w : Mode → ℂ) (k : Mode) : shearD V w k 2 = w k := by simp [shearD]

structure Shear (S R : Finset Mode) (V w : Mode → ℂ) : Prop where
  Voff : ∀ k ∉ S, V k = 0
  woff : ∀ k ∉ R, w k = 0
  Vline : ∀ k ∈ S, k 1 = 0 ∧ k 2 = 0
  wplane : ∀ k ∈ R, k 2 = 0
  Sneg : ∀ k ∈ S, -k ∈ S
  Vreal : ∀ k, V (-k) = star (V k)
  wreal : ∀ k, w (-k) = star (w k)
  Vmean : V 0 = 0
  wmean : w 0 = 0

lemma Shear.Vmode (h : Shear S R V w) {k : Mode} (hk : V k ≠ 0) : k 1 = 0 ∧ k 2 = 0 :=
  h.Vline k (by by_contra hn; exact hk (h.Voff k hn))

lemma Shear.wmode (h : Shear S R V w) {k : Mode} (hk : w k ≠ 0) : k 2 = 0 :=
  h.wplane k (by by_contra hn; exact hk (h.woff k hn))

lemma Shear.div (h : Shear S R V w) : DivFree (shearD V w) := fun k => by
  rw [Fin.sum_univ_three, shearD_0, shearD_1, shearD_2]
  have a : (k 1 : ℂ) * V k = 0 := by
    by_cases hv : V k = 0
    · rw [hv, mul_zero]
    · rw [(h.Vmode hv).1]; simp
  have b : (k 2 : ℂ) * w k = 0 := by
    by_cases hw : w k = 0
    · rw [hw, mul_zero]
    · rw [h.wmode hw]; simp
  rw [a, b]; simp

lemma Shear.real (h : Shear S R V w) : IsRealField (shearD V w) := fun k i => by
  unfold shearD
  split_ifs
  · exact h.Vreal k
  · exact h.wreal k
  · simp

lemma Shear.rapid (h : Shear S R V w) : RapidF (shearD V w) := fun i =>
  rapid_of_support (S ∪ R) fun k hk => by
    rw [Finset.mem_union, not_or] at hk
    unfold shearD
    split_ifs
    exacts [h.Voff k hk.1, h.woff k hk.2, rfl]

lemma Shear.mean (h : Shear S R V w) : shearD V w 0 = 0 := by
  funext a
  unfold shearD
  split_ifs
  exacts [h.Vmean, h.wmean, rfl]

lemma Shear.data (h : Shear S R V w) : Data (shearD V w) :=
  ⟨fun r => h.rapid.inHs r, h.div, h.real, h.mean⟩

def Lop (S : Finset Mode) (V w : Mode → ℂ) : Mode → ℂ := fun k =>
  2 * π * Complex.I * ((k 1 : ℤ) : ℂ) * ∑ j ∈ S, V j * w (k - j)

lemma Lop_plane (h : Shear S R V w) {k : Mode} (hk : k 2 ≠ 0) : Lop S V w k = 0 := by
  unfold Lop
  rw [Finset.sum_eq_zero fun j hj => ?_, mul_zero]
  have : w (k - j) = 0 := by
    by_contra hw
    have a := h.wmode hw
    rw [Pi.sub_apply, (h.Vline j hj).2, sub_zero] at a
    exact hk a
  rw [this, mul_zero]

lemma Lop_zero_mode (S : Finset Mode) (V w : Mode → ℂ) : Lop S V w 0 = 0 := by simp [Lop]

lemma nonlin_shear (h : Shear S R V w) : nonlin (shearD V w) = shearD 0 (Lop S V w) := by
  funext k a
  have sm : ∀ j : Mode, (∑ i, shearD V w j i * (((k - j) i : ℤ) : ℂ))
      = V j * (((k - j) 1 : ℤ) : ℂ) + w j * (((k - j) 2 : ℤ) : ℂ) := fun j => by
    rw [Fin.sum_univ_three, shearD_0, shearD_1, shearD_2, zero_mul, zero_add]
  unfold nonlin
  simp only [sm]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl
  · simp [shearD_0]
  · have z : ∀ j : Mode, (V j * (((k - j) 1 : ℤ) : ℂ) + w j * (((k - j) 2 : ℤ) : ℂ))
        * shearD V w (k - j) 1 = 0 := by
      intro j
      rw [shearD_1]
      by_cases hv : V (k - j) = 0
      · rw [hv, mul_zero]
      · obtain ⟨a1, a2⟩ := h.Vmode hv
        rw [a1, a2]; simp
    rw [tsum_congr z, tsum_zero, mul_zero, shearD_1]
    rfl
  · have z : ∀ j : Mode, (V j * (((k - j) 1 : ℤ) : ℂ) + w j * (((k - j) 2 : ℤ) : ℂ))
        * shearD V w (k - j) 2 = ((k 1 : ℤ) : ℂ) * (V j * w (k - j)) := by
      intro j
      rw [shearD_2]
      by_cases hw : w (k - j) = 0
      · rw [hw]; simp
      · have a2 := h.wmode hw
        by_cases hv : V j = 0
        · rw [hv, a2]; simp
        · have j1 := (h.Vmode hv).1
          have e1 : (k - j) 1 = k 1 := by rw [Pi.sub_apply, j1, sub_zero]
          rw [a2, e1]; simp; ring
    have fin : ∑' j : Mode, V j * w (k - j) = ∑ j ∈ S, V j * w (k - j) :=
      tsum_eq_sum fun j hj => by rw [h.Voff j hj, zero_mul]
    rw [tsum_congr z, tsum_mul_left, fin, shearD_2]
    unfold Lop
    ring

lemma PNL_shear (h : Shear S R V w) : lerayField (nonlin (shearD V w)) = shearD 0 (Lop S V w) := by
  rw [nonlin_shear h]
  funext k
  unfold lerayField leray
  by_cases hk : k = 0
  · rw [if_pos hk]
    funext a
    subst hk
    unfold shearD
    split_ifs <;> simp [Lop_zero_mode]
  · rw [if_neg hk]
    have z : ∑ i, ((k i : ℤ) : ℂ) * shearD 0 (Lop S V w) k i = 0 := by
      rw [Fin.sum_univ_three, shearD_0, shearD_1, shearD_2]
      by_cases h2 : k 2 = 0
      · simp [h2]
      · simp [Lop_plane h h2]
    funext a
    rw [z]; simp

lemma sco_eq (f : Field) (i j : Fin 3) (k : Mode) :
    sco f i j k = π * Complex.I * (((k i : ℤ) : ℂ) * f k j + ((k j : ℤ) : ℂ) * f k i) := by
  unfold sco dF; ring

def Planar (f : Field) : Prop := ∀ k : Mode, k 2 ≠ 0 → f k = 0

def OffDiag (f : Field) : Prop := ∀ (i : Fin 3) (k : Mode), sco f i i k = 0

lemma Shear.planar (h : Shear S R V w) : Planar (shearD V w) := fun k hk => by
  funext a
  unfold shearD
  split_ifs
  · by_contra hv; exact hk (h.Vmode hv).2
  · by_contra hw; exact hk (h.wmode hw)
  · rfl

lemma Shear.offdiag (h : Shear S R V w) : OffDiag (shearD V w) := fun i k => by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rw [sco_eq]
  rcases hi with rfl | rfl | rfl
  · rw [shearD_0]; simp
  · rw [shearD_1]
    by_cases hv : V k = 0
    · rw [hv]; simp
    · rw [(h.Vmode hv).1]; simp
  · rw [shearD_2]
    by_cases hw : w k = 0
    · rw [hw]; simp
    · rw [h.wmode hw]; simp

lemma sco_off_plane {f : Field} (pl : Planar f) {k : Mode} (hk : k 2 ≠ 0) (i j : Fin 3) : sco f i j k = 0 := by
  rw [sco_eq, pl k hk]; simp

lemma conv_planar {x y : Mode → ℂ} (hx : ∀ k : Mode, k 2 ≠ 0 → x k = 0) (hy : ∀ k : Mode, k 2 ≠ 0 → y k = 0)
    {k : Mode} (hk : k 2 ≠ 0) : cv x y k = 0 := by
  unfold Jacobs.Geometry.Discrim.conv
  have z : ∀ l : Mode, x l * y (k - l) = 0 := by
    intro l
    by_cases hl : l 2 = 0
    · have : (k - l) 2 ≠ 0 := by rw [Pi.sub_apply, hl, sub_zero]; exact hk
      rw [hy _ this, mul_zero]
    · rw [hx l hl, zero_mul]
  rw [tsum_congr z, tsum_zero]

lemma conv_zero_left (y : Mode → ℂ) (k : Mode) : cv (fun _ => 0) y k = 0 := by
  unfold Jacobs.Geometry.Discrim.conv; simp

lemma conv_zero_right (x : Mode → ℂ) (k : Mode) : cv x (fun _ => 0) k = 0 := by
  unfold Jacobs.Geometry.Discrim.conv; simp

lemma Fm_shear (h : Shear S R V w) (k : Mode) :
    Fm (shearD V w) k 2 = -(2 * (π:ℂ) ^ 3 * Complex.I) * ((k 1 : ℤ) : ℂ)
      * ∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)) := by
  set f := shearD V w with hf
  have od := h.offdiag
  have pl := h.planar
  have z00 : sco f 0 0 = fun _ => 0 := funext fun m => od 0 m
  have z11 : sco f 1 1 = fun _ => 0 := funext fun m => od 1 m
  have z22 : sco f 2 2 = fun _ => 0 := funext fun m => od 2 m
  have s01 : ∀ l : Mode, sco f 0 1 l = π * Complex.I * (((l 0 : ℤ) : ℂ) * V l) := fun l => by
    rw [sco_eq, hf, shearD_1, shearD_0, mul_zero, add_zero]
  have out : ∀ l ∉ S, sco f 0 1 l = 0 := fun l hl => by rw [s01, h.Voff l hl]; simp
  have c : ∀ y : Mode → ℂ, cv (sco f 0 1) y k = ∑ l ∈ S, sco f 0 1 l * y (k - l) := fun y => by
    unfold Jacobs.Geometry.Discrim.conv
    exact tsum_eq_sum fun l hl => by rw [out l hl, zero_mul]
  have q02 : sqS f 0 2 k = cv (sco f 0 1) (sco f 1 2) k := by
    unfold sqS
    rw [Fin.sum_univ_three, z00, z22, conv_zero_left, conv_zero_right, zero_add, add_zero]
  have q12 : sqS f 1 2 k = cv (sco f 0 1) (sco f 0 2) k := by
    unfold sqS
    rw [Fin.sum_univ_three, z11, z22, conv_zero_left, conv_zero_right, add_zero, add_zero,
      sco_symm f 1 0]
  have q22 : ((k 2 : ℤ) : ℂ) * sqS f 2 2 k = 0 := by
    by_cases hk : k 2 = 0
    · rw [hk]; simp
    · have : sqS f 2 2 k = 0 := by
        unfold sqS
        exact Finset.sum_eq_zero fun b _ =>
          conv_planar (fun m hm => sco_off_plane pl hm 2 b) (fun m hm => sco_off_plane pl hm b 2) hk
      rw [this, mul_zero]
  have e02 : ∑ l ∈ S, sco f 0 1 l * sco f 1 2 (k - l)
      = ∑ l ∈ S, (π * Complex.I) ^ 2 * ((k 1 : ℤ) : ℂ) * (((l 0 : ℤ) : ℂ) * (V l * w (k - l))) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have l1 := (h.Vline l hl).1
    have l2 := (h.Vline l hl).2
    have e1 : (k - l) 1 = k 1 := by rw [Pi.sub_apply, l1, sub_zero]
    have v0 : (((k - l) 2 : ℤ) : ℂ) * V (k - l) = 0 := by
      by_cases hv : V (k - l) = 0
      · rw [hv, mul_zero]
      · rw [(h.Vmode hv).2]; simp
    rw [s01, sco_eq f 1 2, hf, shearD_2, shearD_1, v0, add_zero, e1]
    ring
  have e12 : ∑ l ∈ S, sco f 0 1 l * sco f 0 2 (k - l)
      = ∑ l ∈ S, (π * Complex.I) ^ 2 * ((((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ))
          * (((l 0 : ℤ) : ℂ) * (V l * w (k - l)))) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [s01, sco_eq f 0 2, hf, shearD_2, shearD_0, mul_zero, add_zero, Pi.sub_apply, Int.cast_sub]
    ring
  unfold Fm
  rw [Fin.sum_univ_three, q22, add_zero, q02, q12, c, c, e02, e12]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have I3 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (2 * (π:ℂ) ^ 3 * Complex.I * ((k 1 : ℤ) : ℂ) * ((l 0 : ℤ) : ℂ)
    * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l))) * I3

lemma shear_identity (h : Shear S R V w) :
    ∑' k : Mode, ((k 1 : ℤ) : ℝ) ^ 2
        * ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
            * star (∑ m ∈ S, V m * w (k - m))).re
      = ∑' k : Mode, ((k 1 : ℤ) : ℝ) ^ 2 * ‖∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l)‖ ^ 2 := by
  set x : Mode → Mode → ℂ := fun l k => V l * w (k - l) with hx
  set P : Mode → Mode → Mode → ℝ := fun l m k => (x l k * star (x m k)).re with hP
  set U : Mode → Mode → Mode → ℝ := fun l m k => ((k 1 : ℤ) : ℝ) ^ 2
      * ((((l 0 : ℤ) : ℝ) + ((m 0 : ℤ) : ℝ)) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ))
        * P l m k) with hU
  set K : Finset Mode := (R ×ˢ S).image fun p => p.1 + p.2 with hK
  have out : ∀ k ∉ K, ∀ l ∈ S, x l k = 0 := by
    intro k hk l hl
    have : w (k - l) = 0 := by
      refine h.woff _ fun hr => hk ?_
      rw [hK, Finset.mem_image]
      exact ⟨(k - l, l), Finset.mem_product.2 ⟨hr, hl⟩, by simp⟩
    simp [hx, this]
  have sU : ∀ l ∈ S, ∀ m ∈ S, Summable (U l m) := fun l hl m _ =>
    summable_of_ne_finset_zero (s := K) fun k hk => by
      simp only [hU, hP, out k hk l hl, zero_mul, Complex.zero_re, mul_zero]
  have Psymm : ∀ l m k, P l m k = P m l k := fun l m k => by
    have : x l k * star (x m k) = star (x m k * star (x l k)) := by
      rw [star_mul' (x m k) (star (x l k)), star_star, mul_comm]
    simp only [hP]
    rw [this, Complex.star_def, Complex.conj_re]
  have anti : ∀ l ∈ S, ∀ m ∈ S, ∀ k, U (-m) (-l) (k - (l + m)) = -U l m k := by
    intro l hl m hm k
    have l1 := (h.Vline l hl).1
    have m1 := (h.Vline m hm).1
    have k1 : (k - (l + m)) 1 = k 1 := by simp [l1, m1]
    have PP : P (-m) (-l) (k - (l + m)) = P l m k := by
      have a : x (-m) (k - (l + m)) = star (V m) * w (k - l) := by
        have e : k - (l + m) - -m = k - l := by abel
        simp only [hx, h.Vreal, e]
      have b : x (-l) (k - (l + m)) = star (V l) * w (k - m) := by
        have e : k - (l + m) - -l = k - m := by abel
        simp only [hx, h.Vreal, e]
      have c : (star (V m) * w (k - l)) * star (star (V l) * w (k - m))
          = x l k * star (x m k) := by
        simp only [hx, star_mul', star_star]; ring
      simp only [hP]
      rw [a, b, c]
    simp only [hU]
    rw [k1, PP]
    have n0 : (((-m) 0 : ℤ) : ℝ) = -(((m 0 : ℤ)) : ℝ) := by simp
    have n1 : (((-l) 0 : ℤ) : ℝ) = -(((l 0 : ℤ)) : ℝ) := by simp
    have n2 : (((k - (l + m)) 0 : ℤ) : ℝ) = ((k 0 : ℤ) : ℝ) - (((l 0 : ℤ) : ℝ) + ((m 0 : ℤ) : ℝ)) := by
      simp
    rw [n0, n1, n2]
    ring
  set J : Mode → Mode → ℝ := fun l m => ∑' k, U l m k with hJ
  have Janti : ∀ l ∈ S, ∀ m ∈ S, J (-m) (-l) = -J l m := by
    intro l hl m hm
    have s := (Equiv.subRight (l + m)).tsum_eq (U (-m) (-l))
    simp only [Equiv.subRight_apply] at s
    simp only [hJ]
    rw [← s, ← tsum_neg]
    exact tsum_congr fun k => anti l hl m hm k
  have total0 : ∑ p ∈ S ×ˢ S, J p.1 p.2 = 0 := by
    have re : ∑ p ∈ S ×ˢ S, J p.1 p.2 = ∑ p ∈ S ×ˢ S, J (-p.2) (-p.1) := by
      refine Finset.sum_nbij' (fun p => (-p.2, -p.1)) (fun p => (-p.2, -p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
        exact ⟨h.Sneg _ hp.2, h.Sneg _ hp.1⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
        exact ⟨h.Sneg _ hp.2, h.Sneg _ hp.1⟩
      · intro p _; simp
      · intro p _; simp
      · intro p _; simp
    have neg : ∑ p ∈ S ×ˢ S, J (-p.2) (-p.1) = -∑ p ∈ S ×ˢ S, J p.1 p.2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_product] at hp
      exact Janti p.1 hp.1 p.2 hp.2
    linarith

  have split : ∀ k : Mode, ((k 1 : ℤ) : ℝ) ^ 2
        * ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
            * star (∑ m ∈ S, V m * w (k - m))).re
      = ((k 1 : ℤ) : ℝ) ^ 2 * ‖∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l)‖ ^ 2
        + (1/2) * ∑ l ∈ S, ∑ m ∈ S, U l m k := by
    intro k
    have A : ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
          * star (∑ m ∈ S, V m * w (k - m))).re
        = ∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ)) * P l m k := by
      rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e : ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)) * star (V m * w (k - m))
          = ((((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ)) : ℝ) : ℂ) * (x l k * star (x m k)) := by
        simp only [hx]; push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    have B : ‖∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l)‖ ^ 2
        = ∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * ((m 0 : ℤ) : ℝ) * P l m k := by
      have n : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast
      rw [n, star_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e : ((l 0 : ℤ) : ℂ) * V l * w (k - l) * star (((m 0 : ℤ) : ℂ) * V m * w (k - m))
          = ((((l 0 : ℤ) : ℝ) * ((m 0 : ℤ) : ℝ) : ℝ) : ℂ) * (x l k * star (x m k)) := by
        simp only [hx, star_mul', Complex.star_def, map_intCast]; push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [A, B]
    have swap : ∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k
        = ∑ l ∈ S, ∑ m ∈ S, ((m 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Psymm l m]; ring
    have two : ∑ l ∈ S, ∑ m ∈ S, (((l 0 : ℤ) : ℝ) + ((m 0 : ℤ) : ℝ))
          * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k
        = 2 * ∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k := by
      have split2 : ∑ l ∈ S, ∑ m ∈ S, (((l 0 : ℤ) : ℝ) + ((m 0 : ℤ) : ℝ))
              * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k
            = (∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k)
              + ∑ l ∈ S, ∑ m ∈ S, ((m 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [split2, ← swap]
      ring
    have diff : (∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ)) * P l m k)
        - (∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * ((m 0 : ℤ) : ℝ) * P l m k)
        = ∑ l ∈ S, ∑ m ∈ S, ((l 0 : ℤ) : ℝ) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    have Us : ∑ l ∈ S, ∑ m ∈ S, U l m k = ((k 1 : ℤ) : ℝ) ^ 2 * ∑ l ∈ S, ∑ m ∈ S,
        (((l 0 : ℤ) : ℝ) + ((m 0 : ℤ) : ℝ)) * (2 * ((k 0 : ℤ) : ℝ) - ((l 0 : ℤ) : ℝ) - ((m 0 : ℤ) : ℝ)) * P l m k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
    rw [Us, two, ← diff]
    ring
  have sN : Summable fun k : Mode => ((k 1 : ℤ) : ℝ) ^ 2 * ‖∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l)‖ ^ 2 :=
    summable_of_ne_finset_zero (s := K) fun k hk => by
      have : ∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l) = 0 := Finset.sum_eq_zero fun l hl => by
        have z := out k hk l hl
        simp only [hx] at z
        rw [mul_assoc, z, mul_zero]
      rw [this]; simp
  have sUU : Summable fun k => ∑ l ∈ S, ∑ m ∈ S, U l m k :=
    summable_sum fun l hl => summable_sum fun m hm => sU l hl m hm
  have z : ∑' k, ∑ l ∈ S, ∑ m ∈ S, U l m k = 0 := by
    rw [Summable.tsum_finsetSum fun l hl => summable_sum fun m hm => sU l hl m hm]
    have : ∑ l ∈ S, ∑' k, ∑ m ∈ S, U l m k = ∑ l ∈ S, ∑ m ∈ S, J l m :=
      Finset.sum_congr rfl fun l hl => Summable.tsum_finsetSum fun m hm => sU l hl m hm
    rw [this, ← Finset.sum_product']
    exact total0
  rw [tsum_congr split, sN.tsum_add (sUU.mul_left _), tsum_mul_left, z, mul_zero, add_zero]

theorem shear_N (h : Shear S R V w) :
    Npart (shearD V w) = 16 * π ^ 4 * ∑' k : Mode, ((k 1 : ℤ) : ℝ) ^ 2
      * ‖∑ l ∈ S, ((l 0 : ℤ) : ℂ) * V l * w (k - l)‖ ^ 2 := by
  set f := shearD V w with hf
  have rf := h.rapid
  obtain ⟨rg, dg, gr⟩ := PNL_class (f := f) rf h.div h.real
  unfold Npart
  rw [stretchD_eq_Fm rf rg h.div dg h.real gr]
  have term : ∀ k : Mode, ∑ j, Fm f k j * star ((-(lerayField (nonlin f))) k j)
      = ((4 * π ^ 4 * ((k 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)
        * ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
            * star (∑ m ∈ S, V m * w (k - m))) := by
    intro k
    have g : ∀ j, (-(lerayField (nonlin f))) k j = -(shearD 0 (Lop S V w) k j) := fun j => by
      rw [hf, PNL_shear h]; rfl
    have z : (0 : Mode → ℂ) k = 0 := rfl
    rw [Fin.sum_univ_three, g 0, g 1, g 2, shearD_0, shearD_1, shearD_2, z, neg_zero, star_zero, mul_zero,
      mul_zero, zero_add, zero_add, hf, Fm_shear h k]
    unfold Lop
    simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
    push_cast
    have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(4 * (π:ℂ) ^ 4 * ((k 1 : ℤ) : ℂ) ^ 2
      * (∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
      * (starRingEnd ℂ) (∑ m ∈ S, V m * w (k - m)))) * I2
  rw [tsum_congr term, Complex.re_tsum]
  · have e : ∀ k : Mode, (((4 * π ^ 4 * ((k 1 : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)
          * ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
              * star (∑ m ∈ S, V m * w (k - m)))).re
        = (4 * π ^ 4) * (((k 1 : ℤ) : ℝ) ^ 2
          * ((∑ l ∈ S, ((l 0 : ℤ) : ℂ) * (2 * ((k 0 : ℤ) : ℂ) - ((l 0 : ℤ) : ℂ)) * (V l * w (k - l)))
              * star (∑ m ∈ S, V m * w (k - m))).re) := fun k => by
      rw [Complex.re_ofReal_mul]; ring
    rw [tsum_congr e, tsum_mul_left, shear_identity h]
    ring
  · refine summable_of_ne_finset_zero (s := (R ×ˢ S).image fun p => p.1 + p.2) fun k hk => ?_
    have : ∑ m ∈ S, V m * w (k - m) = 0 := Finset.sum_eq_zero fun m hm => by
      have : w (k - m) = 0 := by
        refine h.woff _ fun hr => hk ?_
        rw [Finset.mem_image]
        exact ⟨(k - m, m), Finset.mem_product.2 ⟨hr, hm⟩, by simp⟩
      rw [this, mul_zero]
    rw [this, star_zero, mul_zero, mul_zero]

theorem shear_N_nonneg (h : Shear S R V w) : 0 ≤ Npart (shearD V w) := by
  rw [shear_N h]
  exact mul_nonneg (by positivity) (tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma ofReal_Sm (h3 : InHs 3 f) (hr : IsRealField f) (i j : Fin 3) (p : R3) :
    ((Sm f i j p : ℝ) : ℂ) = ser (sco f i j) p := by
  have im := Jacobs.Geometry.Periodic.ser_real (Jacobs.Geometry.Periodic.real_sco hr i j) p
  rw [Jacobs.Geometry.Periodic.Sm_eq h3]
  exact Complex.ext (by simp) (by simp [im])

lemma Sm_diag (h3 : InHs 3 f) (od : OffDiag f) (i : Fin 3) (p : R3) : Sm f i i p = 0 := by
  have z : sco f i i = fun _ => 0 := funext fun k => od i k
  rw [Jacobs.Geometry.Periodic.Sm_eq h3, z]
  unfold ser
  simp

lemma det_offdiag (h3 : InHs 3 f) (od : OffDiag f) (p : R3) :
    (Matrix.of fun i j => Sm f i j p).det = 2 * (Sm f 0 1 p * Sm f 0 2 p * Sm f 1 2 p) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Sm_diag h3 od]
  rw [Sm_symm f 1 0, Sm_symm f 2 0, Sm_symm f 2 1]
  ring

theorem offdiag_stretching (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (od : OffDiag f) :
    stretching f = -8 * (∑' q : Mode × Mode,
      sco f 0 1 q.1 * sco f 0 2 q.2 * sco f 1 2 (-(q.1 + q.2))).re := by
  have i3 : ∫ p, (((Sm f 0 1 p * Sm f 0 2 p * Sm f 1 2 p : ℝ)) : ℂ) ∂box
      = ∑' q : Mode × Mode, sco f 0 1 q.1 * sco f 0 2 q.2 * sco f 1 2 (-(q.1 + q.2)) := by
    rw [← Jacobs.Geometry.Periodic.int_ser3 (Jacobs.Geometry.Periodic.summ_sco h3 0 1)
      (Jacobs.Geometry.Periodic.summ_sco h3 0 2) (Jacobs.Geometry.Periodic.summ_sco h3 1 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show (((Sm f 0 1 p * Sm f 0 2 p * Sm f 1 2 p : ℝ)) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_Sm h3 hr, ofReal_Sm h3 hr, ofReal_Sm h3 hr]
  rw [integral_complex_ofReal] at i3
  have re := congrArg Complex.re i3
  rw [Complex.ofReal_re] at re
  rw [Jacobs.Geometry.Periodic.stretching_eq_det h3 hd hr]
  simp only [det_offdiag h3 od]
  rw [integral_const_mul, re]
  ring

def refl (k : Mode) : Mode := ![-(k 0), k 1, k 2]

lemma refl_refl (k : Mode) : refl (refl k) = k := by
  funext i; fin_cases i <;> simp [refl]

def reflE : Mode ≃ Mode := ⟨refl, refl, refl_refl, refl_refl⟩

lemma refl_neg_add (p q : Mode) : -(refl p + refl q) = refl (-(p + q)) := by
  funext i; fin_cases i <;> simp [refl] <;> ring

def Mirror (f : Field) : Prop :=
  ∀ k, f (refl k) 0 = f k 0 ∧ f (refl k) 1 = -(f k 1) ∧ f (refl k) 2 = f k 2

theorem mirror_zero (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (od : OffDiag f) (pl : Planar f)
    (mi : Mirror f) : stretching f = 0 := by
  have r0 : ∀ k : Mode, refl k 0 = -(k 0) := fun k => rfl
  have r1 : ∀ k : Mode, refl k 1 = k 1 := fun k => rfl
  have r2 : ∀ k : Mode, refl k 2 = k 2 := fun k => rfl
  have z : ∀ (k : Mode) (a : Fin 3), ((k 2 : ℤ) : ℂ) * f k a = 0 := fun k a => by
    by_cases hk : k 2 = 0
    · rw [hk]; simp
    · rw [pl k hk]; simp
  have e01 : ∀ k, sco f 0 1 (refl k) = sco f 0 1 k := fun k => by
    rw [sco_eq, sco_eq, r0, r1, (mi k).1, (mi k).2.1, Int.cast_neg]; ring
  have e02 : ∀ k, sco f 0 2 (refl k) = -(sco f 0 2 k) := fun k => by
    rw [sco_eq, sco_eq, r0, r2, (mi k).1, (mi k).2.2, Int.cast_neg, z]; ring
  have e12 : ∀ k, sco f 1 2 (refl k) = sco f 1 2 k := fun k => by
    rw [sco_eq, sco_eq, r1, r2, (mi k).2.1, (mi k).2.2, mul_neg, z]; ring
  set F : Mode × Mode → ℂ := fun q => sco f 0 1 q.1 * sco f 0 2 q.2 * sco f 1 2 (-(q.1 + q.2)) with hF
  have odd : ∀ q, F ((reflE.prodCongr reflE) q) = -(F q) := fun q => by
    have a : (reflE.prodCongr reflE) q = (refl q.1, refl q.2) := rfl
    simp only [hF, a]
    rw [refl_neg_add, e01, e02, e12]; ring
  have s := (reflE.prodCongr reflE).tsum_eq F
  rw [tsum_congr odd, tsum_neg] at s
  have zero : ∑' q, F q = 0 := neg_eq_self.1 s
  rw [offdiag_stretching h3 hd hr od]
  change -8 * (∑' q, F q).re = 0
  rw [zero]; simp

theorem stretching_le (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (od : OffDiag f) :
    |stretching f| ≤ (∑' k, ‖sco f 0 1 k‖) * gradSq f := by
  set A : ℝ := ∑' k, ‖sco f 0 1 k‖ with hA
  have A0 : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have rap : ∀ i j, Continuous (Sm f i j) := fun i j => by
    have c := Jacobs.Geometry.Periodic.cont_ser (Jacobs.Geometry.Periodic.summ_sco h3 i j)
    have e : Sm f i j = fun p => (ser (sco f i j) p).re := funext fun p => Jacobs.Geometry.Periodic.Sm_eq h3 i j p
    rw [e]; exact Complex.continuous_re.comp c
  have small : ∀ p, |Sm f 0 1 p| ≤ A := fun p => by
    have n := Jacobs.Geometry.Periodic.norm_ser_le (Jacobs.Geometry.Periodic.summ_sco h3 0 1) p
    rw [← ofReal_Sm h3 hr, Complex.norm_real, Real.norm_eq_abs] at n
    exact n
  have i1 : Integrable (fun p => Sm f 0 2 p ^ 2) box :=
    Jacobs.Geometry.Periodic.integrable_box _ ((rap 0 2).pow 2)
  have i2 : Integrable (fun p => Sm f 1 2 p ^ 2) box :=
    Jacobs.Geometry.Periodic.integrable_box _ ((rap 1 2).pow 2)
  set B := ∫ p, Sm f 0 2 p ^ 2 ∂box with hB
  set C := ∫ p, Sm f 1 2 p ^ 2 ∂box with hC
  have quarter : B + C ≤ gradSq f / 4 := by
    have g := Jacobs.Geometry.Periodic.grad_strain h3 hd hr
    have nn : ∀ i j, 0 ≤ ∫ p, Sm f i j p ^ 2 ∂box := fun i j => integral_nonneg fun p => sq_nonneg _
    have s20 : (fun p => Sm f 2 0 p ^ 2) = fun p => Sm f 0 2 p ^ 2 := funext fun p => by rw [Sm_symm f 2 0]
    have s21 : (fun p => Sm f 2 1 p ^ 2) = fun p => Sm f 1 2 p ^ 2 := funext fun p => by rw [Sm_symm f 2 1]
    simp only [Fin.sum_univ_three] at g
    rw [s20, s21] at g
    have := nn 0 0
    have := nn 1 1
    have := nn 2 2
    have := nn 0 1
    have := nn 1 0
    linarith
  have pt : ∀ p, ‖Sm f 0 1 p * Sm f 0 2 p * Sm f 1 2 p‖ ≤ (A / 2) * (Sm f 0 2 p ^ 2 + Sm f 1 2 p ^ 2) := by
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have two : |Sm f 0 2 p| * |Sm f 1 2 p| ≤ (Sm f 0 2 p ^ 2 + Sm f 1 2 p ^ 2) / 2 := by
      have := two_mul_le_add_sq (|Sm f 0 2 p|) (|Sm f 1 2 p|)
      rw [sq_abs, sq_abs] at this
      linarith
    calc |Sm f 0 1 p| * |Sm f 0 2 p| * |Sm f 1 2 p|
        = |Sm f 0 1 p| * (|Sm f 0 2 p| * |Sm f 1 2 p|) := by ring
      _ ≤ A * ((Sm f 0 2 p ^ 2 + Sm f 1 2 p ^ 2) / 2) :=
          mul_le_mul (small p) two (mul_nonneg (abs_nonneg _) (abs_nonneg _)) A0
      _ = (A / 2) * (Sm f 0 2 p ^ 2 + Sm f 1 2 p ^ 2) := by ring
  have bound : ‖∫ p, Sm f 0 1 p * Sm f 0 2 p * Sm f 1 2 p ∂box‖ ≤ (A / 2) * (B + C) := by
    have := norm_integral_le_of_norm_le ((i1.add i2).const_mul (A / 2)) (Filter.Eventually.of_forall pt)
    simp only [Pi.add_apply] at this
    rwa [integral_const_mul, integral_add i1 i2] at this
  rw [Jacobs.Geometry.Periodic.stretching_eq_det h3 hd hr]
  simp only [det_offdiag h3 od]
  rw [integral_const_mul, abs_mul, abs_mul]
  rw [Real.norm_eq_abs] at bound
  have e4 : |(-4 : ℝ)| = 4 := by norm_num
  have e2 : |(2 : ℝ)| = 2 := by norm_num
  rw [e4, e2]
  have := mul_le_mul_of_nonneg_left quarter (show 0 ≤ A / 2 by linarith)
  linarith

end Jacobs.Geometry.Duration

end
