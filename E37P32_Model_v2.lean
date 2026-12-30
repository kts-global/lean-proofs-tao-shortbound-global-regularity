import E37P32_Rate_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Periodic (dF sco ser Sm box R3 ec)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Discrim

def sqS (f : Field) (i j : Fin 3) : Mode → ℂ := fun k => ∑ b, conv (sco f i b) (sco f b j) k

def Fm (f : Field) : Field := fun k j => (2 * π * Complex.I) * ∑ i, ((k i : ℤ) : ℂ) * sqS f i j k

def gM (f : Field) : Field := fun k j => (4/3 : ℂ) * leray k (Fm f k) j / (waveSq k : ℂ)

def gD (ν : ℝ) (f : Field) : Field := fun k j => -((ν * waveSq k : ℝ) : ℂ) * f k j

def gB (ν : ℝ) (f : Field) : Field := vel ν f - gM f - gD ν f

def pr (a b : Field) (k : Mode) : ℝ := (∑ j, a k j * star (b k j)).re

def ip (a b : Field) : ℝ := ∑' k, waveSq k * pr a b k

def Mpart (f : Field) : ℝ := 3 * ip (gM f) (gM f)

def Phi (ν : ℝ) (f : Field) : ℝ := stretching f - (3/2) * ν * lapSq f

variable {f g a b c : Field} {ν : ℝ}

lemma RapidF.toDec (hf : RapidF f) (N : ℕ) : ∃ C, DecF N C f := by
  choose C hC using fun i => hf i N
  refine ⟨∑ i, C i, fun i k => (hC i k).trans ?_⟩
  exact Finset.single_le_sum (fun j _ => (hC j).nn) (Finset.mem_univ i)

lemma DecF.rapid {N : ℕ} (h : ∀ N : ℕ, ∃ C, DecF N C f) : RapidF f := fun i N => by
  obtain ⟨C, hC⟩ := h N
  exact ⟨C, hC i⟩

lemma RapidF.add (ha : RapidF a) (hb : RapidF b) : RapidF (a + b) := fun i => (ha i).add (hb i)
lemma RapidF.sub (ha : RapidF a) (hb : RapidF b) : RapidF (a - b) := fun i => (ha i).sub (hb i)
lemma RapidF.smul (ha : RapidF a) (z : ℂ) : RapidF (z • a) := fun i => (ha i).const_mul z

lemma rapid_dF (hf : RapidF f) (i j : Fin 3) : Rapid (fun k => dF i f k j) := by
  refine (((hf j).coord i).const_mul (2 * π * Complex.I)).of_le (c := 1) zero_le_one fun k => ?_
  rw [one_mul]
  refine le_of_eq (congrArg _ ?_)
  unfold dF; ring

lemma rapid_sco (hf : RapidF f) (i j : Fin 3) : Rapid (sco f i j) := by
  refine (((rapid_dF hf i j).add (rapid_dF hf j i)).const_mul (1/2)).of_le (c := 1) zero_le_one fun k => ?_
  rw [one_mul]
  refine le_of_eq (congrArg _ ?_)
  unfold sco; ring

lemma rapid_sum3 {h : Fin 3 → Mode → ℂ} (hh : ∀ i, Rapid (h i)) : Rapid (fun k => ∑ i, h i k) := by
  have e : (fun k => ∑ i, h i k) = fun k => h 0 k + h 1 k + h 2 k := funext fun k => Fin.sum_univ_three _
  rw [e]
  exact ((hh 0).add (hh 1)).add (hh 2)

lemma rapid_sqS (hf : RapidF f) (i j : Fin 3) : Rapid (sqS f i j) :=
  rapid_sum3 (h := fun b => conv (sco f i b) (sco f b j)) fun b => (rapid_sco hf i b).conv (rapid_sco hf b j)

lemma rapid_Fm (hf : RapidF f) : RapidF (Fm f) := fun j =>
  (rapid_sum3 (h := fun i k => ((k i : ℤ) : ℂ) * sqS f i j k) fun i => (rapid_sqS hf i j).coord i).const_mul _

lemma rapid_PF (hf : RapidF f) : RapidF (lerayField (Fm f)) := by
  refine DecF.rapid (N := 0) fun N => ?_
  obtain ⟨C, hC⟩ := (rapid_Fm hf).toDec N
  exact ⟨_, leray_dec hC⟩

lemma one_le_waveSq {k : Mode} (hk : k ≠ 0) : 1 ≤ waveSq k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    exact hk (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have h0 : (1:ℤ) ≤ (k i) ^ 2 := by
    have : 0 < (k i) ^ 2 := by positivity
    omega
  have h1 : (1:ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h0
  have h2 : (1:ℝ) ≤ modeSq k :=
    h1.trans (Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  unfold waveSq
  have p : (1:ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith

lemma waveSq_zero0 : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]

lemma leray_zero0 (w : Vec) : leray (0 : Mode) w = 0 := by unfold leray; rw [if_pos rfl]

lemma rapid_gM (hf : RapidF f) : RapidF (gM f) := fun j => by
  refine (rapid_PF hf j).of_le (c := 4/3) (by norm_num) fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have : gM f 0 j = 0 := by unfold gM; rw [leray_zero0]; simp
    rw [this, norm_zero]; positivity
  · have w := one_le_waveSq hk
    have e : ‖gM f k j‖ = (4/3) * ‖lerayField (Fm f) k j‖ / waveSq k := by
      unfold gM lerayField
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans w)]
      norm_num
    rw [e]
    exact div_le_self (by positivity) w

lemma leray_div (k : Mode) (w : Vec) : ∑ i, ((k i : ℤ) : ℂ) * leray k w i = 0 := by
  unfold leray
  split_ifs with hk
  · simp
  · have m : ((modeSq k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (modeSq_pos hk).ne'
    have s : ∑ i : Fin 3, ((k i : ℤ) : ℂ) * ((k i : ℤ) : ℂ) = ((modeSq k : ℝ) : ℂ) := by
      unfold modeSq; push_cast; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e : ∀ x : ℂ, ∑ i : Fin 3, ((k i : ℤ) : ℂ) * (x * ((k i : ℤ) : ℂ)) = x * ((modeSq k : ℝ) : ℂ) := fun x => by
      rw [← s, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, div_mul_cancel₀ _ m, sub_self]

lemma leray_star (k : Mode) (w w' : Vec) (h : ∀ i, w' i = star (w i)) (a : Fin 3) :
    leray (-k) w' a = star (leray k w a) := by
  unfold leray
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    rw [if_neg hk, if_neg hk']
    have m : modeSq (-k) = modeSq k := by simp [modeSq]
    have s : ∑ i, (((-k) i : ℤ) : ℂ) * w' i = -star (∑ i, ((k i : ℤ) : ℂ) * w i) := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h i, star_mul', Pi.neg_apply]; push_cast; simp
    rw [m, s, h a, star_sub, star_mul', star_div₀]
    simp only [Pi.neg_apply, Int.cast_neg, Complex.star_def, Complex.conj_ofReal, map_intCast]
    ring

lemma conv_star {x y : Mode → ℂ} (hx : ∀ k, x (-k) = star (x k)) (hy : ∀ k, y (-k) = star (y k)) (k : Mode) :
    conv x y (-k) = star (conv x y k) := by
  unfold conv
  rw [tsum_star, ← (Equiv.neg Mode).tsum_eq fun l => x l * y (-k - l)]
  refine tsum_congr fun l => ?_
  have e : -k - (Equiv.neg Mode) l = -(k - l) := by
    rw [Equiv.neg_apply]; abel
  rw [e, Equiv.neg_apply, hx, hy, star_mul']

lemma real_sqS (rf : IsRealField f) (i j : Fin 3) (k : Mode) : sqS f i j (-k) = star (sqS f i j k) := by
  unfold sqS
  rw [star_sum]
  exact Finset.sum_congr rfl fun b _ =>
    conv_star (Jacobs.Geometry.Periodic.real_sco rf i b) (Jacobs.Geometry.Periodic.real_sco rf b j) k

lemma real_Fm (rf : IsRealField f) : IsRealField (Fm f) := fun k j => by
  have e : ∑ i, (((-k) i : ℤ) : ℂ) * sqS f i j (-k) = -star (∑ i, ((k i : ℤ) : ℂ) * sqS f i j k) := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_sqS rf, star_mul', Pi.neg_apply]; push_cast; simp
  show (2 * π * Complex.I) * _ = star ((2 * π * Complex.I) * _)
  rw [e, star_mul']
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma waveSq_neg0 (k : Mode) : waveSq (-k) = waveSq k := by simp [waveSq, modeSq]

lemma real_gM (rf : IsRealField f) : IsRealField (gM f) := fun k j => by
  have h := leray_star k (Fm f k) (Fm f (-k)) (fun i => real_Fm rf k i) j
  show (4/3 : ℂ) * leray (-k) (Fm f (-k)) j / (waveSq (-k) : ℂ) = star ((4/3 : ℂ) * leray k (Fm f k) j / (waveSq k : ℂ))
  rw [h, waveSq_neg0, star_div₀, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal, map_div₀, map_ofNat]

lemma div_gM (f : Field) : DivFree (gM f) := fun k => by
  have e : ∑ i, (k i : ℂ) * gM f k i = (4/3 : ℂ) / (waveSq k : ℂ) * ∑ i, (k i : ℂ) * leray k (Fm f k) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold gM; ring
  rw [e, leray_div, mul_zero]

lemma real_gD (rf : IsRealField f) (ν : ℝ) : IsRealField (gD ν f) := fun k j => by
  show -((ν * waveSq (-k) : ℝ) : ℂ) * f (-k) j = star (-((ν * waveSq k : ℝ) : ℂ) * f k j)
  rw [waveSq_neg0, rf, star_mul', star_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma div_gD (df : DivFree f) (ν : ℝ) : DivFree (gD ν f) := fun k => by
  have e : ∑ i, (k i : ℂ) * gD ν f k i = -((ν * waveSq k : ℝ) : ℂ) * ∑ i, (k i : ℂ) * f k i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold gD; ring
  rw [e, df k, mul_zero]

lemma rapid_gD (hf : RapidF f) (ν : ℝ) : RapidF (gD ν f) := fun j N => by
  obtain ⟨C, hC⟩ := hf j (N+1)
  refine ⟨|ν| * (4 * π ^ 2) * C, fun k => ?_⟩
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  have w0 : 0 ≤ waveSq k := by unfold waveSq; have := modeSq_nn0 k; positivity
  have w : waveSq k ≤ 4 * π ^ 2 * bw k := by
    unfold waveSq bw; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  show bw k ^ N * ‖-((ν * waveSq k : ℝ) : ℂ) * f k j‖ ≤ _
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg w0]
  calc bw k ^ N * (|ν| * waveSq k * ‖f k j‖) ≤ bw k ^ N * (|ν| * (4 * π ^ 2 * bw k) * ‖f k j‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (abs_nonneg _))
          (norm_nonneg _)) p
    _ = |ν| * (4 * π ^ 2) * (bw k ^ (N+1) * ‖f k j‖) := by ring
    _ ≤ |ν| * (4 * π ^ 2) * C := mul_le_mul_of_nonneg_left (hC k) (by positivity)

lemma rapid_vel (hf : RapidF f) (hν : 0 ≤ ν) : RapidF (vel ν f) := by
  refine DecF.rapid (N := 0) fun N => ?_
  obtain ⟨C, hC⟩ := hf.toDec (N+4)
  exact ⟨_, vel_dec hν hC⟩

lemma real_nonlin (rf : IsRealField f) : IsRealField (nonlin f) := fun k a => by
  unfold nonlin
  rw [← (Equiv.neg Mode).tsum_eq fun j => (∑ i, f j i * (((-k - j) i : ℤ) : ℂ)) * f (-k - j) a]
  have e : ∀ l : Mode, (∑ i, f ((Equiv.neg Mode) l) i * (((-k - (Equiv.neg Mode) l) i : ℤ) : ℂ))
        * f (-k - (Equiv.neg Mode) l) a
      = -star ((∑ i, f l i * (((k - l) i : ℤ) : ℂ)) * f (k - l) a) := by
    intro l
    have e1 : -k - (Equiv.neg Mode) l = -(k - l) := by rw [Equiv.neg_apply]; abel
    rw [e1, Equiv.neg_apply, rf (k - l) a, star_mul', star_sum, ← neg_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rf l i, star_mul', Pi.neg_apply]; push_cast; simp; ring
  rw [tsum_congr e, tsum_neg, ← tsum_star, star_mul']
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma real_vel (rf : IsRealField f) (ν : ℝ) : IsRealField (vel ν f) := fun k a => by
  have h := leray_star k (nonlin f k) (nonlin f (-k)) (fun i => real_nonlin rf k i) a
  show -((ν * waveSq (-k) : ℝ) : ℂ) * f (-k) a - leray (-k) (nonlin f (-k)) a
    = star (-((ν * waveSq k : ℝ) : ℂ) * f k a - leray k (nonlin f k) a)
  rw [h, waveSq_neg0, rf, star_sub, star_mul', star_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma div_vel (df : DivFree f) (ν : ℝ) : DivFree (vel ν f) := fun k => by
  have e : ∑ i, (k i : ℂ) * vel ν f k i = -((ν * waveSq k : ℝ) : ℂ) * (∑ i, (k i : ℂ) * f k i)
      - ∑ i, (k i : ℂ) * leray k (nonlin f k) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold vel lerayField; ring
  rw [e, df k, leray_div, mul_zero, sub_zero]

lemma real_sub (ha : IsRealField a) (hb : IsRealField b) : IsRealField (a - b) := fun k i => by
  simp only [Pi.sub_apply, ha k i, hb k i, star_sub]

lemma div_sub (ha : DivFree a) (hb : DivFree b) : DivFree (a - b) := fun k => by
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha k, hb k, sub_self]

lemma real_add0 (ha : IsRealField a) (hb : IsRealField b) : IsRealField (a + b) := fun k i => by
  simp only [Pi.add_apply, ha k i, hb k i, star_add]

lemma div_add0 (ha : DivFree a) (hb : DivFree b) : DivFree (a + b) := fun k => by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha k, hb k, add_zero]

lemma summ_ip (ha : RapidF a) (hb : RapidF b) : Summable fun k => waveSq k * pr a b k := by
  obtain ⟨C, hC⟩ := ha.toDec 1
  have s : Summable fun k => 4 * π ^ 2 * ∑ j, C * ‖b k j‖ :=
    (summable_sum fun j _ => ((hb j).summable.mul_left C)).mul_left _
  refine Summable.of_norm_bounded s fun k => ?_
  have w0 : 0 ≤ waveSq k := by unfold waveSq; have := modeSq_nn0 k; positivity
  have w : waveSq k ≤ 4 * π ^ 2 * bw k := by
    unfold waveSq bw; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : |pr a b k| ≤ ∑ j, ‖a k j‖ * ‖b k j‖ := by
    unfold pr
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg w0]
  refine (mul_le_mul w h1 (abs_nonneg _) (by have := bw_pos k; positivity)).trans ?_
  rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  have h2 : bw k * ‖a k j‖ ≤ C := by simpa using hC j k
  calc bw k * (‖a k j‖ * ‖b k j‖) = (bw k * ‖a k j‖) * ‖b k j‖ := by ring
    _ ≤ C * ‖b k j‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

lemma pr_comm (a b : Field) (k : Mode) : pr a b k = pr b a k := by
  unfold pr
  rw [← Complex.conj_re, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

lemma ip_comm (a b : Field) : ip a b = ip b a := tsum_congr fun k => by rw [pr_comm]

lemma pr_add_right (a b c : Field) (k : Mode) : pr a (b + c) k = pr a b k + pr a c k := by
  unfold pr
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Pi.add_apply, star_add, mul_add]

lemma ip_add_right (ha : RapidF a) (hb : RapidF b) (hc : RapidF c) : ip a (b + c) = ip a b + ip a c := by
  unfold ip
  rw [← (summ_ip ha hb).tsum_add (summ_ip ha hc)]
  exact tsum_congr fun k => by rw [pr_add_right, mul_add]

lemma ip_add_left (ha : RapidF a) (hb : RapidF b) (hc : RapidF c) : ip (b + c) a = ip b a + ip c a := by
  rw [ip_comm, ip_add_right ha hb hc, ip_comm a b, ip_comm a c]

lemma ip_smul_right (a b : Field) (r : ℝ) : ip a ((r : ℂ) • b) = r * ip a b := by
  unfold ip
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : pr a ((r : ℂ) • b) k = r * pr a b k := by
    unfold pr
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h]; ring

lemma ip_self_nonneg (a : Field) : 0 ≤ ip a a := by
  refine tsum_nonneg fun k => mul_nonneg (by unfold waveSq; have := modeSq_nn0 k; positivity) ?_
  unfold pr
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast
  positivity

lemma Mpart_nonneg (f : Field) : 0 ≤ Mpart f := mul_nonneg (by norm_num) (ip_self_nonneg _)

lemma conv_comm0 (x y : Mode → ℂ) (k : Mode) : conv x y k = conv y x k := by
  unfold conv
  rw [← (Equiv.subLeft k).tsum_eq fun l => x l * y (k - l)]
  refine tsum_congr fun l => ?_
  have e : k - (Equiv.subLeft k) l = l := by rw [Equiv.subLeft_apply]; abel
  rw [e, Equiv.subLeft_apply, mul_comm]

lemma sco_symm (f : Field) (i j : Fin 3) : sco f i j = sco f j i := funext fun k => by
  unfold sco; rw [add_comm]

lemma sqS_symm (f : Field) (i j : Fin 3) (k : Mode) : sqS f i j k = sqS f j i k := by
  unfold sqS
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conv_comm0, sco_symm f b j, sco_symm f i b]

lemma star_sco (g : Field) (i j : Fin 3) (k : Mode) :
    star (sco g i j k) = -(π * Complex.I) * (((k i : ℤ) : ℂ) * star (g k j) + ((k j : ℤ) : ℂ) * star (g k i)) := by
  unfold sco dF
  simp only [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  ring

lemma mode_pair (f g : Field) (k : Mode) :
    ∑ i, ∑ b, ∑ j, conv (sco f i b) (sco f b j) k * star (sco g j i k) = -∑ j, Fm f k j * star (g k j) := by
  have swap : ∑ i, ∑ b, ∑ j, conv (sco f i b) (sco f b j) k * star (sco g j i k)
      = ∑ i, ∑ j, sqS f i j k * star (sco g j i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by unfold sqS; rw [Finset.sum_mul]
  rw [swap]
  simp only [star_sco, Fm, Fin.sum_univ_three]
  rw [sqS_symm f 1 0, sqS_symm f 2 0, sqS_symm f 2 1]
  ring

lemma ser_line {x y : Mode → ℂ} (hx : Rapid x) (hy : Rapid y) (r : ℝ) (p : R3) :
    ser (fun k => x k + (r:ℂ) * y k) p = ser x p + (r:ℂ) * ser y p := by
  unfold ser
  rw [← tsum_mul_left, ← Summable.tsum_add (Jacobs.Geometry.Periodic.summ_ser hx.summable p).of_norm
    ((Jacobs.Geometry.Periodic.summ_ser hy.summable p).of_norm.mul_left _)]
  exact tsum_congr fun k => by ring

lemma cont_Sm0 (hf : RapidF f) (i j : Fin 3) : Continuous (Sm f i j) := by
  have e : Sm f i j = fun p => (ser (sco f i j) p).re :=
    funext fun p => Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3) i j p
  rw [e]
  exact Complex.continuous_re.comp (Jacobs.Geometry.Periodic.cont_ser (rapid_sco hf i j).summable)

lemma Sm_symm (f : Field) (i j : Fin 3) (p : R3) : Sm f i j p = Sm f j i p := by
  unfold Jacobs.Geometry.Periodic.Sm; ring

lemma Sm_trace (hf : RapidF f) (df : DivFree f) (p : R3) : Sm f 0 0 p + Sm f 1 1 p + Sm f 2 2 p = 0 := by
  have h : ser (sco f 0 0) p + ser (sco f 1 1) p + ser (sco f 2 2) p = 0 := by
    have s := fun i => (Jacobs.Geometry.Periodic.summ_ser (rapid_sco hf i i).summable p).of_norm
    unfold ser
    rw [← Summable.tsum_add (s 0) (s 1), ← Summable.tsum_add ((s 0).add (s 1)) (s 2)]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    have h0 := df k
    rw [Fin.sum_univ_three] at h0
    unfold sco dF
    linear_combination (2 * (π:ℂ) * Complex.I * ec k p) * h0
  rw [Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3), Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3),
    Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3), ← Complex.add_re, ← Complex.add_re, h, Complex.zero_re]

lemma det_line (A B : Fin 3 → Fin 3 → ℝ) (As : ∀ i j, A i j = A j i) (Bs : ∀ i j, B i j = B j i)
    (At : A 0 0 + A 1 1 + A 2 2 = 0) (Bt : B 0 0 + B 1 1 + B 2 2 = 0) (r : ℝ) :
    (Matrix.of fun i j => A i j + r * B i j).det = (Matrix.of fun i j => A i j).det
      + r * (∑ i, ∑ b, ∑ j, A i b * A b j * B j i) + r ^ 2 * (∑ i, ∑ b, ∑ j, B i b * B b j * A j i)
      + r ^ 3 * (Matrix.of fun i j => B i j).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three]
  have a22 : A 2 2 = -A 0 0 - A 1 1 := by linarith
  have b22 : B 2 2 = -B 0 0 - B 1 1 := by linarith
  rw [As 1 0, As 2 0, As 2 1, Bs 1 0, Bs 2 0, Bs 2 1, a22, b22]
  ring

lemma tsum_conv3 {x y z : Mode → ℂ} (hx : Rapid x) (hy : Rapid y) (hz : Rapid z) :
    ∑' q : Mode × Mode, x q.1 * y q.2 * z (-(q.1 + q.2)) = ∑' k, conv x y k * z (-k) := by
  set e : Mode × Mode ≃ Mode × Mode :=
    { toFun := fun p => (p.2, p.1 - p.2), invFun := fun q => (q.1 + q.2, q.1),
      left_inv := fun p => by ext <;> simp, right_inv := fun q => by ext <;> simp } with he
  have s := Jacobs.Geometry.Periodic.summ3 hx.summable hy.summable hz.summable
  have s' : Summable fun p : Mode × Mode => x p.2 * y (p.1 - p.2) * z (-p.1) := by
    refine ((Equiv.summable_iff e).2 s).congr fun p => ?_
    show x p.2 * y (p.1 - p.2) * z (-(p.2 + (p.1 - p.2))) = _
    rw [add_sub_cancel]
  have t : ∑' q : Mode × Mode, x q.1 * y q.2 * z (-(q.1 + q.2))
      = ∑' p : Mode × Mode, x p.2 * y (p.1 - p.2) * z (-p.1) := by
    rw [← e.tsum_eq fun q => x q.1 * y q.2 * z (-(q.1 + q.2))]
    refine tsum_congr fun p => ?_
    show x p.2 * y (p.1 - p.2) * z (-(p.2 + (p.1 - p.2))) = _
    rw [add_sub_cancel]
  rw [t, s'.tsum_prod]
  refine tsum_congr fun k => ?_
  show ∑' l, x l * y (k - l) * z (-k) = _
  rw [tsum_mul_right]
  rfl

theorem stretchD_eq_Fm (hf : RapidF f) (hg : RapidF g) (df : DivFree f) (dg : DivFree g)
    (rf : IsRealField f) (rg : IsRealField g) :
    stretchD f g = 4 * (∑' k, ∑ j, Fm f k j * star (g k j)).re := by
  set w : ℝ → Field := fun r k a => f k a + (r:ℂ) * g k a with hw
  have wr : ∀ r, RapidF (w r) := fun r i => (hf i).add ((hg i).const_mul _)
  have wd : ∀ r, DivFree (w r) := fun r k => by
    have e : ∑ i, (k i : ℂ) * w r k i = (∑ i, (k i : ℂ) * f k i) + (r:ℂ) * ∑ i, (k i : ℂ) * g k i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hw]; ring
    rw [e, df k, dg k, mul_zero, add_zero]
  have wre : ∀ r, IsRealField (w r) := fun r k a => by
    simp only [hw, rf k a, rg k a, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  have w0 : w 0 = f := by
    funext k a; simp [hw]

  obtain ⟨Cf, hCf⟩ := hf.toDec 4
  obtain ⟨Cg, hCg⟩ := hg.toDec 4
  have Cf0 : 0 ≤ Cf := (hCf 0).nn
  have Cg0 : 0 ≤ Cg := (hCg 0).nn
  have d1 : HasDerivAt (fun r => stretching (w r)) (stretchD (w 0) g) 0 := by
    refine stretching_hasDerivAt_gen (u := w) (v := fun _ => g) (C := Cf + Cg) (lo := -1) (hi := 1) (s := 0)
      (by constructor <;> norm_num) (fun r _ k a => ?_) (fun r hr i k => ?_)
      (fun r _ i k => (hCg i k).trans (le_add_of_nonneg_left Cf0))
    · have h := ((hasDerivAt_id' r).ofReal_comp.mul_const (g k a)).const_add (f k a)
      simpa [hw] using h
    · have p : 0 ≤ bw k ^ 4 := pow_nonneg (bw_pos k).le _
      have rb : ‖(r:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hr.1.le, hr.2.le⟩
      have h1 : ‖w r k i‖ ≤ ‖f k i‖ + ‖g k i‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) rb
      refine (mul_le_mul_of_nonneg_left h1 p).trans ?_
      rw [mul_add]; exact add_le_add (hCf i k) (hCg i k)
  rw [w0] at d1

  set c1 : R3 → ℝ := fun p => ∑ i, ∑ b, ∑ j, Sm f i b p * Sm f b j p * Sm g j i p with hc1
  set c2 : R3 → ℝ := fun p => ∑ i, ∑ b, ∑ j, Sm g i b p * Sm g b j p * Sm f j i p with hc2
  set d0 : R3 → ℝ := fun p => (Matrix.of fun i j => Sm f i j p).det with hd0
  set d3 : R3 → ℝ := fun p => (Matrix.of fun i j => Sm g i j p).det with hd3
  have cf := cont_Sm0 hf
  have cg := cont_Sm0 hg
  have i0 : Integrable d0 box := Jacobs.Geometry.Periodic.integrable_box _
    (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => cf i j))
  have i3 : Integrable d3 box := Jacobs.Geometry.Periodic.integrable_box _
    (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => cg i j))
  have i1 : Integrable c1 box := Jacobs.Geometry.Periodic.integrable_box _
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun j _ =>
      ((cf i b).mul (cf b j)).mul (cg j i))
  have i2 : Integrable c2 box := Jacobs.Geometry.Periodic.integrable_box _
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun j _ =>
      ((cg i b).mul (cg b j)).mul (cf j i))
  have poly : ∀ r : ℝ, stretching (w r)
      = -4 * ((∫ p, d0 p ∂box) + r * (∫ p, c1 p ∂box) + r ^ 2 * (∫ p, c2 p ∂box) + r ^ 3 * (∫ p, d3 p ∂box)) := by
    intro r
    have sm : ∀ i j p, Sm (w r) i j p = Sm f i j p + r * Sm g i j p := by
      intro i j p
      have es : sco (w r) i j = fun k => sco f i j k + (r:ℂ) * sco g i j k := funext fun k => by
        unfold sco dF; simp only [hw]; ring
      rw [Jacobs.Geometry.Periodic.Sm_eq ((wr r).inHs 3), Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3),
        Jacobs.Geometry.Periodic.Sm_eq (hg.inHs 3), es, ser_line (rapid_sco hf i j) (rapid_sco hg i j),
        Complex.add_re, Complex.re_ofReal_mul]
    have pt : ∀ p, (Matrix.of fun i j => Sm (w r) i j p).det = d0 p + r * c1 p + r ^ 2 * c2 p + r ^ 3 * d3 p := by
      intro p
      have e : (Matrix.of fun i j => Sm (w r) i j p) = Matrix.of fun i j => Sm f i j p + r * Sm g i j p := by
        congr 1; funext i j; exact sm i j p
      rw [e]
      exact det_line (fun i j => Sm f i j p) (fun i j => Sm g i j p) (fun i j => Sm_symm f i j p)
        (fun i j => Sm_symm g i j p) (Sm_trace hf df p) (Sm_trace hg dg p) r
    rw [Jacobs.Geometry.Periodic.stretching_eq_det ((wr r).inHs 3) (wd r) (wre r),
      integral_congr_ae (Filter.Eventually.of_forall pt),
      integral_add (by exact ((i0.add (i1.const_mul r)).add (i2.const_mul _))) (i3.const_mul _),
      integral_add (by exact (i0.add (i1.const_mul r))) (i2.const_mul _),
      integral_add i0 (i1.const_mul r), integral_const_mul, integral_const_mul, integral_const_mul]
  have d2 : HasDerivAt (fun r => stretching (w r)) (-4 * ∫ p, c1 p ∂box) 0 := by
    have h := ((((hasDerivAt_const (0:ℝ) (∫ p, d0 p ∂box)).add ((hasDerivAt_id' (0:ℝ)).mul_const (∫ p, c1 p ∂box))).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (∫ p, c2 p ∂box))).add
      ((hasDerivAt_pow 3 (0:ℝ)).mul_const (∫ p, d3 p ∂box))).const_mul (-4 : ℝ)
    have e : (fun r => stretching (w r)) = fun r => -4 * ((∫ p, d0 p ∂box) + r * (∫ p, c1 p ∂box)
        + r ^ 2 * (∫ p, c2 p ∂box) + r ^ 3 * (∫ p, d3 p ∂box)) := funext poly
    rw [e]
    refine h.congr_deriv ?_
    simp
  have main : stretchD f g = -4 * ∫ p, c1 p ∂box := d1.unique d2

  have coeff : ((∫ p, c1 p ∂box : ℝ) : ℂ) = -∑' k, ∑ j, Fm f k j * star (g k j) := by
    have af : ∀ i j p, ((Sm f i j p : ℝ) : ℂ) = ser (sco f i j) p := fun i j p => by
      rw [Jacobs.Geometry.Periodic.Sm_eq (hf.inHs 3)]
      exact (Jacobs.Geometry.Periodic.ser_ofReal (Jacobs.Geometry.Periodic.real_sco rf i j) p).symm
    have ag : ∀ i j p, ((Sm g i j p : ℝ) : ℂ) = ser (sco g i j) p := fun i j p => by
      rw [Jacobs.Geometry.Periodic.Sm_eq (hg.inHs 3)]
      exact (Jacobs.Geometry.Periodic.ser_ofReal (Jacobs.Geometry.Periodic.real_sco rg i j) p).symm
    set t : Fin 3 → Fin 3 → Fin 3 → R3 → ℂ := fun i b j p =>
      ser (sco f i b) p * ser (sco f b j) p * ser (sco g j i) p with ht
    have it : ∀ i b j, Integrable (t i b j) box := fun i b j => Jacobs.Geometry.Periodic.integrable_box _
      (((Jacobs.Geometry.Periodic.cont_ser (rapid_sco hf i b).summable).mul
        (Jacobs.Geometry.Periodic.cont_ser (rapid_sco hf b j).summable)).mul
        (Jacobs.Geometry.Periodic.cont_ser (rapid_sco hg j i).summable))
    have pt : ∀ p, ((c1 p : ℝ) : ℂ) = ∑ i, ∑ b, ∑ j, t i b j p := fun p => by
      simp only [hc1, ht, Complex.ofReal_sum, Complex.ofReal_mul, af, ag]
    have sm : ∀ i b j, Summable fun k => conv (sco f i b) (sco f b j) k * star (sco g j i k) := fun i b j => by
      obtain ⟨M, hM⟩ := ((rapid_sco hf i b).conv (rapid_sco hf b j)) 0
      refine Summable.of_norm_bounded ((rapid_sco hg j i).summable.mul_left M) fun k => ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hM.le0 k) (norm_nonneg _)
    have one : ∀ i b j, ∫ p, t i b j p ∂box = ∑' k, conv (sco f i b) (sco f b j) k * star (sco g j i k) := by
      intro i b j
      have h := Jacobs.Geometry.Periodic.int_ser3 (rapid_sco hf i b).summable (rapid_sco hf b j).summable
        (rapid_sco hg j i).summable
      rw [show (∫ p, t i b j p ∂box) = _ from h, tsum_conv3 (rapid_sco hf i b) (rapid_sco hf b j) (rapid_sco hg j i)]
      exact tsum_congr fun k => by rw [Jacobs.Geometry.Periodic.real_sco rg j i k]
    rw [← integral_complex_ofReal, integral_congr_ae (Filter.Eventually.of_forall pt),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun j _ => it i b j),
      ← tsum_neg]
    have s3 : ∀ i, ∫ p, (∑ b, ∑ j, t i b j p) ∂box
        = ∑' k, ∑ b, ∑ j, conv (sco f i b) (sco f b j) k * star (sco g j i k) := fun i => by
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun j _ => it i b j),
        Summable.tsum_finsetSum fun b _ => summable_sum fun j _ => sm i b j]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ (fun j _ => it i b j), Summable.tsum_finsetSum fun j _ => sm i b j]
      exact Finset.sum_congr rfl fun j _ => one i b j
    rw [Finset.sum_congr rfl fun i _ => s3 i,
      ← Summable.tsum_finsetSum fun i _ => summable_sum fun b _ => summable_sum fun j _ => sm i b j]
    exact tsum_congr fun k => mode_pair f g k
  have re := congrArg Complex.re coeff
  rw [Complex.ofReal_re, Complex.neg_re] at re
  rw [main, re]
  ring

lemma Fm_zero (f : Field) (j : Fin 3) : Fm f 0 j = 0 := by simp [Fm]

lemma PF_pair (f : Field) (dg : DivFree g) (k : Mode) :
    ∑ j, leray k (Fm f k) j * star (g k j) = ∑ j, Fm f k j * star (g k j) := by
  by_cases hk : k = 0
  · subst hk
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [leray_zero0, Fm_zero]; rfl
  · have h0 : ∑ j, ((k j : ℤ) : ℂ) * star (g k j) = 0 := by
      have h := congrArg star (dg k)
      rw [star_sum, star_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']; simp
    have e : ∀ x : ℂ, ∑ j, (Fm f k j - x * ((k j : ℤ) : ℂ)) * star (g k j)
        = (∑ j, Fm f k j * star (g k j)) - x * ∑ j, ((k j : ℤ) : ℂ) * star (g k j) := fun x => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold leray
    rw [if_neg hk, e, h0, mul_zero, sub_zero]

lemma wave_gM (f : Field) (k : Mode) (j : Fin 3) : (waveSq k : ℂ) * gM f k j = (4/3) * leray k (Fm f k) j := by
  unfold gM
  by_cases hk : k = 0
  · subst hk; rw [leray_zero0]; simp
  · have w : (waveSq k : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le one_pos (one_le_waveSq hk)).ne'
    field_simp

theorem stretchD_eq_ip (hf : RapidF f) (hg : RapidF g) (df : DivFree f) (dg : DivFree g)
    (rf : IsRealField f) (rg : IsRealField g) : stretchD f g = 3 * ip (gM f) g := by
  have s : Summable fun k => ∑ j, Fm f k j * star (g k j) := by
    refine summable_sum fun j _ => ?_
    obtain ⟨M, hM⟩ := (rapid_Fm hf j) 0
    refine Summable.of_norm_bounded ((hg j).summable.mul_left M) fun k => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hM.le0 k) (norm_nonneg _)
  rw [stretchD_eq_Fm hf hg df dg rf rg, Complex.re_tsum s]
  unfold ip
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (waveSq k : ℂ) * ∑ j, gM f k j * star (g k j) = (4/3) * ∑ j, Fm f k j * star (g k j) := by
    rw [← PF_pair f dg k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, wave_gM, mul_assoc]
  have h := congrArg Complex.re e
  rw [Complex.re_ofReal_mul, show (4/3 : ℂ) = ((4/3 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at h
  unfold pr
  linarith

theorem model_is_projection (f h : Field) (dh : DivFree h) (k : Mode) :
    ∑ i, ∑ j, sco (gM f) i j k * star (sco h i j k) = -(2/3) * ∑ i, ∑ j, sqS f i j k * star (sco h i j k) := by
  have h0 : ∑ j, ((k j : ℤ) : ℂ) * star (h k j) = 0 := by
    have e := congrArg star (dh k)
    rw [star_sum, star_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']; simp
  have right : ∑ i, ∑ j, sqS f i j k * star (sco h i j k) = -∑ j, Fm f k j * star (h k j) := by
    simp only [star_sco, Fm, Fin.sum_univ_three]
    rw [sqS_symm f 1 0, sqS_symm f 2 0, sqS_symm f 2 1]
    ring
  have left : ∑ i, ∑ j, sco (gM f) i j k * star (sco h i j k)
      = (1/2) * ∑ j, ((waveSq k : ℂ) * gM f k j) * star (h k j) := by
    have dv := div_gM f k
    have wv : (waveSq k : ℂ) = 4 * (π:ℂ) ^ 2 * (((k 0 : ℤ) : ℂ) ^ 2 + ((k 1 : ℤ) : ℂ) ^ 2 + ((k 2 : ℤ) : ℂ) ^ 2) := by
      unfold waveSq modeSq; rw [Fin.sum_univ_three]; push_cast; ring
    rw [Fin.sum_univ_three] at h0
    simp only [star_sco, Fin.sum_univ_three]
    unfold sco dF
    rw [wv]
    linear_combination (-2 * (π:ℂ) ^ 2 * ((((k 0 : ℤ) : ℂ) ^ 2 + ((k 1 : ℤ) : ℂ) ^ 2 + ((k 2 : ℤ) : ℂ) ^ 2)
          * (gM f k 0 * star (h k 0) + gM f k 1 * star (h k 1) + gM f k 2 * star (h k 2))
        + (((k 0 : ℤ) : ℂ) * gM f k 0 + ((k 1 : ℤ) : ℂ) * gM f k 1 + ((k 2 : ℤ) : ℂ) * gM f k 2)
          * (((k 0 : ℤ) : ℂ) * star (h k 0) + ((k 1 : ℤ) : ℂ) * star (h k 1) + ((k 2 : ℤ) : ℂ) * star (h k 2)))) * Complex.I_sq
      + (2 * (π:ℂ) ^ 2 * (((k 0 : ℤ) : ℂ) * gM f k 0 + ((k 1 : ℤ) : ℂ) * gM f k 1 + ((k 2 : ℤ) : ℂ) * gM f k 2)) * h0
  have mid : ∑ j, ((waveSq k : ℂ) * gM f k j) * star (h k j) = (4/3) * ∑ j, Fm f k j * star (h k j) := by
    rw [← PF_pair f dh k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [wave_gM, mul_assoc]
  rw [left, mid, right]
  ring

theorem stretchD_model (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) : stretchD f (gM f) = Mpart f :=
  stretchD_eq_ip hf (rapid_gM hf) df (div_gM f) rf (real_gM rf)

lemma ip_gM_self (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) : ip (gM f) f = stretching f := by
  have h := stretchD_eq_ip hf hf df df rf rf
  rw [stretchD_self] at h
  linarith

lemma rapid_gB (hf : RapidF f) (hν : 0 ≤ ν) : RapidF (gB ν f) :=
  ((rapid_vel hf hν).sub (rapid_gM hf)).sub (rapid_gD hf ν)

lemma real_gB (rf : IsRealField f) (ν : ℝ) : IsRealField (gB ν f) :=
  real_sub (real_sub (real_vel rf ν) (real_gM rf)) (real_gD rf ν)

lemma div_gB (df : DivFree f) (ν : ℝ) : DivFree (gB ν f) :=
  div_sub (div_sub (div_vel df ν) (div_gM f)) (div_gD df ν)

lemma vel_split (ν : ℝ) (f : Field) : vel ν f = gM f + gB ν f + gD ν f := by
  unfold gB; abel

theorem production_split (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) (hν : 0 ≤ ν) :
    stretchD f (vel ν f) = Mpart f + stretchD f (gB ν f) + stretchD f (gD ν f) := by
  have m := rapid_gM hf
  have b := rapid_gB hf hν
  have d := rapid_gD hf ν
  rw [stretchD_eq_ip hf (rapid_vel hf hν) df (div_vel df ν) rf (real_vel rf ν),
    stretchD_eq_ip hf b df (div_gB df ν) rf (real_gB rf ν),
    stretchD_eq_ip hf d df (div_gD df ν) rf (real_gD rf ν),
    vel_split ν f, ip_add_right m (m.add b) d, ip_add_right m m b]
  unfold Mpart
  ring

lemma pr_vel (df : DivFree f) (ν : ℝ) (k : Mode) :
    pr f (vel ν f) k = -(ν * waveSq k * modeE f k) - transfer f k := by
  have h1 : ∑ a, f k a * star (vel ν f k a)
      = -((ν * waveSq k : ℝ) : ℂ) * ((modeE f k : ℝ) : ℂ)
        - star (∑ a, star (f k a) * lerayField (nonlin f) k a) := by
    have m : ((modeE f k : ℝ) : ℂ) = ∑ a, f k a * star (f k a) := by
      unfold modeE; push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.mul_conj']
    rw [m, star_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold vel
    rw [star_sub, star_mul', star_neg, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  unfold pr transfer
  rw [h1, transfer_leray df k, Complex.sub_re]
  congr 1
  · rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.ofReal_re]; ring

lemma pr_gD (ν : ℝ) (f : Field) (k : Mode) : pr f (gD ν f) k = -(ν * waveSq k * modeE f k) := by
  have h : ∑ a, f k a * star (gD ν f k a) = -((ν * waveSq k : ℝ) : ℂ) * ((modeE f k : ℝ) : ℂ) := by
    have m : ((modeE f k : ℝ) : ℂ) = ∑ a, f k a * star (f k a) := by
      unfold modeE; push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.mul_conj']
    rw [m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold gD
    rw [star_mul', star_neg]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  unfold pr
  rw [h, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.ofReal_re]; ring

lemma pr_gD_left (ν : ℝ) (f g : Field) (k : Mode) : pr (gD ν f) g k = -(ν * waveSq k) * pr f g k := by
  unfold pr
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold gD
  push_cast; ring

lemma summ_lap (hf : RapidF f) : Summable fun k => waveSq k ^ 2 * modeE f k := by
  refine (summ_ip hf (rapid_gD hf 1)).neg.congr fun k => ?_
  rw [pr_gD]; ring

lemma ip_f_gD (ν : ℝ) (f : Field) : ip f (gD ν f) = -(ν * lapSq f) := by
  unfold ip lapSq
  rw [← tsum_mul_left, ← tsum_neg]
  exact tsum_congr fun k => by rw [pr_gD]; ring

lemma ip_f_vel (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) (ν : ℝ) :
    ip f (vel ν f) = stretching f - ν * lapSq f := by
  have sv := stretching_survives (hf.inHs 3) df rf
  have sl := (summ_lap hf).hasSum
  have h := (sl.mul_left (-ν)).sub sv
  have e : (fun k => waveSq k * pr f (vel ν f) k)
      = fun k => -ν * (waveSq k ^ 2 * modeE f k) - waveSq k * transfer f k := by
    funext k; rw [pr_vel df]; ring
  unfold ip lapSq
  rw [e, h.tsum_eq]; ring

theorem discarded_invisible (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) (hν : 0 ≤ ν) :
    ip f (gB ν f) = 0 := by
  have m := rapid_gM hf
  have b := rapid_gB hf hν
  have d := rapid_gD hf ν
  have h := ip_f_vel hf df rf ν
  rw [vel_split ν f, ip_add_right hf (m.add b) d, ip_add_right hf m b, ip_f_gD, ip_comm f (gM f),
    ip_gM_self hf df rf] at h
  linarith

theorem ratio_iff (hf : RapidF f) (hν : 0 ≤ ν) :
    ip (gB ν f) (gB ν f)
        ≤ 4 * ip (gM f + gD ν f + ((1/2 : ℝ) : ℂ) • gB ν f) (gM f + gD ν f + ((1/2 : ℝ) : ℂ) • gB ν f)
      ↔ 0 ≤ ip (gM f + gD ν f) (vel ν f) := by
  have a : RapidF (gM f + gD ν f) := (rapid_gM hf).add (rapid_gD hf ν)
  have b := rapid_gB hf hν
  have hb : RapidF (((1/2 : ℝ) : ℂ) • gB ν f) := b.smul _
  have v : vel ν f = gM f + gD ν f + gB ν f := by rw [vel_split ν f]; abel
  generalize gM f + gD ν f = A at a v ⊢
  have e1 : ip (A + ((1/2 : ℝ) : ℂ) • gB ν f) (A + ((1/2 : ℝ) : ℂ) • gB ν f)
      = ip A A + ip A (gB ν f) + (1/4) * ip (gB ν f) (gB ν f) := by
    rw [ip_add_right (a.add hb) a hb, ip_add_left a a hb, ip_add_left hb a hb, ip_smul_right, ip_smul_right,
      ip_comm (((1/2 : ℝ) : ℂ) • gB ν f) A, ip_comm (((1/2 : ℝ) : ℂ) • gB ν f) (gB ν f), ip_smul_right,
      ip_smul_right]
    ring
  have e2 : ip A (vel ν f) = ip A A + ip A (gB ν f) := by rw [v, ip_add_right a a b]
  rw [e1, e2]
  constructor <;> intro h <;> linarith

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma sol_class (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    RapidF (u t) ∧ DivFree (u t) ∧ IsRealField (u t) := by
  refine ⟨DecF.rapid (N := 0) fun N => ?_,
    Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hD.div t ht,
    Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu hD.real t ht⟩
  obtain ⟨C, hC⟩ := sol_dec hν hu hD N
  exact ⟨C, hC t ht⟩

theorem Phi_hasDerivAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => Phi ν (u s)) (3 * ip (gM (u t) + gD ν (u t)) (vel ν (u t))) t := by
  have htc := Ioo_subset_Icc_self ht
  obtain ⟨r, dv, re⟩ := sol_class hν hu hD htc
  have rv := rapid_vel r hν.le
  have d1 := stretching_hasDerivAt hν hu hD ht
  have d2 : HasDerivAt (fun s => lapSq (u s)) (-(2 * ν) * Jacobs.Geometry.Moments.mom 3 (u t)
      - 2 * Jacobs.Geometry.Moments.tmom 2 (u t)) t :=
    (Jacobs.Geometry.Moments.mom_hasDerivWithinAt hν hu hD 2 htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine (d1.sub (d2.const_mul ((3/2) * ν))).congr_deriv ?_
  obtain ⟨B, sB, hB⟩ := Jacobs.Geometry.Moments.majorant hν hu hD 2
  have s3 : Summable fun k => waveSq k ^ 3 * modeE (u t) k :=
    Summable.of_norm_bounded sB fun k => (hB t htc k).2.1
  have st : Summable fun k => waveSq k ^ 2 * transfer (u t) k :=
    Summable.of_norm_bounded sB fun k => (hB t htc k).2.2
  have D : ip (gD ν (u t)) (vel ν (u t))
      = -ν * (-ν * Jacobs.Geometry.Moments.mom 3 (u t) - Jacobs.Geometry.Moments.tmom 2 (u t)) := by
    have h := ((s3.hasSum.mul_left (-ν)).sub st.hasSum).mul_left (-ν)
    have e : (fun k => waveSq k * pr (gD ν (u t)) (vel ν (u t)) k)
        = fun k => -ν * (-ν * (waveSq k ^ 3 * modeE (u t) k) - waveSq k ^ 2 * transfer (u t) k) := by
      funext k; rw [pr_gD_left, pr_vel dv]; ring
    unfold ip Jacobs.Geometry.Moments.mom Jacobs.Geometry.Moments.tmom
    rw [e, h.tsum_eq]
  rw [ip_add_left rv (rapid_gM r) (rapid_gD r ν), D,
    stretchD_eq_ip r rv dv (div_vel dv ν) re (real_vel re ν)]
  ring

end Jacobs.Geometry.Discrim

end
