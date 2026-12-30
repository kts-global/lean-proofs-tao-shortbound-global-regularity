import E37P28_Moments_v3
import E37P31_Identity_v1

open Set
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Discrim

def bw (k : Mode) : ℝ := 1 + modeSq k

lemma modeSq_nn0 (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma one_le_bw (k : Mode) : 1 ≤ bw k := by unfold bw; linarith [modeSq_nn0 k]

lemma bw_pos (k : Mode) : 0 < bw k := lt_of_lt_of_le one_pos (one_le_bw k)

def Dec (N : ℕ) (C : ℝ) (a : Mode → ℂ) : Prop := ∀ k, bw k ^ N * ‖a k‖ ≤ C

def Rapid (a : Mode → ℂ) : Prop := ∀ N, ∃ C, Dec N C a

def DecF (N : ℕ) (C : ℝ) (f : Field) : Prop := ∀ i : Fin 3, Dec N C (fun k => f k i)

def RapidF (f : Field) : Prop := ∀ i : Fin 3, Rapid (fun k => f k i)

variable {a b : Mode → ℂ} {N M : ℕ} {C A B : ℝ}

lemma Dec.nn (h : Dec N C a) : 0 ≤ C :=
  le_trans (mul_nonneg (pow_nonneg (bw_pos 0).le _) (norm_nonneg _)) (h 0)

lemma Dec.mono (h : Dec M C a) (hNM : N ≤ M) : Dec N C a := fun k =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_bw k) hNM) (norm_nonneg _)).trans (h k)

lemma Dec.le0 (h : Dec N C a) (k : Mode) : ‖a k‖ ≤ C := by
  have := (h.mono (Nat.zero_le N)) k
  simpa using this

def Zs : ℝ := ∑' k : Mode, (bw k ^ 3)⁻¹

lemma summable_bw : Summable fun k : Mode => (bw k ^ 3)⁻¹ := by
  refine (OpenObligations.Torus.K2.summable_weight_inv 3 (by norm_num)).congr fun k => ?_
  have h : (0:ℝ) ≤ 1 + modeSq k := by linarith [modeSq_nn0 k]
  rw [Real.rpow_neg h, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rfl

lemma Dec.le_inv (h : Dec (N+3) C a) (k : Mode) : ‖a k‖ * bw k ^ N ≤ C * (bw k ^ 3)⁻¹ := by
  have p := bw_pos k
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖a k‖ * bw k ^ N * bw k ^ 3 = bw k ^ (N+3) * ‖a k‖ := by ring
    _ ≤ C := h k

lemma Dec.summable (h : Dec 3 C a) : Summable fun k => ‖a k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_bw.mul_left C)
  have := Dec.le_inv (N := 0) h k
  simpa using this

lemma Rapid.summable (h : Rapid a) : Summable fun k => ‖a k‖ := by
  obtain ⟨C, hC⟩ := h 3
  exact hC.summable

lemma Rapid.of_le {c : ℝ} (hc : 0 ≤ c) (h : Rapid a) (hb : ∀ k, ‖b k‖ ≤ c * ‖a k‖) : Rapid b := fun N => by
  obtain ⟨C, hC⟩ := h N
  refine ⟨c * C, fun k => ?_⟩
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  calc bw k ^ N * ‖b k‖ ≤ bw k ^ N * (c * ‖a k‖) := mul_le_mul_of_nonneg_left (hb k) p
    _ = c * (bw k ^ N * ‖a k‖) := by ring
    _ ≤ c * C := mul_le_mul_of_nonneg_left (hC k) hc

lemma Rapid.add (h : Rapid a) (h' : Rapid b) : Rapid (fun k => a k + b k) := fun N => by
  obtain ⟨C, hC⟩ := h N
  obtain ⟨D, hD⟩ := h' N
  refine ⟨C + D, fun k => ?_⟩
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  calc bw k ^ N * ‖a k + b k‖ ≤ bw k ^ N * (‖a k‖ + ‖b k‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) p
    _ = bw k ^ N * ‖a k‖ + bw k ^ N * ‖b k‖ := by ring
    _ ≤ C + D := add_le_add (hC k) (hD k)

lemma Rapid.const_mul (h : Rapid a) (z : ℂ) : Rapid (fun k => z * a k) :=
  h.of_le (norm_nonneg z) fun k => (norm_mul _ _).le

lemma Rapid.sub (h : Rapid a) (h' : Rapid b) : Rapid (fun k => a k - b k) := by
  have := h.add (h'.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma abs_coord_le (k : Mode) (i : Fin 3) : ‖((k i : ℤ) : ℂ)‖ ≤ bw k := by
  rw [Complex.norm_intCast]
  have h0 : |k i| ≤ (k i) ^ 2 := by
    have := Int.le_self_sq |k i|
    rwa [sq_abs] at this
  have h1 : |((k i : ℤ) : ℝ)| ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h0
  have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k :=
    Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold bw; linarith

lemma Dec.coord (h : Dec (N+1) C a) (i : Fin 3) : Dec N C (fun k => ((k i : ℤ) : ℂ) * a k) := fun k => by
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  rw [norm_mul]
  calc bw k ^ N * (‖((k i : ℤ) : ℂ)‖ * ‖a k‖) ≤ bw k ^ N * (bw k * ‖a k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_coord_le k i) (norm_nonneg _)) p
    _ = bw k ^ (N+1) * ‖a k‖ := by ring
    _ ≤ C := h k

lemma Rapid.coord (h : Rapid a) (i : Fin 3) : Rapid (fun k => ((k i : ℤ) : ℂ) * a k) := fun N => by
  obtain ⟨C, hC⟩ := h (N+1)
  exact ⟨C, hC.coord i⟩

def conv (a b : Mode → ℂ) : Mode → ℂ := fun k => ∑' l, a l * b (k - l)

lemma bw_le (k l : Mode) : bw k ≤ 4 * max (bw l) (bw (k - l)) := by
  have h : modeSq k ≤ 2 * modeSq l + 2 * modeSq (k - l) := by
    unfold modeSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ((k i : ℤ) : ℝ) = ((l i : ℤ) : ℝ) + (((k - l) i : ℤ) : ℝ) := by
      rw [Pi.sub_apply]; push_cast; ring
    rw [e]
    nlinarith [sq_nonneg (((l i : ℤ) : ℝ) - (((k - l) i : ℤ) : ℝ))]
  have h1 := le_max_left (bw l) (bw (k - l))
  have h2 := le_max_right (bw l) (bw (k - l))
  unfold bw at h1 h2 ⊢
  linarith

lemma conv_term (ha : Dec (N+3) A a) (hb : Dec (N+3) B b) (k l : Mode) :
    bw k ^ N * ‖a l * b (k - l)‖ ≤ 4 ^ N * (A * B) * ((bw l ^ 3)⁻¹ + (bw (k - l) ^ 3)⁻¹) := by
  have A0 := ha.nn
  have B0 := hb.nn
  have p := bw_pos k
  have pl := bw_pos l
  have pm := bw_pos (k - l)
  have i1 : 0 ≤ (bw l ^ 3)⁻¹ := by positivity
  have i2 : 0 ≤ (bw (k - l) ^ 3)⁻¹ := by positivity
  have h4 : (0:ℝ) ≤ 4 ^ N * (A * B) := mul_nonneg (by positivity) (mul_nonneg A0 B0)
  rw [norm_mul, mul_add]
  rcases le_total (bw (k - l)) (bw l) with h | h
  · have hk : bw k ≤ 4 * bw l := by
      have := bw_le k l; rwa [max_eq_left h] at this
    have hkN : bw k ^ N ≤ 4 ^ N * bw l ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ p.le hk N
    have e1 := Dec.le_inv ha l
    have e2 := hb.le0 (k - l)
    have s : bw k ^ N * (‖a l‖ * ‖b (k - l)‖) ≤ 4 ^ N * (A * B) * (bw l ^ 3)⁻¹ := by
      calc bw k ^ N * (‖a l‖ * ‖b (k - l)‖) ≤ (4 ^ N * bw l ^ N) * (‖a l‖ * ‖b (k - l)‖) :=
            mul_le_mul_of_nonneg_right hkN (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 4 ^ N * ((‖a l‖ * bw l ^ N) * ‖b (k - l)‖) := by ring
        _ ≤ 4 ^ N * ((A * (bw l ^ 3)⁻¹) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (norm_nonneg _) (mul_nonneg A0 i1)) (by positivity)
        _ = 4 ^ N * (A * B) * (bw l ^ 3)⁻¹ := by ring
    exact s.trans (le_add_of_nonneg_right (mul_nonneg h4 i2))
  · have hk : bw k ≤ 4 * bw (k - l) := by
      have := bw_le k l; rwa [max_eq_right h] at this
    have hkN : bw k ^ N ≤ 4 ^ N * bw (k - l) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ p.le hk N
    have e1 := Dec.le_inv hb (k - l)
    have e2 := ha.le0 l
    have s : bw k ^ N * (‖a l‖ * ‖b (k - l)‖) ≤ 4 ^ N * (A * B) * (bw (k - l) ^ 3)⁻¹ := by
      calc bw k ^ N * (‖a l‖ * ‖b (k - l)‖) ≤ (4 ^ N * bw (k - l) ^ N) * (‖a l‖ * ‖b (k - l)‖) :=
            mul_le_mul_of_nonneg_right hkN (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 4 ^ N * (‖a l‖ * (‖b (k - l)‖ * bw (k - l) ^ N)) := by ring
        _ ≤ 4 ^ N * (A * (B * (bw (k - l) ^ 3)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e2 e1 (mul_nonneg (norm_nonneg _) (pow_nonneg pm.le _)) A0)
              (by positivity)
        _ = 4 ^ N * (A * B) * (bw (k - l) ^ 3)⁻¹ := by ring
    exact s.trans (le_add_of_nonneg_left (mul_nonneg h4 i1))

lemma summ_conv (ha : Dec 3 A a) (hb : Dec 3 B b) (k : Mode) : Summable fun l => ‖a l * b (k - l)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (ha.summable.mul_right B)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.le0 _) (norm_nonneg _)

lemma Dec.conv (ha : Dec (N+3) A a) (hb : Dec (N+3) B b) :
    Dec N (4 ^ N * (A * B) * (2 * Zs)) (conv a b) := fun k => by
  have s1 : Summable fun l : Mode => (bw l ^ 3)⁻¹ := summable_bw
  have s2 : Summable fun l : Mode => (bw (k - l) ^ 3)⁻¹ := (Equiv.subLeft k).summable_iff.2 summable_bw
  have t2 : ∑' l : Mode, (bw (k - l) ^ 3)⁻¹ = Zs := (Equiv.subLeft k).tsum_eq fun m => (bw m ^ 3)⁻¹
  have s := summ_conv (ha.mono (by omega)) (hb.mono (by omega)) k
  calc bw k ^ N * ‖∑' l, a l * b (k - l)‖ ≤ bw k ^ N * ∑' l, ‖a l * b (k - l)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm s) (pow_nonneg (bw_pos k).le _)
    _ = ∑' l, bw k ^ N * ‖a l * b (k - l)‖ := tsum_mul_left.symm
    _ ≤ ∑' l, 4 ^ N * (A * B) * ((bw l ^ 3)⁻¹ + (bw (k - l) ^ 3)⁻¹) :=
        (s.mul_left _).tsum_le_tsum (conv_term ha hb k) ((s1.add s2).mul_left _)
    _ = 4 ^ N * (A * B) * (2 * Zs) := by
        rw [tsum_mul_left, s1.tsum_add s2, t2]; unfold Zs; ring

lemma Rapid.conv (ha : Rapid a) (hb : Rapid b) : Rapid (Discrim.conv a b) := fun N => by
  obtain ⟨A, hA⟩ := ha (N+3)
  obtain ⟨B, hB⟩ := hb (N+3)
  exact ⟨_, hA.conv hB⟩

lemma rapid_of_support (S : Finset Mode) (h : ∀ k ∉ S, a k = 0) : Rapid a := fun N => by
  refine ⟨∑ k ∈ S, bw k ^ N * ‖a k‖, fun k => ?_⟩
  by_cases hk : k ∈ S
  · exact Finset.single_le_sum (f := fun k => bw k ^ N * ‖a k‖)
      (fun k _ => mul_nonneg (pow_nonneg (bw_pos k).le _) (norm_nonneg _)) hk
  · rw [h k hk, norm_zero, mul_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (bw_pos k).le _) (norm_nonneg _)

lemma Rapid.inHsS (h : Rapid a) (s : ℝ) : InHsS s a := by
  obtain ⟨C, hC⟩ := h ⌈s⌉₊
  have hs := h.summable
  show Summable fun k => weight s k ^ 2 * ‖a k‖ ^ 2
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_) (hs.mul_left C)
  have w : weight s k ^ 2 ≤ bw k ^ ⌈s⌉₊ := by
    rw [OpenObligations.Torus.Lowreg.wsq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bw k) (Nat.le_ceil s)
  calc weight s k ^ 2 * ‖a k‖ ^ 2 ≤ bw k ^ ⌈s⌉₊ * ‖a k‖ ^ 2 := mul_le_mul_of_nonneg_right w (sq_nonneg _)
    _ = (bw k ^ ⌈s⌉₊ * ‖a k‖) * ‖a k‖ := by ring
    _ ≤ C * ‖a k‖ := mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

lemma RapidF.inHs {f : Field} (h : RapidF f) (s : ℝ) : InHs s f := fun i => (h i).inHsS s

end Jacobs.Geometry.Discrim

end
