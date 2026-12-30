import E37P20_Lattice_v2
import E37P16_Perp_v1
import E37P16_Bind_v1

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

noncomputable section

def gW (ν : ℝ) (k : Mode) : ℝ := if k = 0 then 0 else ((modeSq k) ^ 2 * (modeSq k + ν ^ 2))⁻¹
def Lam (ν : ℝ) : ℝ := ∑' k : Mode, lamT ν k
def wr (ν : ℝ) (k l : Mode) : ℝ := (modeSq l * modeSq k - dotM k l ^ 2) * gW ν k

lemma gW_nonneg (ν : ℝ) (k : Mode) : 0 ≤ gW ν k := by
  unfold gW
  split_ifs
  · exact le_rfl
  · have := modeSq_nonneg' k
    positivity

lemma modeSq_mul_gW (ν : ℝ) (k : Mode) : modeSq k * gW ν k = lamT ν k := by
  unfold gW lamT
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    have := modeSq_pos' hk
    have h2 : modeSq k + ν ^ 2 ≠ 0 := by positivity
    field_simp

variable {ν : ℝ}

lemma abs_kk_gW_le (k : Mode) (a b : Fin 3) :
    |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * gW ν k ≤ lamT ν k := by
  have h1 : |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| ≤ modeSq k := by
    rw [abs_mul]
    have ha := sq_le_modeSq' k a
    have hb := sq_le_modeSq' k b
    nlinarith [sq_nonneg (|((k a : ℤ) : ℝ)| - |((k b : ℤ) : ℝ)|), sq_abs ((k a : ℤ) : ℝ),
      sq_abs ((k b : ℤ) : ℝ)]
  calc |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * gW ν k ≤ modeSq k * gW ν k :=
        mul_le_mul_of_nonneg_right h1 (gW_nonneg ν k)
    _ = lamT ν k := modeSq_mul_gW ν k

lemma summable_kkg (hν : 0 < ν) (a b : Fin 3) :
    Summable (fun k : Mode => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) := by
  refine Summable.of_norm_bounded (lattice_sum_bound hν).1 (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gW_nonneg ν k)]
  exact abs_kk_gW_le k a b

lemma gW_equiv (e : Mode ≃ Mode) (he0 : e 0 = 0) (hsq : ∀ k, modeSq (e k) = modeSq k) (k : Mode) :
    gW ν (e k) = gW ν k := by
  unfold gW
  by_cases hk : k = 0
  · subst hk
    simp [he0]
  · have hne : e k ≠ 0 := fun h => hk (e.injective (h.trans he0.symm))
    rw [if_neg hk, if_neg hne, hsq]

lemma g_offdiag {a b : Fin 3} (hab : a ≠ b) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : Mode → ℝ, F = fun k => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k := ⟨_, rfl⟩
  have h := (flipEq a).tsum_eq F
  have h2 : ∑' k, F (flipEq a k) = - ∑' k, F k := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    have hy := gW_equiv (ν := ν) (flipEq a) (flipEq_zero a) (modeSq_flip a) k
    have e1 : (flipEq a k) a = -(k a) := by simp [flipEq]
    have e2 : (flipEq a k) b = k b := by simp [flipEq, hab.symm]
    simp only [hF]
    rw [hy, e1, e2]
    push_cast
    ring
  have h3 : ∑' k, F k = 0 := by linarith
  simpa only [hF] using h3

lemma g_diag_swap (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k =
    ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k := by
  obtain ⟨F, hF⟩ : ∃ F : Mode → ℝ, F = fun k => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k := ⟨_, rfl⟩
  have h := (permEq (Equiv.swap a b)).tsum_eq F
  have h2 : ∑' k, F (permEq (Equiv.swap a b) k) =
      ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k := by
    refine tsum_congr fun k => ?_
    have hy := gW_equiv (ν := ν) (permEq (Equiv.swap a b)) (permEq_zero _) (modeSq_perm _) k
    have e1 : (permEq (Equiv.swap a b) k) a = k b := by simp [permEq]
    simp only [hF]
    rw [hy, e1]
  rw [← h2, h, hF]

lemma g_diag_sum (hν : 0 < ν) :
    ∑ a : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k = Lam ν := by
  have h := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
    (f := fun (a : Fin 3) (k : Mode) => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k)
    (fun a _ => summable_kkg hν a a)
  rw [← h]
  unfold Lam
  refine tsum_congr fun k => ?_
  rw [← modeSq_mul_gW ν k]
  unfold modeSq
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma g_diag_val (hν : 0 < ν) (a : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k = Lam ν / 3 := by
  have h : ∑ b : Fin 3, ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k
      = ∑ b : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW ν k :=
    Finset.sum_congr rfl fun b _ => g_diag_swap b a
  rw [g_diag_sum hν, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith

lemma g_val (hν : 0 < ν) (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k = if a = b then Lam ν / 3 else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    exact g_diag_val hν a
  · rw [if_neg h]
    exact g_offdiag h

lemma dot_sq_gW_le (k l : Mode) : dotM k l ^ 2 * gW ν k ≤ modeSq l * lamT ν k := by
  calc dotM k l ^ 2 * gW ν k ≤ (modeSq k * modeSq l) * gW ν k :=
        mul_le_mul_of_nonneg_right (dotM_sq_le k l) (gW_nonneg ν k)
    _ = modeSq l * lamT ν k := by rw [← modeSq_mul_gW ν k]; ring

lemma summable_dot_sq_g (hν : 0 < ν) (l : Mode) : Summable (fun k => dotM k l ^ 2 * gW ν k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (gW_nonneg ν k))
    (fun k => dot_sq_gW_le k l) ((lattice_sum_bound hν).1.mul_left (modeSq l))

lemma dot_sq_g_tsum (hν : 0 < ν) (l : Mode) : ∑' k, dotM k l ^ 2 * gW ν k = modeSq l * Lam ν / 3 := by
  have hexp : ∀ k : Mode, dotM k l ^ 2 * gW ν k =
      ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) := by
    intro k
    unfold dotM
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hs : ∀ a b : Fin 3, Summable (fun k : Mode =>
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k)) :=
    fun a b => (summable_kkg hν a b).mul_left _
  have hs2 : ∀ a : Fin 3, Summable (fun k : Mode => ∑ b : Fin 3,
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k)) :=
    fun a => summable_sum fun b _ => hs a b
  calc ∑' k, dotM k l ^ 2 * gW ν k
      = ∑' k : Mode, ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) := tsum_congr hexp
    _ = ∑ a : Fin 3, ∑' k : Mode, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) :=
        Summable.tsum_finsetSum (fun a _ => hs2 a)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑' k : Mode, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) :=
        Finset.sum_congr rfl fun a _ => Summable.tsum_finsetSum (fun b _ => hs a b)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        ∑' k : Mode, (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW ν k) := by
        simp only [tsum_mul_left]
    _ = ∑ a : Fin 3, ((l a : ℤ) : ℝ) ^ 2 * (Lam ν / 3) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g_val hν, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
    _ = modeSq l * Lam ν / 3 := by
        rw [← Finset.sum_mul]
        unfold modeSq
        ring

lemma wr_eq (k l : Mode) : wr ν k l = modeSq l * lamT ν k - dotM k l ^ 2 * gW ν k := by
  unfold wr
  rw [← modeSq_mul_gW ν k]
  ring

lemma wr_nonneg (k l : Mode) : 0 ≤ wr ν k l := by
  rw [wr_eq]
  linarith [dot_sq_gW_le (ν := ν) k l]

lemma wr_le (k l : Mode) : wr ν k l ≤ modeSq l * lamT ν k := by
  rw [wr_eq]
  nlinarith [mul_nonneg (sq_nonneg (dotM k l)) (gW_nonneg ν k)]

lemma wr_summable (hν : 0 < ν) (l : Mode) : Summable (fun k => wr ν k l) := by
  have := ((lattice_sum_bound hν).1.mul_left (modeSq l)).sub (summable_dot_sq_g hν l)
  exact this.congr fun k => (wr_eq k l).symm

theorem wr_tsum (hν : 0 < ν) (l : Mode) : ∑' k, wr ν k l = (2 / 3) * modeSq l * Lam ν := by
  have h1 := (lattice_sum_bound hν).1.mul_left (modeSq l)
  have e : ∑' k, wr ν k l = ∑' k, (modeSq l * lamT ν k - dotM k l ^ 2 * gW ν k) :=
    tsum_congr fun k => wr_eq k l
  rw [e, h1.tsum_sub (summable_dot_sq_g hν l), tsum_mul_left, dot_sq_g_tsum hν]
  unfold Lam
  ring

def vB (ν : ℝ) (f : Field) (j : Mode) : ℝ := aEu f j * Real.sqrt (modeSq j * (modeSq j + ν ^ 2))
def Am (ν : ℝ) (f : Field) : ℝ := lapSq f / (16 * π ^ 4) + ν ^ 2 * (gradSq f / (4 * π ^ 2))

lemma vB_sq (f : Field) (j : Mode) :
    vB ν f j ^ 2 = modeSq j * (modeSq j + ν ^ 2) * modeE f j := by
  have h0 := modeSq_nonneg' j
  unfold vB aEu
  rw [mul_pow, Real.sq_sqrt (modeE_nn f j), Real.sq_sqrt (by positivity)]
  ring

lemma vB_sq_split (f : Field) (j : Mode) :
    vB ν f j ^ 2 = (16 * π ^ 4)⁻¹ * (waveSq j ^ 2 * modeE f j)
      + ν ^ 2 * (4 * π ^ 2)⁻¹ * (waveSq j * modeE f j) := by
  have h1 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [vB_sq, waveSq_eq']
  field_simp
  ring

lemma vB_sq_hasSum {f : Field} (hf2 : InHs 2 f) : HasSum (fun j => vB ν f j ^ 2) (Am ν f) := by
  have h1 : HasSum (fun j => waveSq j ^ 2 * modeE f j) (lapSq f) := (lap_split hf2).summable.hasSum
  have h2 : HasSum (fun j => waveSq j * modeE f j) (gradSq f) := (gradSum_summable hf2).hasSum
  have h := (h1.mul_left (16 * π ^ 4)⁻¹).add (h2.mul_left (ν ^ 2 * (4 * π ^ 2)⁻¹))
  have e : (16 * π ^ 4)⁻¹ * lapSq f + ν ^ 2 * (4 * π ^ 2)⁻¹ * gradSq f = Am ν f := by
    unfold Am
    ring
  rw [e] at h
  exact h.congr_fun fun j => vB_sq_split f j

lemma T_sq_le_bal {f : Field} (hd : DivFree f) (h0 : f 0 = 0) (m : Mode) (a : Fin 3) (k : Mode) :
    ‖Tt f m a k‖ ^ 2 ≤ vB ν f k ^ 2 * (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  unfold Tt
  by_cases hk : k = 0
  · subst hk
    have h : (∑ i, f 0 i * (((m - 0) i : ℤ) : ℂ)) = 0 := by simp [h0]
    rw [h, zero_mul, norm_zero]
    exact le_trans (le_of_eq (by norm_num))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (wr_nonneg _ _) (sq_nonneg _)))
  · rw [norm_mul, mul_pow]
    have hp := pairing_perp f hd hk (m - k)
    have hN : 0 ≤ ‖f (m - k) a‖ ^ 2 := sq_nonneg _
    have hs := modeSq_pos' hk
    have h2 : modeSq k + ν ^ 2 ≠ 0 := by positivity
    have e : vB ν f k ^ 2 * (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2)
        = (modeE f k * (modeSq (m - k) - dotM k (m - k) ^ 2 / modeSq k)) * ‖f (m - k) a‖ ^ 2 := by
      rw [vB_sq]
      unfold wr gW
      rw [if_neg hk]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hp hN

lemma Y_summable_bal (hν : 0 < ν) {f : Field} (hf2 : InHs 2 f) (m : Mode) (a : Fin 3) :
    Summable (fun k => wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = ∑' l, modeSq l * modeE f l := ⟨_, rfl⟩
  have hG := modeSq_modeE_summable hf2
  have hbd : ∀ k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ lamT ν k * Γ := by
    intro k
    have h1 := wr_le (ν := ν) k (m - k)
    have h2 := comp_le_modeE f (m - k) a
    have h3 : modeSq (m - k) * modeE f (m - k) ≤ Γ := by
      rw [hΓ]
      exact hG.le_tsum (m - k) (fun j _ => mul_nonneg (modeSq_nonneg' j) (modeE_nn f j))
    have hN := sq_nonneg ‖f (m - k) a‖
    have hz := lamT_nonneg ν k
    calc wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ (modeSq (m - k) * lamT ν k) * ‖f (m - k) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hN
      _ = lamT ν k * (modeSq (m - k) * ‖f (m - k) a‖ ^ 2) := by ring
      _ ≤ lamT ν k * (modeSq (m - k) * modeE f (m - k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (modeSq_nonneg' _)) hz
      _ ≤ lamT ν k * Γ := mul_le_mul_of_nonneg_left h3 hz
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (wr_nonneg k (m - k)) (sq_nonneg _)) hbd
    ((lattice_sum_bound hν).1.mul_right Γ)

lemma nonlin_sq_bal_pt (hν : 0 < ν) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f)
    (m : Mode) (a : Fin 3) :
    ‖nonlin f m a‖ ^ 2 ≤ 4 * π ^ 2 * Am ν f * ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 := by
  have hYs := Y_summable_bal hν hf2 m a
  have hY0 : ∀ k, 0 ≤ wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    fun k => mul_nonneg (wr_nonneg _ _) (sq_nonneg _)
  have hu0 : ∀ k, 0 ≤ vB ν f k := fun k => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv0 : ∀ k, 0 ≤ Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) := fun k => Real.sqrt_nonneg _
  have hsv : Summable (fun k => Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2) :=
    hYs.congr fun k => (Real.sq_sqrt (hY0 k)).symm
  have hA := vB_sq_hasSum (ν := ν) hf2
  obtain ⟨hs, hcs⟩ := E37P15.cs_tsum_sq hu0 hv0 hA.summable hsv
  have hsq : ∑' k, Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2 =
      ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    tsum_congr fun k => Real.sq_sqrt (hY0 k)
  rw [hsq, hA.tsum_eq] at hcs
  have hTle : ∀ k, ‖Tt f m a k‖ ≤ vB ν f k * Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    intro k
    have h := T_sq_le_bal (ν := ν) hd h0 m a k
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hu0 k) (hv0 k))).1 ?_
    rw [mul_pow, Real.sq_sqrt (hY0 k)]
    exact h
  have hTs : Summable (fun k => ‖Tt f m a k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hTle hs
  have hn : ‖nonlin f m a‖ ≤
      2 * π * ∑' k, vB ν f k * Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    rw [nonlin_eq', norm_mul, norm_two_pi_I]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑' k, Tt f m a k‖ ≤ ∑' k, ‖Tt f m a k‖ := norm_tsum_le_tsum_norm hTs
      _ ≤ ∑' k, vB ν f k * Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) :=
          hTs.tsum_le_tsum hTle hs
  calc ‖nonlin f m a‖ ^ 2
      ≤ (2 * π * ∑' k, vB ν f k * Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = 4 * π ^ 2 * (∑' k, vB ν f k * Real.sqrt (wr ν k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 := by ring
    _ ≤ 4 * π ^ 2 * (Am ν f * ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 4 * π ^ 2 * Am ν f * ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 := by ring

lemma Y_reindex_bal (f : Field) (m : Mode) (a : Fin 3) :
    ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 = ∑' l, wr ν (m - l) l * ‖f l a‖ ^ 2 := by
  have h := (Equiv.subLeft m).tsum_eq (fun k : Mode => wr ν k (m - k) * ‖f (m - k) a‖ ^ 2)
  rw [← h]
  refine tsum_congr fun l => ?_
  simp

lemma Lam_nonneg (ν : ℝ) : 0 ≤ Lam ν := tsum_nonneg (lamT_nonneg ν)

lemma sum_Y_bal (hν : 0 < ν) {f : Field} (hf2 : InHs 2 f) (a : Fin 3) (s : Finset Mode) :
    ∑ m ∈ s, ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 ≤
      (2 / 3) * Lam ν * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : Summable (fun l => modeSq l * ‖f l a‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hGm : ∀ m : Mode, Summable (fun l => wr ν (m - l) l * ‖f l a‖ ^ 2) := fun m =>
    ((Equiv.subLeft m).summable_iff.2 (Y_summable_bal hν hf2 m a)).congr (fun l => by simp)
  calc ∑ m ∈ s, ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2
      = ∑ m ∈ s, ∑' l, wr ν (m - l) l * ‖f l a‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ => Y_reindex_bal f m a
    _ = ∑' l, ∑ m ∈ s, wr ν (m - l) l * ‖f l a‖ ^ 2 :=
        (Summable.tsum_finsetSum (fun m _ => hGm m)).symm
    _ ≤ ∑' l, (2 / 3) * modeSq l * Lam ν * ‖f l a‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun l => ?_) (summable_sum fun m _ => hGm m) ?_
        · rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← wr_tsum hν l]
          have himg : ∑ m ∈ s, wr ν (m - l) l = ∑ k ∈ s.image (fun m => m - l), wr ν k l := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact sub_left_injective hxy
          rw [himg]
          exact (wr_summable hν l).sum_le_tsum _ (fun k _ => wr_nonneg k l)
        · exact (hQs.mul_left ((2 / 3) * Lam ν)).congr (fun l => by ring)
    _ = (2 / 3) * Lam ν * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring

lemma nonlin_sq_nu (hν : 0 < ν) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (2 / 3) * (2 * π ^ 2 / ν) * Am ν f * gradSq f := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : ∀ a : Fin 3, Summable (fun l => modeSq l * ‖f l a‖ ^ 2) := fun a =>
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hAm : 0 ≤ Am ν f := by
    have h1 := lapSq_nn f
    have h2 := gradSq_nn f
    unfold Am
    positivity
  have hC0 : 0 ≤ 4 * π ^ 2 * Am ν f := mul_nonneg (by positivity) hAm
  have hG0 := gradSq_nn f
  have hB0 : 0 ≤ (2 / 3) * (2 * π ^ 2 / ν) * Am ν f * gradSq f := by
    have : 0 ≤ (2 / 3) * (2 * π ^ 2 / ν) := by positivity
    exact mul_nonneg (mul_nonneg this hAm) hG0
  have hpart : ∀ s : Finset Mode,
      ∑ m ∈ s, ∑ a, ‖nonlin f m a‖ ^ 2 ≤ (2 / 3) * (2 * π ^ 2 / ν) * Am ν f * gradSq f := by
    intro s
    have step : ∑ m ∈ s, ∑ a, ‖nonlin f m a‖ ^ 2 ≤ (2 / 3) * Lam ν * Am ν f * gradSq f := by
      rw [Finset.sum_comm]
      calc ∑ a, ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
          ≤ ∑ a : Fin 3, (4 * π ^ 2 * Am ν f) * ((2 / 3) * Lam ν * ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
            refine Finset.sum_le_sum fun a _ => ?_
            calc ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
                ≤ ∑ m ∈ s, (4 * π ^ 2 * Am ν f) * ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 :=
                  Finset.sum_le_sum fun m _ => nonlin_sq_bal_pt hν hf2 h0 hd m a
              _ = (4 * π ^ 2 * Am ν f) * ∑ m ∈ s, ∑' k, wr ν k (m - k) * ‖f (m - k) a‖ ^ 2 := by
                  rw [Finset.mul_sum]
              _ ≤ (4 * π ^ 2 * Am ν f) * ((2 / 3) * Lam ν * ∑' l, modeSq l * ‖f l a‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (sum_Y_bal hν hf2 a s) hC0
        _ = (4 * π ^ 2 * Am ν f) * ((2 / 3) * Lam ν * ∑ a : Fin 3, ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (2 / 3) * Lam ν * Am ν f * gradSq f := by
            rw [← Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
              (f := fun (a : Fin 3) (l : Mode) => modeSq l * ‖f l a‖ ^ 2) (fun a _ => hQs a)]
            have key : ∑' l, ∑ a : Fin 3, modeSq l * ‖f l a‖ ^ 2 = ∑' l, modeSq l * modeE f l :=
              tsum_congr fun l => by
                unfold modeE
                rw [Finset.mul_sum]
            rw [key, gradSq_eq_modeSq f]
            ring
    refine step.trans ?_
    have hL : Lam ν ≤ 2 * π ^ 2 / ν := (lattice_sum_bound hν).2
    have h23 : (2 / 3) * Lam ν ≤ (2 / 3) * (2 * π ^ 2 / ν) :=
      mul_le_mul_of_nonneg_left hL (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h23 hAm) hG0
  exact Real.tsum_le_of_sum_le (fun k => Finset.sum_nonneg fun a _ => sq_nonneg _) hpart

theorem nonlin_sq_balanced {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) :
    9 * π ^ 2 * (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) ^ 2 ≤ gradSq f ^ 3 * lapSq f := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hH0 := lapSq_nn f
  rcases eq_or_lt_of_le (gradSq_nn f) with hG | hG
  · have h := nonlin_sq_nu (ν := 1) one_pos hf2 h0 hd
    rw [← hN, ← hG, mul_zero] at h
    have : N = 0 := le_antisymm h hN0
    rw [this, ← hG]
    norm_num
  · have hgap : 4 * π ^ 2 * gradSq f ≤ lapSq f := by
      have h1 : HasSum (fun j => waveSq j * modeE f j) (gradSq f) := (gradSum_summable hf2).hasSum
      have h2 : HasSum (fun j => waveSq j ^ 2 * modeE f j) (lapSq f) := (lap_split hf2).summable.hasSum
      refine hasSum_le (fun k => ?_) (h1.mul_left (4 * π ^ 2)) h2
      by_cases hk : k = 0
      · subst hk
        have : modeE f 0 = 0 := by simp [modeE, h0]
        rw [this]
        simp
      · have hw : 4 * π ^ 2 ≤ waveSq k := by
          rw [waveSq_eq']
          nlinarith [one_le_modeSq' hk, Real.pi_pos]
        have hm := mul_nonneg (waveSq_nn k) (modeE_nn f k)
        nlinarith [mul_le_mul_of_nonneg_right hw hm]
    have hH : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) hG) hgap
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (gradSq f) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (lapSq f) := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.2 hG
    have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hH
    have eG : gradSq f = x ^ 2 := by rw [hx, Real.sq_sqrt hG.le]
    have eH : lapSq f = y ^ 2 := by rw [hy, Real.sq_sqrt hH.le]
    have hν : 0 < y / (2 * π * x) := div_pos hy0 (by positivity)
    have h := nonlin_sq_nu hν hf2 h0 hd
    rw [← hN] at h
    have e : (2 / 3) * (2 * π ^ 2 / (y / (2 * π * x))) * Am (y / (2 * π * x)) f * gradSq f
        = x ^ 3 * y / (3 * π) := by
      unfold Am
      rw [eG, eH]
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [e] at h
    have h2 : 3 * π * N ≤ x ^ 3 * y := by
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have h3 : (3 * π * N) ^ 2 ≤ (x ^ 3 * y) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hN0) h2 2
    rw [eG, eH]
    calc 9 * π ^ 2 * N ^ 2 = (3 * π * N) ^ 2 := by ring
      _ ≤ (x ^ 3 * y) ^ 2 := h3
      _ = (x ^ 2) ^ 3 * y ^ 2 := by ring

theorem field_balanced {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    9 * π ^ 2 * (∑' k, modeE f k) ^ 2 * stretching f ^ 4
        ≤ gradSq f ^ 3 * lapSq f * ((∑' k, modeE f k) * lapSq f - gradSq f ^ 2) ^ 2 ∧
      gradSq f ^ 2 ≤ (∑' k, modeE f k) * lapSq f := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  have hm : Summable (modeE f) :=
    (hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0 : ℝ) ≤ 3) h3)).summable
  have hn : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable h2 h0
  have hlm : Summable (fun k => modeE f k * waveSq k) :=
    (gradSum_summable h2).congr fun k => mul_comm _ _
  have hllm : Summable (fun k => modeE f k * waveSq k ^ 2) :=
    (lap_split h2).summable.congr fun k => mul_comm _ _
  have htt0 : HasSum (transfer f) 0 := transfer_cancels h2 hd hr
  have htt : Summable (fun k => -transfer f k) := htt0.summable.neg
  have hss : HasSum (fun k => waveSq k * transfer f k) (-stretching f) := stretching_survives h3 hd hr
  have hlt : Summable (fun k => waveSq k * -transfer f k) :=
    (hss.summable.neg).congr fun k => by ring
  have hz : ∑' k, -transfer f k = 0 := by rw [tsum_neg, htt0.tsum_eq, neg_zero]
  have hS : ∑' k, waveSq k * -transfer f k = stretching f := by
    have : ∑' k, waveSq k * -transfer f k = -∑' k, waveSq k * transfer f k := by
      rw [← tsum_neg]; exact tsum_congr fun k => by ring
    rw [this, hss.tsum_eq, neg_neg]
  have hG : ∑' k, modeE f k * waveSq k = gradSq f := tsum_congr fun k => mul_comm _ _
  have hH : ∑' k, modeE f k * waveSq k ^ 2 = lapSq f := tsum_congr fun k => mul_comm _ _
  have hGH : gradSq f ^ 2 ≤ (∑' k, modeE f k) * lapSq f := by
    have h := (E37P15.weighted_cs (A := modeE f) (C := waveSq) (fun k => modeE_nn f k)
      (fun k => waveSq_nn k) hm hllm).2
    rwa [hG, hH] at h
  refine ⟨?_, hGH⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ∑' k, modeE f k := ⟨_, rfl⟩
  rw [← he]
  rw [← he] at hGH
  have he0 : 0 ≤ e := by rw [he]; exact tsum_nonneg fun k => modeE_nn f k
  have hG0 := gradSq_nn f
  have hH0 := lapSq_nn f
  have hR0 : 0 ≤ gradSq f ^ 3 * lapSq f * (e * lapSq f - gradSq f ^ 2) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hG0 3) hH0) (sq_nonneg _)
  rcases eq_or_lt_of_le he0 with hez | hep
  · have e0 : 9 * π ^ 2 * e ^ 2 * stretching f ^ 4 = 0 := by rw [← hez]; ring
    rw [e0]
    exact hR0
  · have key := E37P16.spread_G (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
      (w := waveSq) (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k)
      (fun k => by simpa using E37P16.transfer_sq_le f k) hn hm hlm hllm htt hlt hz (he ▸ hep)
    rw [hS, hH, hG, ← he] at key
    have hNN : ∑' k, modeE (nonlin f) k = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := rfl
    have hbal := nonlin_sq_balanced h2 h0 hd
    rw [← hNN] at hbal
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, modeE (nonlin f) k := ⟨_, rfl⟩
    rw [← hN] at key hbal
    have hkey : e * stretching f ^ 2 ≤ N * (e * lapSq f - gradSq f ^ 2) := by
      have h := mul_le_mul_of_nonneg_left key hep.le
      have e1 : e * (N * (lapSq f - gradSq f ^ 2 / e)) = N * (e * lapSq f - gradSq f ^ 2) := by
        have hne : e ≠ 0 := hep.ne'
        field_simp
      rwa [e1] at h
    have hsq : (e * stretching f ^ 2) ^ 2 ≤ (N * (e * lapSq f - gradSq f ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hep.le (sq_nonneg _)) hkey 2
    calc 9 * π ^ 2 * e ^ 2 * stretching f ^ 4 = 9 * π ^ 2 * (e * stretching f ^ 2) ^ 2 := by ring
      _ ≤ 9 * π ^ 2 * (N * (e * lapSq f - gradSq f ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (9 * π ^ 2 * N ^ 2) * (e * lapSq f - gradSq f ^ 2) ^ 2 := by ring
      _ ≤ (gradSq f ^ 3 * lapSq f) * (e * lapSq f - gradSq f ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hbal (sq_nonneg _)

theorem production_balanced {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    ((∑' k, modeE f k) * stretching f) ^ 4 ≤
      ((∑' k, modeE f k) * gradSq f / (144 * π ^ 2)) *
        ((∑' k, modeE f k) * lapSq f + gradSq f ^ 2) ^ 4 := by
  obtain ⟨hb, _⟩ := field_balanced h3 hd hr h0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ∑' k, modeE f k := ⟨_, rfl⟩
  rw [← he] at hb ⊢
  have he0 : 0 ≤ e := by rw [he]; exact tsum_nonneg fun k => modeE_nn f k
  have hG0 := gradSq_nn f
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = e * lapSq f := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = gradSq f ^ 2 := ⟨_, rfl⟩
  have hcert : 16 * X * Y * (X - Y) ^ 2 ≤ (X + Y) ^ 4 := by
    have h : (X + Y) ^ 4 - 16 * X * Y * (X - Y) ^ 2 = (X ^ 2 - 6 * X * Y + Y ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (X ^ 2 - 6 * X * Y + Y ^ 2)]
  have h1 : 9 * π ^ 2 * (e * stretching f) ^ 4 ≤ (e * gradSq f) * (X * Y * (X - Y) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg e)
    calc 9 * π ^ 2 * (e * stretching f) ^ 4 = e ^ 2 * (9 * π ^ 2 * e ^ 2 * stretching f ^ 4) := by ring
      _ ≤ e ^ 2 * (gradSq f ^ 3 * lapSq f * (e * lapSq f - gradSq f ^ 2) ^ 2) := h
      _ = (e * gradSq f) * (X * Y * (X - Y) ^ 2) := by rw [hX, hY]; ring
  have h2 : (e * gradSq f) * (X * Y * (X - Y) ^ 2) ≤ (e * gradSq f) * ((X + Y) ^ 4 / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 hG0)
  rw [← hX, ← hY]
  have h3' : (e * stretching f) ^ 4 * (144 * π ^ 2) ≤ e * gradSq f * (X + Y) ^ 4 := by
    have h := h1.trans h2
    linarith
  have hpos : (0 : ℝ) < 144 * π ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h3'

end

end E37P20

#print axioms E37P20.wr_tsum
#print axioms E37P20.nonlin_sq_balanced
#print axioms E37P20.field_balanced
#print axioms E37P20.production_balanced
