import E37P29_Lattice_v1
import E37P20_Balanced_v1
import E37P24_JacobsFlux_v2

set_option autoImplicit false

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Centred

open E37P20

def gW (A B : ℝ) (k : Mode) : ℝ := if k = 0 then 0 else (modeSq k * ((modeSq k + A) * (modeSq k + B)))⁻¹
def Lam (A B : ℝ) : ℝ := ∑' k : Mode, lamG A B k
def wr (A B : ℝ) (k l : Mode) : ℝ := (modeSq l * modeSq k - dotM k l ^ 2) * gW A B k

variable {A B : ℝ}

structure Roots (A B : ℝ) : Prop where
  a0 : 0 ≤ A
  ab : A ≤ B
  b0 : 0 < B

lemma Roots.lat (r : Roots A B) : Summable (lamG A B) ∧ Lam A B < 2 * π ^ 2 / (Real.sqrt A + Real.sqrt B) :=
  lattice_two_roots r.a0 r.ab r.b0

lemma Roots.b0' (r : Roots A B) : 0 ≤ B := r.b0.le

lemma gW_nonneg (r : Roots A B) (k : Mode) : 0 ≤ gW A B k := by
  unfold gW
  split_ifs
  · exact le_rfl
  · have := modeSq_nonneg' k
    have := r.a0
    have := r.b0'
    positivity

lemma modeSq_mul_gW (r : Roots A B) (k : Mode) : modeSq k * gW A B k = lamG A B k := by
  unfold gW lamG
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    have m := modeSq_pos' hk
    have h1 : modeSq k + A ≠ 0 := by
      have := r.a0; positivity
    have h2 : modeSq k + B ≠ 0 := by
      have := r.b0'; positivity
    have := m.ne'
    field_simp

lemma abs_kk_gW_le (r : Roots A B) (k : Mode) (a b : Fin 3) :
    |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * gW A B k ≤ lamG A B k := by
  have h1 : |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| ≤ modeSq k := by
    rw [abs_mul]
    have ha := sq_le_modeSq' k a
    have hb := sq_le_modeSq' k b
    nlinarith [sq_nonneg (|((k a : ℤ) : ℝ)| - |((k b : ℤ) : ℝ)|), sq_abs ((k a : ℤ) : ℝ),
      sq_abs ((k b : ℤ) : ℝ)]
  calc |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * gW A B k ≤ modeSq k * gW A B k :=
        mul_le_mul_of_nonneg_right h1 (gW_nonneg r k)
    _ = lamG A B k := modeSq_mul_gW r k

lemma summable_kkg (r : Roots A B) (a b : Fin 3) :
    Summable (fun k : Mode => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) := by
  refine Summable.of_norm_bounded r.lat.1 (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gW_nonneg r k)]
  exact abs_kk_gW_le r k a b

lemma gW_equiv (e : Mode ≃ Mode) (he0 : e 0 = 0) (hsq : ∀ k, modeSq (e k) = modeSq k) (k : Mode) :
    gW A B (e k) = gW A B k := by
  unfold gW
  by_cases hk : k = 0
  · subst hk
    simp [he0]
  · have hne : e k ≠ 0 := fun h => hk (e.injective (h.trans he0.symm))
    rw [if_neg hk, if_neg hne, hsq]

lemma g_offdiag {a b : Fin 3} (hab : a ≠ b) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : Mode → ℝ, F = fun k => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k := ⟨_, rfl⟩
  have h := (flipEq a).tsum_eq F
  have h2 : ∑' k, F (flipEq a k) = - ∑' k, F k := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    have hy := gW_equiv (A := A) (B := B) (flipEq a) (flipEq_zero a) (modeSq_flip a) k
    have e1 : (flipEq a k) a = -(k a) := by simp [flipEq]
    have e2 : (flipEq a k) b = k b := by simp [flipEq, hab.symm]
    simp only [hF]
    rw [hy, e1, e2]
    push_cast
    ring
  have h3 : ∑' k, F k = 0 := by linarith
  simpa only [hF] using h3

lemma g_diag_swap (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k =
    ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k := by
  obtain ⟨F, hF⟩ : ∃ F : Mode → ℝ, F = fun k => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k := ⟨_, rfl⟩
  have h := (permEq (Equiv.swap a b)).tsum_eq F
  have h2 : ∑' k, F (permEq (Equiv.swap a b) k) =
      ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k := by
    refine tsum_congr fun k => ?_
    have hy := gW_equiv (A := A) (B := B) (permEq (Equiv.swap a b)) (permEq_zero _) (modeSq_perm _) k
    have e1 : (permEq (Equiv.swap a b) k) a = k b := by simp [permEq]
    simp only [hF]
    rw [hy, e1]
  rw [← h2, h, hF]

lemma g_diag_sum (r : Roots A B) :
    ∑ a : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k = Lam A B := by
  have h := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
    (f := fun (a : Fin 3) (k : Mode) => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k)
    (fun a _ => summable_kkg r a a)
  rw [← h]
  unfold Lam
  refine tsum_congr fun k => ?_
  rw [← modeSq_mul_gW r k]
  unfold modeSq
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma g_diag_val (r : Roots A B) (a : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k = Lam A B / 3 := by
  have h : ∑ b : Fin 3, ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k
      = ∑ b : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * gW A B k :=
    Finset.sum_congr rfl fun b _ => g_diag_swap b a
  rw [g_diag_sum r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith

lemma g_val (r : Roots A B) (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k = if a = b then Lam A B / 3 else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    exact g_diag_val r a
  · rw [if_neg h]
    exact g_offdiag h

lemma dot_sq_gW_le (r : Roots A B) (k l : Mode) : dotM k l ^ 2 * gW A B k ≤ modeSq l * lamG A B k := by
  calc dotM k l ^ 2 * gW A B k ≤ (modeSq k * modeSq l) * gW A B k :=
        mul_le_mul_of_nonneg_right (dotM_sq_le k l) (gW_nonneg r k)
    _ = modeSq l * lamG A B k := by rw [← modeSq_mul_gW r k]; ring

lemma summable_dot_sq_g (r : Roots A B) (l : Mode) : Summable (fun k => dotM k l ^ 2 * gW A B k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (gW_nonneg r k))
    (fun k => dot_sq_gW_le r k l) (r.lat.1.mul_left (modeSq l))

lemma dot_sq_g_tsum (r : Roots A B) (l : Mode) : ∑' k, dotM k l ^ 2 * gW A B k = modeSq l * Lam A B / 3 := by
  have hexp : ∀ k : Mode, dotM k l ^ 2 * gW A B k =
      ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) := by
    intro k
    unfold dotM
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hs : ∀ a b : Fin 3, Summable (fun k : Mode =>
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k)) :=
    fun a b => (summable_kkg r a b).mul_left _
  have hs2 : ∀ a : Fin 3, Summable (fun k : Mode => ∑ b : Fin 3,
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k)) :=
    fun a => summable_sum fun b _ => hs a b
  calc ∑' k, dotM k l ^ 2 * gW A B k
      = ∑' k : Mode, ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) := tsum_congr hexp
    _ = ∑ a : Fin 3, ∑' k : Mode, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) :=
        Summable.tsum_finsetSum (fun a _ => hs2 a)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑' k : Mode, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) :=
        Finset.sum_congr rfl fun a _ => Summable.tsum_finsetSum (fun b _ => hs a b)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        ∑' k : Mode, (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * gW A B k) := by
        simp only [tsum_mul_left]
    _ = ∑ a : Fin 3, ((l a : ℤ) : ℝ) ^ 2 * (Lam A B / 3) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g_val r, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
    _ = modeSq l * Lam A B / 3 := by
        rw [← Finset.sum_mul]
        unfold modeSq
        ring

lemma wr_eq (r : Roots A B) (k l : Mode) : wr A B k l = modeSq l * lamG A B k - dotM k l ^ 2 * gW A B k := by
  unfold wr
  rw [← modeSq_mul_gW r k]
  ring

lemma wr_nonneg (r : Roots A B) (k l : Mode) : 0 ≤ wr A B k l := by
  rw [wr_eq r]
  linarith [dot_sq_gW_le r k l]

lemma wr_le (r : Roots A B) (k l : Mode) : wr A B k l ≤ modeSq l * lamG A B k := by
  rw [wr_eq r]
  nlinarith [mul_nonneg (sq_nonneg (dotM k l)) (gW_nonneg r k)]

lemma wr_summable (r : Roots A B) (l : Mode) : Summable (fun k => wr A B k l) := by
  have := (r.lat.1.mul_left (modeSq l)).sub (summable_dot_sq_g r l)
  exact this.congr fun k => (wr_eq r k l).symm

theorem wr_tsum (r : Roots A B) (l : Mode) : ∑' k, wr A B k l = (2 / 3) * modeSq l * Lam A B := by
  have h1 := r.lat.1.mul_left (modeSq l)
  have e : ∑' k, wr A B k l = ∑' k, (modeSq l * lamG A B k - dotM k l ^ 2 * gW A B k) :=
    tsum_congr fun k => wr_eq r k l
  rw [e, h1.tsum_sub (summable_dot_sq_g r l), tsum_mul_left, dot_sq_g_tsum r]
  unfold Lam
  ring

def vW (A B : ℝ) (f : Field) (j : Mode) : ℝ :=
  aEu f j * Real.sqrt ((modeSq j + A) * (modeSq j + B))
def Wm (A B : ℝ) (f : Field) : ℝ :=
  lapSq f / (16 * π ^ 4) + (A + B) * (gradSq f / (4 * π ^ 2)) + A * B * total f

lemma vW_sq (r : Roots A B) (f : Field) (j : Mode) :
    vW A B f j ^ 2 = (modeSq j + A) * (modeSq j + B) * modeE f j := by
  have h0 := modeSq_nonneg' j
  have := r.a0
  have := r.b0'
  unfold vW aEu
  rw [mul_pow, Real.sq_sqrt (modeE_nn f j), Real.sq_sqrt (by positivity)]
  ring

lemma vW_sq_hasSum (r : Roots A B) {f : Field} (hf2 : InHs 2 f) :
    HasSum (fun j => vW A B f j ^ 2) (Wm A B f) := by
  have h1 : HasSum (fun j => waveSq j ^ 2 * modeE f j) (lapSq f) := (lap_split hf2).summable.hasSum
  have h2 : HasSum (fun j => waveSq j * modeE f j) (gradSq f) := (gradSum_summable hf2).hasSum
  have h3 : HasSum (fun j => modeE f j) (total f) :=
    ((hasSum_l2 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) hf2)).summable).hasSum
  have h := ((h1.mul_left (16 * π ^ 4)⁻¹).add (h2.mul_left ((A + B) * (4 * π ^ 2)⁻¹))).add
    (h3.mul_left (A * B))
  have e : (16 * π ^ 4)⁻¹ * lapSq f + (A + B) * (4 * π ^ 2)⁻¹ * gradSq f + A * B * total f = Wm A B f := by
    unfold Wm
    ring
  rw [e] at h
  refine h.congr_fun fun j => ?_
  have h1 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [vW_sq r, waveSq_eq']
  field_simp
  ring

lemma T_sq_le (r : Roots A B) {f : Field} (hd : DivFree f) (h0 : f 0 = 0) (m : Mode) (a : Fin 3) (k : Mode) :
    ‖Tt f m a k‖ ^ 2 ≤ vW A B f k ^ 2 * (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  unfold Tt
  by_cases hk : k = 0
  · subst hk
    have h : (∑ i, f 0 i * (((m - 0) i : ℤ) : ℂ)) = 0 := by simp [h0]
    rw [h, zero_mul, norm_zero]
    exact le_trans (le_of_eq (by norm_num))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (wr_nonneg r _ _) (sq_nonneg _)))
  · rw [norm_mul, mul_pow]
    have hp := pairing_perp f hd hk (m - k)
    have hN : 0 ≤ ‖f (m - k) a‖ ^ 2 := sq_nonneg _
    have hs := modeSq_pos' hk
    have h1 : modeSq k + A ≠ 0 := by
      have := r.a0; positivity
    have h2 : modeSq k + B ≠ 0 := by
      have := r.b0'; positivity
    have e : vW A B f k ^ 2 * (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2)
        = (modeE f k * (modeSq (m - k) - dotM k (m - k) ^ 2 / modeSq k)) * ‖f (m - k) a‖ ^ 2 := by
      rw [vW_sq r]
      unfold wr gW
      rw [if_neg hk]
      have := hs.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hp hN

lemma Y_summable (r : Roots A B) {f : Field} (hf2 : InHs 2 f) (m : Mode) (a : Fin 3) :
    Summable (fun k => wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = ∑' l, modeSq l * modeE f l := ⟨_, rfl⟩
  have hG := modeSq_modeE_summable hf2
  have hbd : ∀ k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ lamG A B k * Γ := by
    intro k
    have h1 := wr_le r k (m - k)
    have h2 := comp_le_modeE f (m - k) a
    have h3 : modeSq (m - k) * modeE f (m - k) ≤ Γ := by
      rw [hΓ]
      exact hG.le_tsum (m - k) (fun j _ => mul_nonneg (modeSq_nonneg' j) (modeE_nn f j))
    have hN := sq_nonneg ‖f (m - k) a‖
    have hz := lamG_nonneg r.a0 r.b0' k
    calc wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ (modeSq (m - k) * lamG A B k) * ‖f (m - k) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hN
      _ = lamG A B k * (modeSq (m - k) * ‖f (m - k) a‖ ^ 2) := by ring
      _ ≤ lamG A B k * (modeSq (m - k) * modeE f (m - k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (modeSq_nonneg' _)) hz
      _ ≤ lamG A B k * Γ := mul_le_mul_of_nonneg_left h3 hz
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (wr_nonneg r k (m - k)) (sq_nonneg _)) hbd
    (r.lat.1.mul_right Γ)

lemma nonlin_sq_pt (r : Roots A B) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f)
    (m : Mode) (a : Fin 3) :
    ‖nonlin f m a‖ ^ 2 ≤ 4 * π ^ 2 * Wm A B f * ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 := by
  have hYs := Y_summable r hf2 m a
  have hY0 : ∀ k, 0 ≤ wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    fun k => mul_nonneg (wr_nonneg r _ _) (sq_nonneg _)
  have hu0 : ∀ k, 0 ≤ vW A B f k := fun k => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv0 : ∀ k, 0 ≤ Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) := fun k => Real.sqrt_nonneg _
  have hsv : Summable (fun k => Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2) :=
    hYs.congr fun k => (Real.sq_sqrt (hY0 k)).symm
  have hA := vW_sq_hasSum r hf2
  obtain ⟨hs, hcs⟩ := E37P15.cs_tsum_sq hu0 hv0 hA.summable hsv
  have hsq : ∑' k, Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2 =
      ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    tsum_congr fun k => Real.sq_sqrt (hY0 k)
  rw [hsq, hA.tsum_eq] at hcs
  have hTle : ∀ k, ‖Tt f m a k‖ ≤ vW A B f k * Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    intro k
    have h := T_sq_le r hd h0 m a k
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hu0 k) (hv0 k))).1 ?_
    rw [mul_pow, Real.sq_sqrt (hY0 k)]
    exact h
  have hTs : Summable (fun k => ‖Tt f m a k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hTle hs
  have hn : ‖nonlin f m a‖ ≤
      2 * π * ∑' k, vW A B f k * Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    rw [nonlin_eq', norm_mul, norm_two_pi_I]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑' k, Tt f m a k‖ ≤ ∑' k, ‖Tt f m a k‖ := norm_tsum_le_tsum_norm hTs
      _ ≤ ∑' k, vW A B f k * Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) :=
          hTs.tsum_le_tsum hTle hs
  calc ‖nonlin f m a‖ ^ 2
      ≤ (2 * π * ∑' k, vW A B f k * Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = 4 * π ^ 2 * (∑' k, vW A B f k * Real.sqrt (wr A B k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 := by ring
    _ ≤ 4 * π ^ 2 * (Wm A B f * ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 4 * π ^ 2 * Wm A B f * ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 := by ring

lemma Y_reindex (f : Field) (m : Mode) (a : Fin 3) :
    ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 = ∑' l, wr A B (m - l) l * ‖f l a‖ ^ 2 := by
  have h := (Equiv.subLeft m).tsum_eq (fun k : Mode => wr A B k (m - k) * ‖f (m - k) a‖ ^ 2)
  rw [← h]
  refine tsum_congr fun l => ?_
  simp

lemma sum_Y (r : Roots A B) {f : Field} (hf2 : InHs 2 f) (a : Fin 3) (s : Finset Mode) :
    ∑ m ∈ s, ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 ≤
      (2 / 3) * Lam A B * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : Summable (fun l => modeSq l * ‖f l a‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hGm : ∀ m : Mode, Summable (fun l => wr A B (m - l) l * ‖f l a‖ ^ 2) := fun m =>
    ((Equiv.subLeft m).summable_iff.2 (Y_summable r hf2 m a)).congr (fun l => by simp)
  calc ∑ m ∈ s, ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2
      = ∑ m ∈ s, ∑' l, wr A B (m - l) l * ‖f l a‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ => Y_reindex f m a
    _ = ∑' l, ∑ m ∈ s, wr A B (m - l) l * ‖f l a‖ ^ 2 :=
        (Summable.tsum_finsetSum (fun m _ => hGm m)).symm
    _ ≤ ∑' l, (2 / 3) * modeSq l * Lam A B * ‖f l a‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun l => ?_) (summable_sum fun m _ => hGm m) ?_
        · rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← wr_tsum r l]
          have himg : ∑ m ∈ s, wr A B (m - l) l = ∑ k ∈ s.image (fun m => m - l), wr A B k l := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact sub_left_injective hxy
          rw [himg]
          exact (wr_summable r l).sum_le_tsum _ (fun k _ => wr_nonneg r k l)
        · exact (hQs.mul_left ((2 / 3) * Lam A B)).congr (fun l => by ring)
    _ = (2 / 3) * Lam A B * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring

lemma Lam_nonneg (r : Roots A B) : 0 ≤ Lam A B := tsum_nonneg (lamG_nonneg r.a0 r.b0')

theorem nonlin_sq_two (r : Roots A B) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (2 / 3) * Lam A B * Wm A B f * gradSq f := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : ∀ a : Fin 3, Summable (fun l => modeSq l * ‖f l a‖ ^ 2) := fun a =>
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hWm : 0 ≤ Wm A B f := by
    have h := (vW_sq_hasSum r hf2).nonneg (fun j => sq_nonneg _)
    exact h
  have hC0 : 0 ≤ 4 * π ^ 2 * Wm A B f := mul_nonneg (by positivity) hWm
  have hG0 := gradSq_nn f
  have hpart : ∀ s : Finset Mode,
      ∑ m ∈ s, ∑ a, ‖nonlin f m a‖ ^ 2 ≤ (2 / 3) * Lam A B * Wm A B f * gradSq f := by
    intro s
    rw [Finset.sum_comm]
    calc ∑ a, ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
        ≤ ∑ a : Fin 3, (4 * π ^ 2 * Wm A B f) * ((2 / 3) * Lam A B * ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
              ≤ ∑ m ∈ s, (4 * π ^ 2 * Wm A B f) * ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 :=
                Finset.sum_le_sum fun m _ => nonlin_sq_pt r hf2 h0 hd m a
            _ = (4 * π ^ 2 * Wm A B f) * ∑ m ∈ s, ∑' k, wr A B k (m - k) * ‖f (m - k) a‖ ^ 2 := by
                rw [Finset.mul_sum]
            _ ≤ (4 * π ^ 2 * Wm A B f) * ((2 / 3) * Lam A B * ∑' l, modeSq l * ‖f l a‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_Y r hf2 a s) hC0
      _ = (4 * π ^ 2 * Wm A B f) * ((2 / 3) * Lam A B * ∑ a : Fin 3, ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (2 / 3) * Lam A B * Wm A B f * gradSq f := by
          rw [← Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
            (f := fun (a : Fin 3) (l : Mode) => modeSq l * ‖f l a‖ ^ 2) (fun a _ => hQs a)]
          have key : ∑' l, ∑ a : Fin 3, modeSq l * ‖f l a‖ ^ 2 = ∑' l, modeSq l * modeE f l :=
            tsum_congr fun l => by
              unfold modeE
              rw [Finset.mul_sum]
          rw [key, gradSq_eq_modeSq f]
          ring
  exact Real.tsum_le_of_sum_le (fun k => Finset.sum_nonneg fun a _ => sq_nonneg _) hpart

theorem nonlin_sq_two_lt (r : Roots A B) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f)
    (hG : 0 < gradSq f) (hW : 0 < Wm A B f) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2
      < (2 / 3) * (2 * π ^ 2 / (Real.sqrt A + Real.sqrt B)) * Wm A B f * gradSq f := by
  refine lt_of_le_of_lt (nonlin_sq_two r hf2 h0 hd) ?_
  have h : (2 / 3) * Lam A B < (2 / 3) * (2 * π ^ 2 / (Real.sqrt A + Real.sqrt B)) :=
    mul_lt_mul_of_pos_left r.lat.2 (by norm_num)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hW) hG

def mu (f : Field) : ℝ := gradSq f / (4 * π ^ 2 * total f)

theorem centred_spread {f : Field} (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (hy : 5 * gradSq f ^ 2 ≤ total f * lapSq f) :
    9 * π ^ 2 * total f * (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) ^ 2
      < gradSq f ^ 3 * (total f * lapSq f - gradSq f ^ 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have N0 : 0 ≤ N := by rw [hN]; exact tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = mu f := ⟨_, rfl⟩
  have pi0 := Real.pi_pos
  have m0 : 0 < m := by rw [hm]; unfold mu; positivity
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = total f * lapSq f / gradSq f ^ 2 - 1 := ⟨_, rfl⟩
  have y4 : 4 ≤ y := by
    rw [hyd, le_sub_iff_add_le, le_div_iff₀ (pow_pos hG 2)]
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (y * (y - 4)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have s2 : s ^ 2 = y * (y - 4) := by rw [hs, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  have sle : s ≤ y - 2 := by
    have : s ^ 2 ≤ (y - 2) ^ 2 := by rw [s2]; nlinarith
    exact (pow_le_pow_iff_left₀ s0 (by linarith) two_ne_zero).1 this
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = m * ((y - 2) - s) / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((y - 2) + s) / 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ A := by rw [hA]; exact div_nonneg (mul_nonneg m0.le (by linarith)) two_pos.le
  have b0 : 0 < B := by rw [hB]; exact div_pos (mul_pos m0 (by linarith)) two_pos
  have ab : A ≤ B := by
    rw [hA, hB]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) m0.le) two_pos.le
  have r : Roots A B := ⟨a0, ab, b0⟩
  have sum : A + B = m * (y - 2) := by rw [hA, hB]; ring
  have prod : A * B = m ^ 2 := by
    rw [hA, hB]
    have e : m * ((y - 2) - s) / 2 * (m * ((y - 2) + s) / 2) = m ^ 2 * ((y - 2) ^ 2 - s ^ 2) / 4 := by ring
    rw [e, s2]; ring
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt A + Real.sqrt B := ⟨_, rfl⟩
  have R2 : R ^ 2 = m * y := by
    have a := Real.sq_sqrt a0
    have b := Real.sq_sqrt b0.le
    have p : Real.sqrt A * Real.sqrt B = m := by
      rw [← Real.sqrt_mul a0, prod, Real.sqrt_sq m0.le]
    have e : R ^ 2 = Real.sqrt A ^ 2 + Real.sqrt B ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [hR]; ring
    rw [e, a, b, p, sum]; ring
  have R0 : 0 < R := by
    rw [hR]; exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 b0)
  have eH : lapSq f = (y + 1) * gradSq f ^ 2 / total f := by
    rw [hyd]
    have := hG.ne'
    have := he.ne'
    field_simp
    ring
  have eW : Wm A B f = y * gradSq f ^ 2 / (8 * π ^ 4 * total f) := by
    unfold Wm
    rw [sum, prod, eH, hm]
    unfold mu
    have := he.ne'
    have := pi0.ne'
    field_simp
    ring
  have W0 : 0 < Wm A B f := by
    rw [eW]
    exact div_pos (mul_pos (by linarith) (pow_pos hG 2)) (by positivity)
  have h := nonlin_sq_two_lt r c.h2 c.mean c.div hG W0
  rw [← hN, ← hR, eW] at h
  have h1 : 6 * π ^ 2 * total f * (N * R) < y * gradSq f ^ 3 := by
    have e : (2 / 3) * (2 * π ^ 2 / R) * (y * gradSq f ^ 2 / (8 * π ^ 4 * total f)) * gradSq f
        = y * gradSq f ^ 3 / (6 * π ^ 2 * total f * R) := by
      have := R0.ne'
      have := he.ne'
      have := pi0.ne'
      field_simp
      ring
    rw [e, lt_div_iff₀ (by positivity)] at h
    linarith
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg (by positivity) (mul_nonneg N0 R0.le)) two_ne_zero
  have eR : R ^ 2 = gradSq f * y / (4 * π ^ 2 * total f) := by
    rw [R2, hm]; unfold mu
    have := he.ne'
    have := pi0.ne'
    field_simp
  have l : (6 * π ^ 2 * total f * (N * R)) ^ 2
      = (9 * π ^ 2 * total f * N ^ 2) * (y * gradSq f) := by
    have e : (6 * π ^ 2 * total f * (N * R)) ^ 2 = 36 * π ^ 4 * total f ^ 2 * N ^ 2 * R ^ 2 := by ring
    rw [e, eR]
    have := he.ne'
    have := pi0.ne'
    field_simp
    ring
  have rr : (y * gradSq f ^ 3) ^ 2 = (gradSq f ^ 5 * y) * (y * gradSq f) := by ring
  rw [l, rr] at h2
  have h3 := lt_of_mul_lt_mul_right h2 (mul_nonneg (by linarith) hG.le)
  have e : gradSq f ^ 3 * (total f * lapSq f - gradSq f ^ 2) = gradSq f ^ 5 * y := by
    rw [hyd]
    have := hG.ne'
    field_simp
  rw [e]; exact h3

theorem centred_double {f : Field} (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) :
    144 * π ^ 2 * total f * (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) ^ 2
      < gradSq f * (total f * lapSq f + 3 * gradSq f ^ 2) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have N0 : 0 ≤ N := by rw [hN]; exact tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = mu f := ⟨_, rfl⟩
  have pi0 := Real.pi_pos
  have m0 : 0 < m := by rw [hm]; unfold mu; positivity
  have r : Roots m m := ⟨m0.le, le_rfl, m0⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt m + Real.sqrt m := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; have := Real.sqrt_pos.2 m0; positivity
  have R2 : R ^ 2 = 4 * m := by
    have a := Real.sq_sqrt m0.le
    have e : R ^ 2 = 4 * Real.sqrt m ^ 2 := by rw [hR]; ring
    rw [e, a]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = total f * lapSq f + 3 * gradSq f ^ 2 := ⟨_, rfl⟩
  have X0 : 0 < X := by
    rw [hX]
    have h1 := mul_nonneg he.le (lapSq_nn f)
    have h2 := pow_pos hG 2
    linarith
  have eW : Wm m m f = X / (16 * π ^ 4 * total f) := by
    unfold Wm
    rw [hm, hX]; unfold mu
    have := he.ne'
    have := pi0.ne'
    field_simp
    ring
  have W0 : 0 < Wm m m f := by rw [eW]; exact div_pos X0 (by positivity)
  have h := nonlin_sq_two_lt r c.h2 c.mean c.div hG W0
  rw [← hN, ← hR, eW] at h
  have h1 : 12 * π ^ 2 * total f * (N * R) < X * gradSq f := by
    have e : (2 / 3) * (2 * π ^ 2 / R) * (X / (16 * π ^ 4 * total f)) * gradSq f
        = X * gradSq f / (12 * π ^ 2 * total f * R) := by
      have := R0.ne'
      have := he.ne'
      have := pi0.ne'
      field_simp
      ring
    rw [e, lt_div_iff₀ (by positivity)] at h
    linarith
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg (by positivity) (mul_nonneg N0 R0.le)) two_ne_zero
  have l : (12 * π ^ 2 * total f * (N * R)) ^ 2 = (144 * π ^ 2 * total f * N ^ 2) * gradSq f := by
    have e : (12 * π ^ 2 * total f * (N * R)) ^ 2 = 144 * π ^ 4 * total f ^ 2 * N ^ 2 * R ^ 2 := by ring
    rw [e, R2, hm]; unfold mu
    have := he.ne'
    have := pi0.ne'
    field_simp
  have rr : (X * gradSq f) ^ 2 = (X ^ 2 * gradSq f) * gradSq f := by ring
  rw [l, rr] at h2
  have h3 := lt_of_mul_lt_mul_right h2 hG.le
  have e : gradSq f * (total f * lapSq f + 3 * gradSq f ^ 2) ^ 2 = X ^ 2 * gradSq f := by
    rw [hX]; ring
  rw [e]; exact h3

end Jacobs.Geometry.Centred

#print axioms Jacobs.Geometry.Centred.centred_spread
#print axioms Jacobs.Geometry.Centred.centred_double
