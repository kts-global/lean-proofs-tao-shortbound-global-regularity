import E37P15_Direct_v2

open Set MeasureTheory
open OpenObligations.Torus
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

def dotM (k l : Mode) : ℝ := ∑ i, ((k i : ℤ) : ℝ) * ((l i : ℤ) : ℝ)
def zInv (k : Mode) : ℝ := if k = 0 then 0 else ((modeSq k)⁻¹) ^ 2
def yInv (k : Mode) : ℝ := if k = 0 then 0 else ((modeSq k)⁻¹) ^ 3
def wperp (k l : Mode) : ℝ := if k = 0 then 0 else (modeSq l - dotM k l ^ 2 / modeSq k) / (modeSq k) ^ 2

lemma Zlat_eq_tsum : Zlat = ∑' k, zInv k := rfl

lemma modeSq_pos' {k : Mode} (hk : k ≠ 0) : 0 < modeSq k := by
  have := one_le_modeSq' hk
  linarith

lemma sq_le_modeSq' (k : Mode) (a : Fin 3) : ((k a : ℤ) : ℝ) ^ 2 ≤ modeSq k := by
  unfold modeSq
  exact Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)

lemma dotM_sq_le (k l : Mode) : dotM k l ^ 2 ≤ modeSq k * modeSq l := by
  unfold dotM modeSq
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma zInv_summable : Summable zInv := by
  unfold zInv
  exact Zlat_summable

lemma zInv_nonneg (k : Mode) : 0 ≤ zInv k := by
  unfold zInv
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma yInv_nonneg (k : Mode) : 0 ≤ yInv k := by
  unfold yInv
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (inv_nonneg.2 (modeSq_nonneg' k)) 3

lemma modeSq_mul_yInv (k : Mode) : modeSq k * yInv k = zInv k := by
  unfold yInv zInv
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    have := modeSq_pos' hk
    field_simp

lemma abs_kk_yInv_le (k : Mode) (a b : Fin 3) :
    |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * yInv k ≤ zInv k := by
  have h1 : |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| ≤ modeSq k := by
    rw [abs_mul]
    have ha := sq_le_modeSq' k a
    have hb := sq_le_modeSq' k b
    nlinarith [sq_nonneg (|((k a : ℤ) : ℝ)| - |((k b : ℤ) : ℝ)|), sq_abs ((k a : ℤ) : ℝ),
      sq_abs ((k b : ℤ) : ℝ)]
  calc |((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ)| * yInv k ≤ modeSq k * yInv k :=
        mul_le_mul_of_nonneg_right h1 (yInv_nonneg k)
    _ = zInv k := modeSq_mul_yInv k

lemma summable_kk (a b : Fin 3) :
    Summable (fun k : Mode => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) := by
  refine Summable.of_norm_bounded zInv_summable (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (yInv_nonneg k)]
  exact abs_kk_yInv_le k a b

def flipEq (a : Fin 3) : Mode ≃ Mode where
  toFun k := fun i => if i = a then -(k i) else k i
  invFun k := fun i => if i = a then -(k i) else k i
  left_inv k := by funext i; by_cases h : i = a <;> simp [h]
  right_inv k := by funext i; by_cases h : i = a <;> simp [h]

def permEq (σ : Equiv.Perm (Fin 3)) : Mode ≃ Mode where
  toFun k := fun i => k (σ i)
  invFun k := fun i => k (σ.symm i)
  left_inv k := by funext i; simp
  right_inv k := by funext i; simp

lemma flipEq_zero (a : Fin 3) : flipEq a 0 = 0 := by
  funext i
  by_cases h : i = a <;> simp [flipEq, h]

lemma permEq_zero (σ : Equiv.Perm (Fin 3)) : permEq σ 0 = 0 := by
  funext i
  simp [permEq]

lemma modeSq_flip (a : Fin 3) (k : Mode) : modeSq (flipEq a k) = modeSq k := by
  unfold modeSq
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = a <;> simp [flipEq, h]

lemma modeSq_perm (σ : Equiv.Perm (Fin 3)) (k : Mode) : modeSq (permEq σ k) = modeSq k := by
  unfold modeSq
  exact Equiv.sum_comp σ (fun i => ((k i : ℤ) : ℝ) ^ 2)

lemma yInv_equiv (e : Mode ≃ Mode) (he0 : e 0 = 0) (hsq : ∀ k, modeSq (e k) = modeSq k) (k : Mode) :
    yInv (e k) = yInv k := by
  unfold yInv
  by_cases hk : k = 0
  · subst hk
    simp [he0]
  · have hne : e k ≠ 0 := fun h => hk (e.injective (h.trans he0.symm))
    rw [if_neg hk, if_neg hne, hsq]

lemma c_offdiag {a b : Fin 3} (hab : a ≠ b) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k = 0 := by
  set F : Mode → ℝ := fun k => ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k with hF
  have h := (flipEq a).tsum_eq F
  have h2 : ∑' k, F (flipEq a k) = - ∑' k, F k := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    have hy := yInv_equiv (flipEq a) (flipEq_zero a) (modeSq_flip a) k
    have e1 : (flipEq a k) a = -(k a) := by simp [flipEq]
    have e2 : (flipEq a k) b = k b := by simp [flipEq, hab.symm]
    simp only [hF]
    rw [hy, e1, e2]
    push_cast
    ring
  linarith

lemma c_diag_swap (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k =
    ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k := by
  set F : Mode → ℝ := fun k => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k with hF
  have h := (permEq (Equiv.swap a b)).tsum_eq F
  rw [← h]
  refine tsum_congr fun k => ?_
  have hy := yInv_equiv (permEq (Equiv.swap a b)) (permEq_zero _) (modeSq_perm _) k
  have e1 : (permEq (Equiv.swap a b) k) a = k b := by simp [permEq]
  simp only [hF]
  rw [hy, e1]

lemma c_diag_sum :
    ∑ a : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k = Zlat := by
  have h := Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
    (f := fun (a : Fin 3) (k : Mode) => ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k)
    (fun a _ => summable_kk a a)
  rw [← h, Zlat_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [← modeSq_mul_yInv k]
  unfold modeSq
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma c_diag_val (a : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k = Zlat / 3 := by
  have h : ∑ b : Fin 3, ∑' k : Mode, ((k b : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k
      = ∑ b : Fin 3, ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k a : ℤ) : ℝ) * yInv k :=
    Finset.sum_congr rfl fun b _ => c_diag_swap b a
  rw [c_diag_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith

lemma c_val (a b : Fin 3) :
    ∑' k : Mode, ((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k = if a = b then Zlat / 3 else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    exact c_diag_val a
  · rw [if_neg h]
    exact c_offdiag h

lemma wperp_eq (k l : Mode) : wperp k l = modeSq l * zInv k - dotM k l ^ 2 * yInv k := by
  unfold wperp zInv yInv
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk, if_neg hk]
    have := modeSq_pos' hk
    field_simp

lemma dot_sq_yInv_le (k l : Mode) : dotM k l ^ 2 * yInv k ≤ modeSq l * zInv k := by
  calc dotM k l ^ 2 * yInv k ≤ (modeSq k * modeSq l) * yInv k :=
        mul_le_mul_of_nonneg_right (dotM_sq_le k l) (yInv_nonneg k)
    _ = modeSq l * zInv k := by rw [← modeSq_mul_yInv k]; ring

lemma summable_dot_sq (l : Mode) : Summable (fun k => dotM k l ^ 2 * yInv k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (yInv_nonneg k))
    (fun k => dot_sq_yInv_le k l) (zInv_summable.mul_left (modeSq l))

lemma dot_sq_tsum (l : Mode) : ∑' k, dotM k l ^ 2 * yInv k = modeSq l * Zlat / 3 := by
  have hexp : ∀ k : Mode, dotM k l ^ 2 * yInv k =
      ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) := by
    intro k
    unfold dotM
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hs : ∀ a b : Fin 3, Summable (fun k : Mode =>
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k)) :=
    fun a b => (summable_kk a b).mul_left _
  have hs2 : ∀ a : Fin 3, Summable (fun k : Mode => ∑ b : Fin 3,
      (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) * (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k)) :=
    fun a => summable_sum fun b _ => hs a b
  calc ∑' k, dotM k l ^ 2 * yInv k
      = ∑' k : Mode, ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) := tsum_congr hexp
    _ = ∑ a : Fin 3, ∑' k : Mode, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) :=
        Summable.tsum_finsetSum (fun a _ => hs2 a)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑' k : Mode, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) :=
        Finset.sum_congr rfl fun a _ => Summable.tsum_finsetSum (fun b _ => hs a b)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (((l a : ℤ) : ℝ) * ((l b : ℤ) : ℝ)) *
        ∑' k : Mode, (((k a : ℤ) : ℝ) * ((k b : ℤ) : ℝ) * yInv k) := by
        simp only [tsum_mul_left]
    _ = ∑ a : Fin 3, ((l a : ℤ) : ℝ) ^ 2 * (Zlat / 3) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [c_val, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
    _ = modeSq l * Zlat / 3 := by
        rw [← Finset.sum_mul]
        unfold modeSq
        ring

theorem wperp_summable (l : Mode) : Summable (fun k => wperp k l) := by
  have := (zInv_summable.mul_left (modeSq l)).sub (summable_dot_sq l)
  refine this.congr fun k => ?_
  rw [wperp_eq]

theorem wperp_nonneg (k l : Mode) : 0 ≤ wperp k l := by
  rw [wperp_eq]
  linarith [dot_sq_yInv_le k l]

theorem wperp_le (k l : Mode) : wperp k l ≤ modeSq l * zInv k := by
  rw [wperp_eq]
  nlinarith [mul_nonneg (sq_nonneg (dotM k l)) (yInv_nonneg k)]

theorem wperp_tsum (l : Mode) : ∑' k, wperp k l = (2 / 3) * modeSq l * Zlat := by
  have h1 := zInv_summable.mul_left (modeSq l)
  have e : ∑' k, wperp k l = ∑' k, (modeSq l * zInv k - dotM k l ^ 2 * yInv k) :=
    tsum_congr fun k => wperp_eq k l
  rw [e, h1.tsum_sub (summable_dot_sq l), tsum_mul_left, dot_sq_tsum, ← Zlat_eq_tsum]
  ring

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.c_offdiag
#print axioms OpenObligations.Torus.Energy.c_diag_val
#print axioms OpenObligations.Torus.Energy.dot_sq_tsum
#print axioms OpenObligations.Torus.Energy.wperp_summable
#print axioms OpenObligations.Torus.Energy.wperp_nonneg
#print axioms OpenObligations.Torus.Energy.wperp_le
#print axioms OpenObligations.Torus.Energy.wperp_tsum
