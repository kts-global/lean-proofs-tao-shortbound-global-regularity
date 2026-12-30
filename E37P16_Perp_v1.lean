import E37P16_Lattice_v1

open Set MeasureTheory
open OpenObligations.Torus
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

lemma comp_le_modeE (f : Field) (l : Mode) (a : Fin 3) : ‖f l a‖ ^ 2 ≤ modeE f l := by
  unfold modeE
  exact Finset.single_le_sum (f := fun a => ‖f l a‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)

lemma modeSq_modeE_summable {f : Field} (hf2 : InHs 2 f) : Summable (fun l => modeSq l * modeE f l) := by
  have h := (gradSum_summable hf2).mul_left (4 * π ^ 2)⁻¹
  refine h.congr fun l => ?_
  rw [waveSq_eq']
  have : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

lemma gradSq_eq_modeSq (f : Field) : gradSq f = 4 * π ^ 2 * ∑' l, modeSq l * modeE f l := by
  unfold gradSq
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by rw [waveSq_eq']; ring

lemma vW_sq_eq (f : Field) (j : Mode) :
    vW f j ^ 2 = (16 * π ^ 4)⁻¹ * (waveSq j ^ 2 * modeE f j) := by
  have hne : (16 * π ^ 4 : ℝ) ≠ 0 := by positivity
  unfold vW aEu
  rw [mul_pow, Real.sq_sqrt (modeE_nn f j), waveSq_eq']
  first | (field_simp; ring) | field_simp | ring

lemma vW_sq_summable {f : Field} (hf2 : InHs 2 f) : Summable (fun j => vW f j ^ 2) :=
  ((lap_split hf2).summable.mul_left (16 * π ^ 4)⁻¹).congr fun j => (vW_sq_eq f j).symm

lemma vW_sq_tsum {f : Field} : ∑' j, vW f j ^ 2 = lapSq f / (16 * π ^ 4) := by
  rw [tsum_congr (vW_sq_eq f), tsum_mul_left]
  unfold lapSq
  ring

lemma perp_nonneg (k l : Mode) (hk : k ≠ 0) : 0 ≤ modeSq l - dotM k l ^ 2 / modeSq k := by
  have hs := modeSq_pos' hk
  have h1 := dotM_sq_le k l
  have h2 : dotM k l ^ 2 / modeSq k ≤ modeSq l := by
    rw [div_le_iff₀ hs]
    linarith [mul_comm (modeSq k) (modeSq l)]
  linarith

lemma pairing_perp (f : Field) (hd : DivFree f) {k : Mode} (hk : k ≠ 0) (l : Mode) :
    ‖∑ i, f k i * (((l i : ℤ)) : ℂ)‖ ^ 2 ≤ modeE f k * (modeSq l - dotM k l ^ 2 / modeSq k) := by
  have hs := modeSq_pos' hk
  set c : ℝ := dotM k l / modeSq k with hc
  set w : Fin 3 → ℝ := fun i => ((l i : ℤ) : ℝ) - c * ((k i : ℤ) : ℝ) with hw
  have hdk : ∑ i, f k i * (((k i : ℤ)) : ℂ) = 0 := by
    have := hd k
    calc ∑ i, f k i * (((k i : ℤ)) : ℂ) = ∑ i, (((k i : ℤ)) : ℂ) * f k i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 0 := this
  have e1 : ∑ i, f k i * (((l i : ℤ)) : ℂ) = ∑ i, f k i * ((w i : ℝ) : ℂ) := by
    have h : ∑ i, f k i * ((w i : ℝ) : ℂ) =
        ∑ i, f k i * (((l i : ℤ)) : ℂ) - (c : ℂ) * ∑ i, f k i * (((k i : ℤ)) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hw]
      push_cast
      ring
    rw [h, hdk]
    ring
  have h1 : ‖∑ i, f k i * ((w i : ℝ) : ℂ)‖ ≤ ∑ i, ‖f k i‖ * |w i| := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ i, ‖f k i‖ * |w i|) ^ 2 ≤ modeE f k * ∑ i, w i ^ 2 := by
    calc (∑ i, ‖f k i‖ * |w i|) ^ 2 ≤ (∑ i, ‖f k i‖ ^ 2) * ∑ i, |w i| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = modeE f k * ∑ i, w i ^ 2 := by
          unfold modeE
          simp only [sq_abs]
  have eL : ∑ i, ((l i : ℤ) : ℝ) ^ 2 = modeSq l := rfl
  have eK : ∑ i, ((k i : ℤ) : ℝ) ^ 2 = modeSq k := rfl
  have eD : ∑ i, ((k i : ℤ) : ℝ) * ((l i : ℤ) : ℝ) = dotM k l := rfl
  have h3 : ∑ i, w i ^ 2 = modeSq l - dotM k l ^ 2 / modeSq k := by
    have h4 : ∑ i, w i ^ 2 = ∑ i, (((l i : ℤ) : ℝ) ^ 2 - 2 * c * (((k i : ℤ) : ℝ) * ((l i : ℤ) : ℝ))
        + c ^ 2 * ((k i : ℤ) : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by simp only [hw]; ring
    rw [h4]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [eL, eD, eK, hc]
    field_simp
    ring
  have hnorm : ‖∑ i, f k i * (((l i : ℤ)) : ℂ)‖ ≤ ∑ i, ‖f k i‖ * |w i| := by
    rw [e1]
    exact h1
  calc ‖∑ i, f k i * (((l i : ℤ)) : ℂ)‖ ^ 2 ≤ (∑ i, ‖f k i‖ * |w i|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ modeE f k * ∑ i, w i ^ 2 := h2
    _ = modeE f k * (modeSq l - dotM k l ^ 2 / modeSq k) := by rw [h3]

def Tt (f : Field) (m : Mode) (a : Fin 3) (k : Mode) : ℂ :=
  (∑ i, f k i * (((m - k) i : ℤ) : ℂ)) * f (m - k) a

lemma nonlin_eq' (f : Field) (m : Mode) (a : Fin 3) :
    nonlin f m a = (2 * π * Complex.I) * ∑' k, Tt f m a k := nonlin_eq f m a

lemma T_sq_le {f : Field} (hd : DivFree f) (h0 : f 0 = 0) (m : Mode) (a : Fin 3) (k : Mode) :
    ‖Tt f m a k‖ ^ 2 ≤ vW f k ^ 2 * (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  unfold Tt
  by_cases hk : k = 0
  · subst hk
    have h : (∑ i, f 0 i * (((m - 0) i : ℤ) : ℂ)) = 0 := by simp [h0]
    rw [h, zero_mul, norm_zero]
    exact le_trans (le_of_eq (by norm_num))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (wperp_nonneg _ _) (sq_nonneg _)))
  · rw [norm_mul, mul_pow]
    have hp := pairing_perp f hd hk (m - k)
    have hN : 0 ≤ ‖f (m - k) a‖ ^ 2 := sq_nonneg _
    have hs := modeSq_pos' hk
    have hwp : wperp k (m - k) =
        (modeSq (m - k) - dotM k (m - k) ^ 2 / modeSq k) / (modeSq k) ^ 2 := by
      unfold wperp
      rw [if_neg hk]
    have hv : vW f k ^ 2 = (modeSq k) ^ 2 * modeE f k := by
      unfold vW aEu
      rw [mul_pow, Real.sq_sqrt (modeE_nn f k)]
    rw [hwp, hv]
    calc ‖∑ i, f k i * (((m - k) i : ℤ) : ℂ)‖ ^ 2 * ‖f (m - k) a‖ ^ 2
        ≤ (modeE f k * (modeSq (m - k) - dotM k (m - k) ^ 2 / modeSq k)) * ‖f (m - k) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hp hN
      _ = (modeSq k) ^ 2 * modeE f k *
          ((modeSq (m - k) - dotM k (m - k) ^ 2 / modeSq k) / (modeSq k) ^ 2 * ‖f (m - k) a‖ ^ 2) := by
          field_simp

lemma Y_summable {f : Field} (hf2 : InHs 2 f) (m : Mode) (a : Fin 3) :
    Summable (fun k => wperp k (m - k) * ‖f (m - k) a‖ ^ 2) := by
  set Γ : ℝ := ∑' l, modeSq l * modeE f l with hΓ
  have hG := modeSq_modeE_summable hf2
  have hbd : ∀ k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ zInv k * Γ := by
    intro k
    have h1 := wperp_le k (m - k)
    have h2 := comp_le_modeE f (m - k) a
    have h3 : modeSq (m - k) * modeE f (m - k) ≤ Γ :=
      hG.le_tsum (m - k) (fun j _ => mul_nonneg (modeSq_nonneg' j) (modeE_nn f j))
    have hN := sq_nonneg ‖f (m - k) a‖
    have hz := zInv_nonneg k
    calc wperp k (m - k) * ‖f (m - k) a‖ ^ 2 ≤ (modeSq (m - k) * zInv k) * ‖f (m - k) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hN
      _ = zInv k * (modeSq (m - k) * ‖f (m - k) a‖ ^ 2) := by ring
      _ ≤ zInv k * (modeSq (m - k) * modeE f (m - k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (modeSq_nonneg' _)) hz
      _ ≤ zInv k * Γ := mul_le_mul_of_nonneg_left h3 hz
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (wperp_nonneg k (m - k)) (sq_nonneg _)) hbd
    (zInv_summable.mul_right Γ)

lemma nonlin_sq_perp_pt {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) (m : Mode) (a : Fin 3) :
    ‖nonlin f m a‖ ^ 2 ≤ (lapSq f / (4 * π ^ 2)) * ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 := by
  have hYs := Y_summable hf2 m a
  have hY0 : ∀ k, 0 ≤ wperp k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    fun k => mul_nonneg (wperp_nonneg _ _) (sq_nonneg _)
  have hu0 : ∀ k, 0 ≤ vW f k := fun k => mul_nonneg (modeSq_nonneg' k) (Real.sqrt_nonneg _)
  have hv0 : ∀ k, 0 ≤ Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) := fun k => Real.sqrt_nonneg _
  have hsv : Summable (fun k => Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2) :=
    hYs.congr fun k => (Real.sq_sqrt (hY0 k)).symm
  obtain ⟨hs, hcs⟩ := E37P15.cs_tsum_sq hu0 hv0 (vW_sq_summable hf2) hsv
  have hsq : ∑' k, Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) ^ 2 =
      ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 :=
    tsum_congr fun k => Real.sq_sqrt (hY0 k)
  rw [hsq, vW_sq_tsum] at hcs
  have hTle : ∀ k, ‖Tt f m a k‖ ≤ vW f k * Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    intro k
    have h := T_sq_le hd h0 m a k
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hu0 k) (hv0 k))).1 ?_
    rw [mul_pow, Real.sq_sqrt (hY0 k)]
    exact h
  have hTs : Summable (fun k => ‖Tt f m a k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hTle hs
  have hn : ‖nonlin f m a‖ ≤
      2 * π * ∑' k, vW f k * Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) := by
    rw [nonlin_eq', norm_mul, norm_two_pi_I]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑' k, Tt f m a k‖ ≤ ∑' k, ‖Tt f m a k‖ := norm_tsum_le_tsum_norm hTs
      _ ≤ ∑' k, vW f k * Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2) :=
          hTs.tsum_le_tsum hTle hs
  have hne : (16 * π ^ 4 : ℝ) ≠ 0 := by positivity
  have hne2 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  calc ‖nonlin f m a‖ ^ 2
      ≤ (2 * π * ∑' k, vW f k * Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = 4 * π ^ 2 * (∑' k, vW f k * Real.sqrt (wperp k (m - k) * ‖f (m - k) a‖ ^ 2)) ^ 2 := by ring
    _ ≤ 4 * π ^ 2 * ((lapSq f / (16 * π ^ 4)) * ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (lapSq f / (4 * π ^ 2)) * ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 := by
        field_simp
        ring

lemma Y_reindex (f : Field) (m : Mode) (a : Fin 3) :
    ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 = ∑' l, wperp (m - l) l * ‖f l a‖ ^ 2 := by
  have h := (Equiv.subLeft m).tsum_eq (fun k : Mode => wperp k (m - k) * ‖f (m - k) a‖ ^ 2)
  rw [← h]
  refine tsum_congr fun l => ?_
  simp

lemma sum_Y_le {f : Field} (hf2 : InHs 2 f) (a : Fin 3) (s : Finset Mode) :
    ∑ m ∈ s, ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 ≤
      (2 / 3) * Zlat * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : Summable (fun l => modeSq l * ‖f l a‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hGm : ∀ m : Mode, Summable (fun l => wperp (m - l) l * ‖f l a‖ ^ 2) := fun m =>
    ((Equiv.subLeft m).summable_iff.2 (Y_summable hf2 m a)).congr (fun l => by simp)
  calc ∑ m ∈ s, ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2
      = ∑ m ∈ s, ∑' l, wperp (m - l) l * ‖f l a‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ => Y_reindex f m a
    _ = ∑' l, ∑ m ∈ s, wperp (m - l) l * ‖f l a‖ ^ 2 :=
        (Summable.tsum_finsetSum (fun m _ => hGm m)).symm
    _ ≤ ∑' l, (2 / 3) * modeSq l * Zlat * ‖f l a‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun l => ?_) (summable_sum fun m _ => hGm m) ?_
        · rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← wperp_tsum l]
          have himg : ∑ m ∈ s, wperp (m - l) l = ∑ k ∈ s.image (fun m => m - l), wperp k l := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact sub_left_injective hxy
          rw [himg]
          exact (wperp_summable l).sum_le_tsum _ (fun k _ => wperp_nonneg k l)
        · exact (hQs.mul_left ((2 / 3) * Zlat)).congr (fun l => by ring)
    _ = (2 / 3) * Zlat * ∑' l, modeSq l * ‖f l a‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring

theorem nonlin_sq_le_perp {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) :
    Summable (fun k => ∑ a, ‖nonlin f k a‖ ^ 2) ∧
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (2 / 3) * cDir * lapSq f * gradSq f := by
  have hGsum := modeSq_modeE_summable hf2
  have hQs : ∀ a : Fin 3, Summable (fun l => modeSq l * ‖f l a‖ ^ 2) := fun a =>
    Summable.of_nonneg_of_le (fun l => mul_nonneg (modeSq_nonneg' l) (sq_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (comp_le_modeE f l a) (modeSq_nonneg' l)) hGsum
  have hC0 : 0 ≤ lapSq f / (4 * π ^ 2) := div_nonneg (lapSq_nn f) (by positivity)
  have hZ0 : 0 ≤ Zlat := by
    rw [Zlat_eq_tsum]
    exact tsum_nonneg zInv_nonneg
  have hB0 : 0 ≤ (2 / 3) * cDir * lapSq f * gradSq f := by
    have : 0 ≤ cDir := div_nonneg hZ0 (by positivity)
    have := lapSq_nn f
    have := gradSq_nn f
    positivity
  have hpart : ∀ s : Finset Mode,
      ∑ m ∈ s, ∑ a, ‖nonlin f m a‖ ^ 2 ≤ (2 / 3) * cDir * lapSq f * gradSq f := by
    intro s
    rw [Finset.sum_comm]
    calc ∑ a, ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
        ≤ ∑ a : Fin 3, (lapSq f / (4 * π ^ 2)) * ((2 / 3) * Zlat * ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc ∑ m ∈ s, ‖nonlin f m a‖ ^ 2
              ≤ ∑ m ∈ s, (lapSq f / (4 * π ^ 2)) * ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 :=
                Finset.sum_le_sum fun m _ => nonlin_sq_perp_pt hf2 h0 hd m a
            _ = (lapSq f / (4 * π ^ 2)) * ∑ m ∈ s, ∑' k, wperp k (m - k) * ‖f (m - k) a‖ ^ 2 := by
                rw [Finset.mul_sum]
            _ ≤ (lapSq f / (4 * π ^ 2)) * ((2 / 3) * Zlat * ∑' l, modeSq l * ‖f l a‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_Y_le hf2 a s) hC0
      _ = (lapSq f / (4 * π ^ 2)) * ((2 / 3) * Zlat * ∑ a : Fin 3, ∑' l, modeSq l * ‖f l a‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (2 / 3) * cDir * lapSq f * gradSq f := by
          rw [← Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
            (f := fun (a : Fin 3) (l : Mode) => modeSq l * ‖f l a‖ ^ 2) (fun a _ => hQs a)]
          have key : ∑' l, ∑ a : Fin 3, modeSq l * ‖f l a‖ ^ 2 = ∑' l, modeSq l * modeE f l :=
            tsum_congr fun l => by
              unfold modeE
              rw [Finset.mul_sum]
          rw [key, gradSq_eq_modeSq f]
          unfold cDir
          have hne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
  exact ⟨summable_of_sum_le (fun k => Finset.sum_nonneg fun a _ => sq_nonneg _) hpart,
    tsum_le_of_sum_le' hB0 hpart⟩

end

end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.pairing_perp
#print axioms OpenObligations.Torus.Energy.T_sq_le
#print axioms OpenObligations.Torus.Energy.nonlin_sq_perp_pt
#print axioms OpenObligations.Torus.Energy.sum_Y_le
#print axioms OpenObligations.Torus.Energy.nonlin_sq_le_perp
