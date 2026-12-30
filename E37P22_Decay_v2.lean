import E37P22_Data_v2

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce Decay)
open E34P6K10 (Diter Dj)
open scoped BigOperators Real Topology

namespace E37P22

def Rapid (f : E → E) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ Decay f

lemma rapid_bound {f : E → E} (hf : Rapid f) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C / (1 + ‖x‖)^k := by
  obtain ⟨C, hC⟩ := hf.2 n (k:ℝ)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x
  rw [Real.rpow_natCast] at h
  exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

lemma rapid_val {f : E → E} (hf : Rapid f) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)^k := by
  obtain ⟨C, C0, h⟩ := rapid_bound hf 0 k
  exact ⟨C, C0, fun x => by simpa using h x⟩

lemma rapid_dx {f : E → E} (hf : Rapid f) (j : Fin 3) : Rapid (fun x => dx f j x) := by
  refine ⟨E37P21.smooth_dx hf.1 j, fun n K => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (n+1) K
  set A : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Clay.NavierStokes.e j) with hA
  refine ⟨‖A‖ * C, fun x => ?_⟩
  have e : (fun y => dx f j y) = A ∘ fderiv ℝ f := rfl
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  rw [e]
  have h1 := A.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (f := fderiv ℝ f) (x := x) (n := n)
    (contDiff_infty.1 hfd n).contDiffAt le_rfl
  rw [norm_iteratedFDeriv_fderiv] at h1
  refine h1.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

lemma rapid_Diter {f : E → E} (hf : Rapid f) (j : Fin 3) : ∀ m, Rapid (Diter j m f)
  | 0 => hf
  | m+1 => by
    rw [Diter_succ]
    exact rapid_dx (rapid_Diter hf j m) j

noncomputable def mn (m : Fin 3 → ℤ) : ℝ := ‖E37P21.lv 1 m‖

lemma lv_smul (L : ℝ) (m : Fin 3 → ℤ) : E37P21.lv L m = L • E37P21.lv 1 m := by
  ext i
  rw [PiLp.smul_apply, E37P21.lv_apply, E37P21.lv_apply, one_mul, smul_eq_mul]

lemma mn_nn (m : Fin 3 → ℤ) : 0 ≤ mn m := norm_nonneg _

lemma summable_mn : Summable (fun m : Fin 3 → ℤ => ((1 + mn m)^4)⁻¹) := by
  have hB : Summable (fun k : Fin 3 → ℤ => ∏ j : Fin 3, (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ)) :=
    E34P6K10.summable_pi_prod 3 (fun z : ℤ => (1 + (z:ℝ) ^ 2) ^ (-(2/3) : ℝ))
      (fun z => Real.rpow_nonneg (by positivity) _) E37P21.summable_int_two_thirds
  refine Summable.of_nonneg_of_le (fun m => by have := mn_nn m; positivity) (fun m => ?_) hB
  set s : ℝ := (1 + mn m)^2 with hs
  have s0 : 0 < s := by have := mn_nn m; positivity
  have hj : ∀ j : Fin 3, 1 + (((m j : ℤ) : ℝ))^2 ≤ s := by
    intro j
    have h1 : |((m j : ℤ) : ℝ)| ≤ mn m := by
      have h := E37P21.coord_le (E37P21.lv 1 m) j
      rwa [E37P21.lv_apply, one_mul] at h
    have h2 : (((m j : ℤ) : ℝ))^2 ≤ (mn m)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [hs]
    nlinarith [mn_nn m]
  have h1 : ∀ j : Fin 3, s ^ (-(2/3) : ℝ) ≤ (1 + (((m j : ℤ) : ℝ))^2) ^ (-(2/3) : ℝ) := fun j =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (hj j) (by norm_num)
  have h0 : 0 ≤ s ^ (-(2/3) : ℝ) := Real.rpow_nonneg s0.le _
  have e : s ^ (-(2/3) : ℝ) * s ^ (-(2/3) : ℝ) * s ^ (-(2/3) : ℝ) = ((1 + mn m)^4)⁻¹ := by
    rw [← Real.rpow_add s0, ← Real.rpow_add s0, show ((1 + mn m)^4) = s^2 by rw [hs, ← pow_mul],
      ← Real.rpow_natCast s 2, ← Real.rpow_neg s0.le]
    norm_num
  rw [← e, Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul (h1 0) (h1 1) h0 (h0.trans (h1 0))) (h1 2) h0
    (mul_nonneg (h0.trans (h1 0)) (h0.trans (h1 1)))

noncomputable def S4 : ℝ := ∑' m : Fin 3 → ℤ, ((1 + mn m)^4)⁻¹
lemma S4_nn : 0 ≤ S4 := tsum_nonneg fun m => by have := mn_nn m; positivity

noncomputable def Pz (L : ℝ) (f : E → E) (x : E) : E := ∑' m : Fin 3 → ℤ, f (x + E37P21.lv L m)

lemma peetre {L : ℝ} (hL : 1 ≤ L) (x : E) (m : Fin 3 → ℤ) :
    1 + mn m ≤ (1 + ‖x + E37P21.lv L m‖) * (1 + ‖x‖) := by
  have h1 : mn m ≤ ‖E37P21.lv L m‖ := by
    rw [lv_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (mn_nn m) hL
  have h2 : ‖E37P21.lv L m‖ ≤ ‖x + E37P21.lv L m‖ + ‖x‖ := by
    have := norm_sub_le (x + E37P21.lv L m) x
    simpa using this
  nlinarith [norm_nonneg x, norm_nonneg (x + E37P21.lv L m), mul_nonneg (norm_nonneg (x + E37P21.lv L m)) (norm_nonneg x)]

lemma shift_bound {L : ℝ} (hL : 1 ≤ L) {F : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ y, F y ≤ C / (1 + ‖y‖)^4)
    (x : E) (m : Fin 3 → ℤ) : F (x + E37P21.lv L m) ≤ (C * (1 + ‖x‖)^4) * ((1 + mn m)^4)⁻¹ := by
  refine (hF _).trans ?_
  have h1 : (0:ℝ) < (1 + ‖x + E37P21.lv L m‖)^4 := by positivity
  have h2 : (0:ℝ) < (1 + mn m)^4 := by have := mn_nn m; positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h2]
  have h3 := pow_le_pow_left₀ (by have := mn_nn m; positivity) (peetre hL x m) 4
  rw [mul_pow] at h3
  refine (mul_le_mul_of_nonneg_left h3 hC).trans (le_of_eq (by ring))

lemma summable_shift {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) (x : E) :
    Summable (fun m : Fin 3 → ℤ => f (x + E37P21.lv L m)) := by
  obtain ⟨C, C0, h⟩ := rapid_val hf 4
  exact Summable.of_norm_bounded (summable_mn.mul_left (C * (1 + ‖x‖)^4)) (fun m => shift_bound hL C0 h x m)

lemma hasFDerivAt_Pz {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) (x : E) :
    HasFDerivAt (Pz L f) (grad3 fun j => Pz L (fun y => dx f j y) x) x := by
  obtain ⟨C, C0, h⟩ := rapid_bound hf 1 4
  have hb : ∀ y : E, ‖fderiv ℝ f y‖ ≤ C / (1 + ‖y‖)^4 := fun y => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact h y
  set M : ℝ := C * (2 + ‖x‖)^4 with hM
  have hbound : ∀ (m : Fin 3 → ℤ) (y : E), y ∈ ball x 1 →
      ‖fderiv ℝ f (y + E37P21.lv L m)‖ ≤ M * ((1 + mn m)^4)⁻¹ := by
    intro m y hy
    refine (shift_bound hL (F := fun z => ‖fderiv ℝ f z‖) C0 hb y m).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by have := mn_nn m; positivity)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) C0
    have : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hy
    have := norm_le_insert' y x
    linarith
  have hd : Differentiable ℝ f := E37P21.smooth_diff hf.1
  have hsum : Summable (fun m : Fin 3 → ℤ => M * ((1 + mn m)^4)⁻¹) := summable_mn.mul_left M
  have h1 : HasFDerivAt (Pz L f) (∑' m : Fin 3 → ℤ, fderiv ℝ f (x + E37P21.lv L m)) x := by
    refine hasFDerivAt_tsum_of_isPreconnected (f := fun m y => f (y + E37P21.lv L m))
      (f' := fun m y => fderiv ℝ f (y + E37P21.lv L m)) hsum isOpen_ball (convex_ball x 1).isPreconnected
      (fun m y _ => ?_) hbound (mem_ball_self one_pos) (summable_shift hL hf x) (mem_ball_self one_pos)
    exact ((hd (y + E37P21.lv L m)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (E37P21.lv L m))).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  haveI : CompleteSpace (E →L[ℝ] E) := FiniteDimensional.complete ℝ _
  have hs : Summable (fun m : Fin 3 → ℤ => fderiv ℝ f (x + E37P21.lv L m)) :=
    Summable.of_norm_bounded hsum (fun m => hbound m x (mem_ball_self one_pos))
  have e1 : (∑' m : Fin 3 → ℤ, fderiv ℝ f (x + E37P21.lv L m)) v
      = ∑' m : Fin 3 → ℤ, fderiv ℝ f (x + E37P21.lv L m) v :=
    (ContinuousLinearMap.apply ℝ E v).map_tsum hs
  have e2 : ∀ y : E, fderiv ℝ f y v = ∑ j, v j • dx f j y := by
    intro y
    conv_lhs => rw [sum_ev v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [e1, grad3_apply]
  simp_rw [e2]
  rw [Summable.tsum_finsetSum (fun j _ => (summable_shift hL (rapid_dx hf j) x).const_smul (v j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(summable_shift hL (rapid_dx hf j) x).tsum_const_smul]
  rfl

lemma contDiff_Pz {L : ℝ} (hL : 1 ≤ L) : ∀ (n : ℕ) (f : E → E), Rapid f → ContDiff ℝ n (Pz L f) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_Pz hL hf x).continuousAt)
  | succ n ih =>
    intro f hf
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_Pz hL hf x).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (Pz L f) = fun x => grad3 fun j => Pz L (fun y => dx f j y) x :=
      funext fun x => (hasFDerivAt_Pz hL hf x).fderiv
    rw [e]
    unfold grad3
    exact ContDiff.sum fun j _ => contDiff_const.smulRight (ih _ (rapid_dx hf j))

lemma smooth_Pz {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) : ContDiff ℝ (⊤ : ℕ∞) (Pz L f) :=
  contDiff_infty.2 fun n => contDiff_Pz hL n f hf

lemma dx_Pz {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) (j : Fin 3) (x : E) :
    dx (Pz L f) j x = Pz L (fun y => dx f j y) x := by
  unfold Clay.NavierStokes.dx
  rw [(hasFDerivAt_Pz hL hf x).fderiv, grad3_apply]
  unfold Clay.NavierStokes.e
  simp [PiLp.single_apply]
  rfl

lemma Diter_Pz {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) (j : Fin 3) :
    ∀ m, Diter j m (Pz L f) = Pz L (Diter j m f)
  | 0 => rfl
  | m+1 => by
    rw [Diter_succ, Diter_Pz hL hf j m, Diter_succ]
    funext x
    exact dx_Pz hL (rapid_Diter hf j m) j x

lemma Pz_per (L : ℝ) (f : E → E) : E37P21.PerL L (Pz L f) := by
  intro j x
  unfold Pz
  have e : ∀ m : Fin 3 → ℤ, x + L • Clay.NavierStokes.e j + E37P21.lv L m
      = x + E37P21.lv L (m + Pi.single j 1) := by
    intro m
    ext i
    have : (Clay.NavierStokes.e j) i = if i = j then (1:ℝ) else 0 := by
      simp [Clay.NavierStokes.e, PiLp.single_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, E37P21.lv_apply, Pi.add_apply, Pi.single_apply, this, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  simp_rw [e]
  exact (Equiv.addRight (Pi.single j (1:ℤ))).tsum_eq (fun m => f (x + E37P21.lv L m))

lemma far_bound {L : ℝ} (hL : 0 < L) {y : E} (hy : ∀ i, |y i| ≤ L/2) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    L * (1 + mn m) / 8 ≤ ‖y + E37P21.lv L m‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |((m j : ℤ) : ℝ)|)
    Finset.univ_nonempty
  have hmi : (1:ℝ) ≤ |((m i : ℤ) : ℝ)| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
    have h1 : (1:ℝ) ≤ |((m j : ℤ) : ℝ)| := by
      have : (1:ℤ) ≤ |m j| := Int.one_le_abs hj
      exact_mod_cast this
    exact h1.trans (hi j (Finset.mem_univ j))
  have hmn : mn m ≤ 2 * |((m i : ℤ) : ℝ)| := by
    unfold mn
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    have h1 : ∀ j : Fin 3, ‖(E37P21.lv 1 m) j‖^2 ≤ |((m i : ℤ) : ℝ)|^2 := fun j => by
      rw [E37P21.lv_apply, one_mul, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    push_cast
    nlinarith [sq_nonneg (|((m i : ℤ) : ℝ)|)]
  have h2 : L * |((m i : ℤ) : ℝ)| / 2 ≤ |(y + E37P21.lv L m) i| := by
    have e : (y + E37P21.lv L m) i = y i + L * ((m i : ℤ) : ℝ) := by
      rw [PiLp.add_apply, E37P21.lv_apply]
    rw [e]
    have h3 : |L * ((m i : ℤ) : ℝ)| = L * |((m i : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos hL]
    have h4 := abs_sub_abs_le_abs_add (L * ((m i : ℤ) : ℝ)) (y i)
    rw [h3, add_comm] at h4
    have h5 := hy i
    nlinarith
  have h6 := h2.trans (E37P21.coord_le _ i)
  refine le_trans ?_ h6
  have : 1 + mn m ≤ 4 * |((m i : ℤ) : ℝ)| := by linarith
  nlinarith

noncomputable def Tc (C : ℝ) : ℝ := C * 8^8 * S4
lemma Tc_nn {C : ℝ} (hC : 0 ≤ C) : 0 ≤ Tc C := mul_nonneg (mul_nonneg hC (by positivity)) S4_nn

lemma tail {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)^8) {y : E} (hy : ∀ i, |y i| ≤ L/2) :
    ‖Pz L f y - f y‖ ≤ Tc C * (L^8)⁻¹ := by
  have hL0 : 0 < L := by linarith
  have hs := summable_shift hL hf y
  have e : Pz L f y - f y = ∑' m : Fin 3 → ℤ, if m = 0 then 0 else f (y + E37P21.lv L m) := by
    unfold Pz
    rw [hs.tsum_eq_add_tsum_ite 0, E37P21.lv_zero, add_zero, add_sub_cancel_left]
  have hterm : ∀ m : Fin 3 → ℤ, ‖(if m = 0 then 0 else f (y + E37P21.lv L m))‖
      ≤ (C * 8^8 * (L^8)⁻¹) * ((1 + mn m)^4)⁻¹ := by
    intro m
    have m0 := mn_nn m
    split_ifs with hm
    · rw [norm_zero]; positivity
    refine (hb _).trans ?_
    have h1 : L * (1 + mn m) / 8 ≤ 1 + ‖y + E37P21.lv L m‖ := by
      have := far_bound hL0 hy hm
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 8
    have h3 : (0:ℝ) < (L * (1 + mn m) / 8)^8 := by positivity
    refine (div_le_div_of_nonneg_left hC h3 h2).trans ?_
    have h4 : C / (L * (1 + mn m) / 8)^8 = (C * 8^8 * (L^8)⁻¹) * ((1 + mn m)^8)⁻¹ := by
      rw [div_pow, mul_pow]
      have hne : (1 + mn m) ≠ 0 := by linarith
      field_simp
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsum : Summable (fun m : Fin 3 → ℤ => (C * 8^8 * (L^8)⁻¹) * ((1 + mn m)^4)⁻¹) := summable_mn.mul_left _
  have hsn : Summable (fun m : Fin 3 → ℤ => ‖(if m = 0 then 0 else f (y + E37P21.lv L m))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  rw [e]
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hterm hsum).trans (le_of_eq ?_))
  rw [tsum_mul_left]
  unfold Tc S4
  ring

lemma rapid_integrable {f : E → E} (hf : Rapid f) :
    Integrable (fun x => ‖f x‖) ∧ Integrable (fun x => ‖f x‖^2) := by
  obtain ⟨C, C0, h⟩ := rapid_val hf 4
  have hr : Integrable (fun x : E => (1 + ‖x‖) ^ (-(4:ℝ))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have e : ∀ x : E, (1 + ‖x‖) ^ (-(4:ℝ)) = ((1 + ‖x‖)^4)⁻¹ := fun x => by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast (1 + ‖x‖) 4]
    norm_num
  have hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(4:ℝ)) := fun x => by
    rw [e, ← div_eq_mul_inv]; exact h x
  have h1 : Integrable (fun x => ‖f x‖) := by
    refine (hr.const_mul C).mono' hf.1.continuous.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_norm]; exact hb x
  refine ⟨h1, (h1.const_mul C).mono' (hf.1.continuous.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  refine mul_le_mul_of_nonneg_right ((h x).trans ?_) (norm_nonneg _)
  exact div_le_self C0 (one_le_pow₀ (by linarith [norm_nonneg x]))

lemma period_bounds {L : ℝ} (hL : 1 ≤ L) {f : E → E} (hf : Rapid f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖)^8) :
    ∫ x in E37P21.cubeL L, ‖Pz L f (x - E37P21.centre L)‖^2
        ≤ (∫ x, ‖f x‖^2) + (2 * Tc C * (∫ x, ‖f x‖) + Tc C ^2) / L ∧
    ∫ x in E37P21.cubeL L, ‖Pz L f (x - E37P21.centre L)‖ ≤ (∫ x, ‖f x‖) + Tc C := by
  have hL0 : 0 < L := by linarith
  set ce := E37P21.centre L with hce
  set T := Tc C * (L^8)⁻¹ with hT
  have T0 : 0 ≤ T := mul_nonneg (Tc_nn hC) (inv_nonneg.2 (pow_nonneg hL0.le _))
  obtain ⟨i1, i2⟩ := rapid_integrable hf
  have hpt : ∀ x ∈ E37P21.cubeL L, ‖Pz L f (x - ce)‖ ≤ ‖f (x - ce)‖ + T := by
    intro x hx
    have hy : ∀ i, |(x - ce) i| ≤ L/2 := by
      intro i
      obtain ⟨a, b⟩ := hx i
      rw [PiLp.sub_apply, hce, E37P21.centre_apply, abs_le]
      constructor <;> linarith
    have h := tail hL hf hC hb hy
    have := norm_le_insert' (Pz L f (x - ce)) (f (x - ce))
    linarith
  have hPc : Continuous (fun x => Pz L f (x - ce)) :=
    (smooth_Pz hL hf).continuous.comp (continuous_id.sub continuous_const)
  have fin : IsFiniteMeasure (volume.restrict (E37P21.cubeL L)) := by
    have h := E37P21.cubeL_integrable (L := L) (fun _ : E => (1:ℝ)) continuous_const
    exact (integrable_const_iff.1 h).resolve_left one_ne_zero
  have vol := E37P21.cubeL_volume hL0
  have j1 : IntegrableOn (fun x => ‖f (x - ce)‖) (E37P21.cubeL L) := (i1.comp_sub_right ce).integrableOn
  have j2 : IntegrableOn (fun x => ‖f (x - ce)‖^2) (E37P21.cubeL L) := (i2.comp_sub_right ce).integrableOn
  have b1 : ∫ x in E37P21.cubeL L, ‖f (x - ce)‖ ≤ ∫ x, ‖f x‖ :=
    (setIntegral_le_integral (i1.comp_sub_right ce) (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans
      (le_of_eq (integral_sub_right_eq_self (fun x => ‖f x‖) ce))
  have b2 : ∫ x in E37P21.cubeL L, ‖f (x - ce)‖^2 ≤ ∫ x, ‖f x‖^2 :=
    (setIntegral_le_integral (i2.comp_sub_right ce) (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
      (le_of_eq (integral_sub_right_eq_self (fun x => ‖f x‖^2) ce))
  have hTL : T * L^3 ≤ Tc C := by
    rw [hT, mul_assoc]
    refine mul_le_of_le_one_right (Tc_nn hC) ?_
    rw [inv_mul_le_one₀ (pow_pos hL0 _)]
    exact pow_le_pow_right₀ hL (by norm_num)
  have hT1 : T ≤ Tc C / L := by
    rw [hT, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hL0 ?_) (Tc_nn hC)
    exact le_self_pow₀ hL (by norm_num)
  constructor
  · have h1 : ∫ x in E37P21.cubeL L, ‖Pz L f (x - ce)‖^2
        ≤ ∫ x in E37P21.cubeL L, (‖f (x - ce)‖^2 + (2*T) * ‖f (x - ce)‖ + T^2) := by
      refine setIntegral_mono_on (E37P21.cubeL_integrable _ (hPc.norm.pow 2))
        ((j2.add (j1.const_mul _)).add (integrable_const _)) (E37P21.cubeL_measurable L) fun x hx => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2
      refine h.trans (le_of_eq (by ring))
    have j3 : IntegrableOn (fun x => ‖f (x - ce)‖^2 + (2*T) * ‖f (x - ce)‖) (E37P21.cubeL L) :=
      j2.add (j1.const_mul _)
    rw [integral_add j3 (integrable_const _), integral_add j2 (j1.const_mul _), integral_const_mul,
      setIntegral_const, vol, smul_eq_mul] at h1
    have h2 : (2*T) * (∫ x in E37P21.cubeL L, ‖f (x - ce)‖) ≤ (2 * Tc C / L) * ∫ x, ‖f x‖ := by
      have h3 : 2 * T ≤ 2 * Tc C / L := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hT1 (by norm_num)
      exact mul_le_mul h3 b1 (integral_nonneg fun _ => norm_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num) (Tc_nn hC)) hL0.le)
    have h4 : L^3 * T^2 ≤ Tc C^2 / L := by
      have e : L^3 * T^2 = (T * L^3) * T := by ring
      rw [e, pow_two, mul_div_assoc]
      exact mul_le_mul hTL hT1 T0 (Tc_nn hC)
    refine h1.trans ?_
    have e : (∫ x, ‖f x‖^2) + (2 * Tc C * (∫ x, ‖f x‖) + Tc C ^2) / L
        = (∫ x, ‖f x‖^2) + (2 * Tc C / L) * (∫ x, ‖f x‖) + Tc C^2 / L := by ring
    rw [e]
    exact add_le_add (add_le_add b2 h2) h4
  · have h1 : ∫ x in E37P21.cubeL L, ‖Pz L f (x - ce)‖ ≤ ∫ x in E37P21.cubeL L, (‖f (x - ce)‖ + T) :=
      setIntegral_mono_on (E37P21.cubeL_integrable _ hPc.norm) (j1.add (integrable_const _))
        (E37P21.cubeL_measurable L) hpt
    rw [integral_add j1 (integrable_const _), setIntegral_const, vol, smul_eq_mul, mul_comm] at h1
    exact h1.trans (add_le_add b1 hTL)

theorem solR3_decay {ν : ℝ} (hν : 0 < ν) (c0 : E → E) (h : SmoothDivFree c0) (hd : Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 144 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce := by
  have hf : Rapid c0 := ⟨h.1, hd⟩
  have hfd : ∀ j, Rapid (fun x => dx c0 j x) := fun j => rapid_dx hf j
  have hfD : ∀ j m, Rapid (Diter j m c0) := fun j m => rapid_Diter hf j m

  choose Cv hCv0 hCv using rapid_val hf 8
  choose Cg hCg0 hCg using fun j => rapid_val (hfd j) 8
  choose Ch hCh0 hCh using fun (jm : Fin 3 × ℕ) => rapid_val (hfD jm.1 jm.2) 8
  set E0 := E37P21.energyR3 c0 with hE0
  set G0 := E37P21.gradR3 c0 with hG0
  have hE00 : 0 ≤ E0 := integral_nonneg fun _ => sq_nonneg _
  have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

  have hroom : ∀ᶠ ε : ℝ in 𝓝[>] 0, (E0 + ε) * (G0 + ε) < 144 * π^2 * ν^4 := by
    have hc : Tendsto (fun ε : ℝ => (E0 + ε) * (G0 + ε)) (𝓝[>] 0) (𝓝 ((E0 + 0) * (G0 + 0))) :=
      (((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero, add_zero] at hc
    exact hc.eventually (Iio_mem_nhds hsmall)
  obtain ⟨ε, hε, hε0⟩ := (hroom.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  obtain ⟨θ, t0, t1, t2⟩ := margin_of_strict hν (mul_nonneg (add_nonneg hE00 hε0.le) (add_nonneg hG00 hε0.le)) hε
  set av : ℝ := 2 * Tc Cv * (∫ x, ‖c0 x‖) + Tc Cv ^2 with hav
  set ag : ℝ := ∑ j, (2 * Tc (Cg j) * (∫ x, ‖dx c0 j x‖) + Tc (Cg j) ^2) with hag
  have av0 : 0 ≤ av := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn hCv0))
    (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)
  have ag0 : 0 ≤ ag := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn (hCg0 j)))
    (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)
  set N : ℝ := 1 + (av + ag) / ε with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact le_add_of_nonneg_right (div_nonneg (add_nonneg av0 ag0) hε0.le)
  set L : ℕ → ℝ := fun n => N + n with hLd
  have L1 : ∀ n, 1 ≤ L n := fun n => by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hLd]; linarith
  have Lt : Tendsto L atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have herr : ∀ n, (av + ag) / L n ≤ ε := by
    intro n
    have hL0 : 0 < L n := lt_of_lt_of_le one_pos (L1 n)
    rw [div_le_iff₀ hL0]
    have h1 : (av + ag) / ε ≤ L n := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      simp only [hLd, hN]; linarith
    rw [div_le_iff₀ hε0] at h1
    linarith
  set c : ℕ → E → E := fun n x => Pz (L n) c0 (x - E37P21.centre (L n)) with hcd
  have csm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (c n) := fun n =>
    (smooth_Pz (L1 n) hf).comp (contDiff_id.sub contDiff_const)
  have cdx : ∀ n j x, dx (c n) j x = Pz (L n) (fun y => dx c0 j y) (x - E37P21.centre (L n)) := by
    intro n j x
    rw [← dx_Pz (L1 n) hf]
    unfold Clay.NavierStokes.dx
    simp only [hcd]
    rw [fderiv_comp_sub]
  have cdiv : ∀ n x, div (c n) x = 0 := by
    intro n x
    unfold Clay.NavierStokes.div
    set y := x - E37P21.centre (L n) with hy
    have e : ∀ j : Fin 3, comp (dx (c n) j x) j
        = ∑' m : Fin 3 → ℤ, (dx c0 j (y + E37P21.lv (L n) m)) j := by
      intro j
      rw [comp_eq, cdx]
      exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).map_tsum (summable_shift (L1 n) (hfd j) y)
    simp_rw [e]
    have sj : ∀ j : Fin 3, Summable (fun m : Fin 3 → ℤ => (dx c0 j (y + E37P21.lv (L n) m)) j) := fun j =>
      (summable_shift (L1 n) (hfd j) y).map (EuclideanSpace.proj j : E →L[ℝ] ℝ)
        (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous
    rw [← Summable.tsum_finsetSum (fun j _ => sj j)]
    have z : ∀ m : Fin 3 → ℤ, ∑ j : Fin 3, (dx c0 j (y + E37P21.lv (L n) m)) j = 0 := by
      intro m
      have h1 := h.2 (y + E37P21.lv (L n) m)
      unfold Clay.NavierStokes.div at h1
      simp only [comp_eq] at h1
      exact h1
    simp [z]
  have hdv : ∀ j n x, ‖Diter j n (c n) x‖ = ‖Diter j n (c n) x‖ := fun _ _ _ => rfl
  let A : Approx ν θ c0 :=
    { L := L
      c := c
      one_le := L1
      tends := Lt
      sdf := fun n => ⟨csm n, cdiv n⟩
      per := fun n j x => by
        simp only [hcd]
        rw [show x + L n • Clay.NavierStokes.e j - E37P21.centre (L n)
          = (x - E37P21.centre (L n)) + L n • Clay.NavierStokes.e j by abel]
        exact Pz_per (L n) c0 j _
      E1 := E0 + ε
      G1 := G0 + ε
      I1 := (∫ x, ‖c0 x‖) + Tc Cv
      Q := fun j m => (∫ x, ‖Diter j m c0 x‖^2)
        + (2 * Tc (Ch (j,m)) * (∫ x, ‖Diter j m c0 x‖) + Tc (Ch (j,m)) ^2)
      energy := fun n => by
        have h1 := (period_bounds (L1 n) hf hCv0 hCv).1
        refine h1.trans (add_le_add le_rfl (le_trans ?_ (herr n)))
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ag0) (le_trans zero_le_one (L1 n))
      gradb := fun n => by
        unfold E37P21.physGL
        have h1 : ∀ j, ∫ x in E37P21.cubeL (L n), ‖dx (c n) j x‖^2
            ≤ (∫ x, ‖dx c0 j x‖^2) + (2 * Tc (Cg j) * (∫ x, ‖dx c0 j x‖) + Tc (Cg j) ^2) / L n := by
          intro j
          simp_rw [cdx]
          exact (period_bounds (L1 n) (hfd j) (hCg0 j) (hCg j)).1
        refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← hag]
        refine add_le_add le_rfl (le_trans ?_ (herr n))
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left av0) (le_trans zero_le_one (L1 n))
      l1 := fun n => (period_bounds (L1 n) hf hCv0 hCv).2
      high := fun n j m => by
        have e : ∀ x, Diter j m (c n) x = Pz (L n) (Diter j m c0) (x - E37P21.centre (L n)) := by
          intro x
          simp only [hcd]
          rw [Diter_shift, Diter_Pz (L1 n) hf]
        simp_rw [e]
        have h1 := (period_bounds (L1 n) (hfD j m) (hCh0 (j,m)) (hCh (j,m))).1
        refine h1.trans (add_le_add le_rfl ?_)
        exact div_le_self (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Tc_nn (hCh0 (j,m))))
          (integral_nonneg fun _ => norm_nonneg _)) (sq_nonneg _)) (L1 n)
      small := t2
      lim := fun x => by
        have e : ∀ n, c n (x + E37P21.centre (L n)) = Pz (L n) c0 x := fun n => by
          simp only [hcd]
          rw [add_sub_cancel_right]
        simp_rw [e]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hb : Tendsto (fun n => Tc Cv * (L n ^8)⁻¹) atTop (𝓝 (Tc Cv * 0)) :=
          ((tendsto_pow_atTop (n := 8) (by norm_num)).comp Lt).inv_tendsto_atTop.const_mul _
        rw [mul_zero] at hb
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
        filter_upwards [Lt.eventually_ge_atTop (2 * ‖x‖)] with n hn
        refine tail (L1 n) hf hCv0 hCv fun i => ?_
        have h1 := E37P21.coord_le x i
        linarith }
  obtain ⟨u, p, h1, h2, h3, h4, h5, h6, _⟩ := A.solution hν t0 t1
  exact ⟨u, p, h1, h2, h3, h4, h5, h6⟩

end E37P22

#print axioms E37P22.hasFDerivAt_Pz
#print axioms E37P22.period_bounds
#print axioms E37P22.solR3_decay
