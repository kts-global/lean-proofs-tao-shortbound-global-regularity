import E37P23_Sharpen_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace ReviewP23

noncomputable section

open E37P20 (eng eng_nonneg eng_eq field_facts energy_at)
open E37P23

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma poincare {f : Field} (h1 : InHs 1 f) (h0 : InHs 0 f) : 4 * π ^ 2 * eng f ≤ gradSq f := by
  have hsum := (h1_split h1 h0).1
  have h := hasSum_l2 h0
  have hite : Summable fun k : Mode => ite (k = 0) 0 (modeE f k) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h.summable
    · split_ifs
      · exact le_rfl
      · exact modeE_nn _ _
    · split_ifs
      · exact modeE_nn _ _
      · exact le_rfl
  have e : eng f = ∑' k : Mode, ite (k = 0) 0 (modeE f k) := by
    have h2 := h.summable.tsum_eq_add_tsum_ite (0 : Mode)
    rw [h.tsum_eq] at h2
    have h3 := eng_eq h0
    linarith
  rw [e, ← tsum_mul_left]
  unfold gradSq
  refine Summable.tsum_le_tsum (fun k => ?_) (hite.mul_left _) hsum
  split_ifs with hk
  · rw [mul_zero]
    exact mul_nonneg (by unfold waveSq modeSq; positivity) (modeE_nn _ _)
  · refine mul_le_mul_of_nonneg_right ?_ (modeE_nn _ _)
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra hc
      exact hk (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    have h1' : (1:ℤ) ≤ (k i) ^ 2 := by
      have : 0 < (k i) ^ 2 := by positivity
      omega
    have h2' : (1:ℝ) ≤ ((k i : ℝ)) ^ 2 := by exact_mod_cast h1'
    have h3' : (1:ℝ) ≤ modeSq k := by
      unfold modeSq
      exact h2'.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    unfold waveSq
    have := mul_le_mul_of_nonneg_left h3' (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
    simpa using this

lemma eng_decay (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    eng (u t) ≤ eng u₀ * Real.exp (-(8 * π ^ 2) * t) := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun s => eng u₀ - 2 * ∫ τ in (0:ℝ)..s, gradSq (u τ) := ⟨_, rfl⟩
  have hg : ∀ s ∈ Icc (0:ℝ) T, eng (u s) = g s := fun s hs' => by
    rw [hgdef]; exact energy_at hu hd hr hT hs'
  have hFc : ContinuousOn (fun s => Real.exp (8 * π ^ 2 * s) * g s) (Icc 0 T) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact (E37P20.eng_cont hu hd hr hT).congr (fun s hs' => (hg s hs').symm)
  have hanti : AntitoneOn (fun s => Real.exp (8 * π ^ 2 * s) * g s) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hFc
      (f' := fun x => Real.exp (8 * π ^ 2 * x) * (8 * π ^ 2) * g x
        + Real.exp (8 * π ^ 2 * x) * (-(2 * gradSq (u x))))
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have h1 : HasDerivAt (fun s => Real.exp (8 * π ^ 2 * s))
          (Real.exp (8 * π ^ 2 * x) * (8 * π ^ 2)) x := by
        have := ((hasDerivAt_id x).const_mul (8 * π ^ 2)).exp
        simpa using this
      have h2 : HasDerivAt g (-(2 * gradSq (u x))) x := by
        rw [hgdef]; exact E37P20.eng_hasDeriv hu hx
      exact (h1.mul h2).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxI := Ioo_subset_Icc_self hx
      obtain ⟨h3, -, -⟩ := field_facts hs hu hd hr hxI
      have i1 : InHs 1 (u x) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 3) h3
      have i0 : InHs 0 (u x) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 3) h3
      have hp := poincare i1 i0
      rw [hg x hxI] at hp
      have hneg : 8 * π ^ 2 * g x - 2 * gradSq (u x) ≤ 0 := by linarith
      have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (8 * π ^ 2 * x)).le hneg
      refine le_trans (le_of_eq ?_) h
      ring
  have h := hanti (show (0:ℝ) ∈ Icc (0:ℝ) T from ⟨le_rfl, hT⟩) ht ht.1
  have g0 : g 0 = eng u₀ := by
    rw [hgdef]; simp [intervalIntegral.integral_same]
  simp only [g0, mul_zero, Real.exp_zero, one_mul] at h
  rw [← hg t ht] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

lemma after_small_energy (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {a₀ t : ℝ} (ha : a₀ ∈ Icc (0:ℝ) T) (he : eng (u a₀) ≤ 3)
    (ht : a₀ + 1 / (16 * π ^ 2) ≤ t) (htT : t ≤ T) : gradSq (u t) ≤ 360 * π ^ 2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (16 * π ^ 2) := ⟨_, rfl⟩
  rw [← hδ] at ht
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hbT : a₀ + δ ∈ Icc (0:ℝ) T := ⟨add_nonneg ha.1 hδ0.le, ht.trans htT⟩
  have hint : ∀ x y : ℝ, x ∈ Icc (0:ℝ) T → y ∈ Icc (0:ℝ) T → x ≤ y →
      IntervalIntegrable (fun s => gradSq (u s)) volume x y := fun x y hx hy hxy =>
    ((gradSq_cont hu).mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have split : ∀ y ∈ Icc (0:ℝ) T, a₀ ≤ y →
      eng (u y) = eng (u a₀) - 2 * ∫ s in a₀..y, gradSq (u s) := by
    intro y hy hay
    have h1 := energy_at hu hd hr hT ha
    have h2 := energy_at hu hd hr hT hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 a₀ h0m ha ha.1) (hint a₀ y ha hy hay)
    linarith
  have hex : ∃ a ∈ Icc a₀ (a₀ + δ), gradSq (u a) ≤ 24 * π ^ 2 := by
    by_contra hcon
    have hall : ∀ a ∈ Icc a₀ (a₀ + δ), 24 * π ^ 2 < gradSq (u a) := fun a h =>
      not_le.1 (fun hle => hcon ⟨a, h, hle⟩)
    have hgi := hint a₀ (a₀ + δ) ha hbT (le_add_of_nonneg_right hδ0.le)
    have hpos : 0 < ∫ s in a₀..(a₀ + δ), (gradSq (u s) - 24 * π ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hgi.sub intervalIntegrable_const)
        (fun s h => sub_pos.2 (hall s (Ioo_subset_Icc_self h))) (lt_add_of_pos_right _ hδ0)
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
      add_sub_cancel_left, smul_eq_mul] at hpos
    have e : δ * (24 * π ^ 2) = 3 / 2 := by
      have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      rw [hδ]; field_simp; ring
    have h := split (a₀ + δ) hbT (le_add_of_nonneg_right hδ0.le)
    have hnn := eng_nonneg (u (a₀ + δ))
    linarith
  obtain ⟨a, haI, hGa⟩ := hex
  have haT : a ∈ Icc (0:ℝ) T := ⟨ha.1.trans haI.1, haI.2.trans hbT.2⟩
  have hea : eng (u a) ≤ eng (u a₀) := by
    have h := split a haT haI.1
    have hnn : 0 ≤ ∫ s in a₀..a, gradSq (u s) :=
      intervalIntegral.integral_nonneg haI.1 fun s _ => gradSq_nn _
    linarith
  have hP : eng (u a) * gradSq (u a) ≤ 72 * π ^ 2 := by
    refine (mul_le_mul (hea.trans he) hGa (gradSq_nn _) (by norm_num)).trans (le_of_eq ?_)
    ring
  have h := from_half hs hu hd hr haT (show t ∈ Icc a T from ⟨haI.2.trans ht, htT⟩) hP
  linarith

theorem late_bound_log (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hlate : max 0 (Real.log (hsNormSq 1 u₀ / 6)) + 1 / 2 ≤ 8 * π ^ 2 * t) :
    gradSq (u t) ≤ 360 * π ^ 2 := by
  have h8 : (0:ℝ) < 8 * π ^ 2 := by positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max 0 (Real.log (hsNormSq 1 u₀ / 6)) := ⟨_, rfl⟩
  rw [← hL] at hlate
  have hL0 : 0 ≤ L := by rw [hL]; exact le_max_left _ _
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = L / (8 * π ^ 2) := ⟨_, rfl⟩
  have ha00 : 0 ≤ a₀ := by rw [ha₀]; exact div_nonneg hL0 h8.le
  have hsum : a₀ + 1 / (16 * π ^ 2) ≤ t := by
    have e : a₀ + 1 / (16 * π ^ 2) = (L + 1 / 2) / (8 * π ^ 2) := by
      have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      rw [ha₀]; field_simp; ring
    rw [e, div_le_iff₀ h8, mul_comm]
    exact hlate
  have haT : a₀ ∈ Icc (0:ℝ) T :=
    ⟨ha00, ((le_add_of_nonneg_right (by positivity)).trans hsum).trans ht.2⟩
  have hhalf : 2 * eng u₀ ≤ hsNormSq 1 u₀ := by
    have hsplit := (h1_split (hs 1) (hs 0)).2
    have heng := eng_eq (hs 0)
    have hmean : 0 ≤ modeE u₀ 0 := modeE_nn _ _
    have hp := poincare (hs 1) (hs 0)
    have hq : eng u₀ ≤ gradSq u₀ / (4 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact hp
    linarith
  have he0 := eng_nonneg u₀
  have he : eng (u a₀) ≤ 3 := by
    have hdec := eng_decay hs hu hd hr hT haT
    have e : -(8 * π ^ 2) * a₀ = -L := by
      have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      rw [ha₀]; field_simp
    rw [e] at hdec
    refine hdec.trans ?_
    by_cases hA : hsNormSq 1 u₀ ≤ 6
    · have h1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have := mul_le_mul_of_nonneg_left h1 he0
      linarith
    · have hA' : 6 < hsNormSq 1 u₀ := not_le.1 hA
      have hApos : 0 < hsNormSq 1 u₀ / 6 := by linarith
      have hLe : L = Real.log (hsNormSq 1 u₀ / 6) := by
        rw [hL]; exact max_eq_right (Real.log_nonneg (by linarith))
      rw [hLe, Real.exp_neg, Real.exp_log hApos, inv_div, mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
  exact after_small_energy hs hu hd hr hT haT he hsum ht.2

def WindowBoundLog : Prop :=
  ∃ F : ℝ → ℝ, Monotone F ∧ ∀ (u₀ : Field), (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    12 + 1 / 100000 < hsNormSq 1 u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → 1 < T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) →
      8 * π ^ 2 * T < Real.log (hsNormSq 1 u₀ / 6) + 1 / 2 →
      ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ F (hsNorm 1 u₀)

theorem shortBound_iff_window_log : OpenObligations.Torus.Tao.ShortBound ↔ WindowBoundLog := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨F, hF, fun u₀ hs hd hr _ T hT hT1 _ _ u hu => h u₀ hs hd hr T hT hT1 u hu⟩
  · rintro ⟨F, hF, h⟩
    rw [shortBound_iff_window'']
    refine ⟨fun x => max (F x) (Real.sqrt (max x 0 ^ 2 + 90)), ?_, ?_⟩
    · intro x y hxy
      refine max_le_max (hF hxy) (Real.sqrt_le_sqrt ?_)
      have := pow_le_pow_left₀ (le_max_right x 0) (max_le_max hxy (le_refl (0:ℝ))) 2
      linarith
    · intro u₀ hs hd hr hbig T hT hT1 hearly _ u hu
      by_cases hlate : Real.log (hsNormSq 1 u₀ / 6) + 1 / 2 ≤ 8 * π ^ 2 * T
      · refine le_trans ?_ (le_max_right _ _)
        have hTm : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
        have hm : max 0 (Real.log (hsNormSq 1 u₀ / 6)) = Real.log (hsNormSq 1 u₀ / 6) :=
          max_eq_right (Real.log_nonneg (by linarith))
        have hG := late_bound_log hs hu hd hr hT.le hTm (by rw [hm]; exact hlate)
        have hApos : 0 < hsNormSq 1 u₀ := by linarith
        have hc : 90 / hsNormSq 1 u₀ * (4 * π ^ 2 * hsNormSq 1 u₀) = 360 * π ^ 2 := by
          have := hApos.ne'
          field_simp
          ring
        have h1 := h1_le hs hu hd hr hT.le hTm (c := 90 / hsNormSq 1 u₀) (hG.trans (le_of_eq hc.symm))
        have e : (1 + 90 / hsNormSq 1 u₀) * hsNormSq 1 u₀ = hsNormSq 1 u₀ + 90 := by
          have := hApos.ne'
          field_simp
        rw [e] at h1
        unfold hsNorm
        refine Real.sqrt_le_sqrt ?_
        rw [max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hApos.le]
        exact h1
      · exact (h u₀ hs hd hr hbig T hT hT1 hearly (not_le.1 hlate) u hu).trans (le_max_left _ _)

end

end ReviewP23

#print axioms ReviewP23.late_bound_log
#print axioms ReviewP23.shortBound_iff_window_log
