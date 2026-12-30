import E37P20_Boundary_v3

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P23

noncomputable section

open E37P20 (eng eng_nonneg eng_eq field_facts gradSq_bound_strict energy_at)

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem early_bound (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {B : ℝ} (hB : 0 < B) (h0 : gradSq u₀ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (htB : t * B ^ 2 ≤ 16 * π ^ 2) : gradSq (u t) ≤ 2 * B := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 3 / (128 * π ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hgc := gradSq_cont hu
  have hc3 : ContinuousOn (fun s => a * gradSq (u s) ^ 3) (Icc 0 T) :=
    continuousOn_const.mul (hgc.pow 3)
  have hi3 : IntervalIntegrable (fun s => a * gradSq (u s) ^ 3) volume 0 T :=
    hc3.intervalIntegrable_of_Icc hT
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun r => B + ∫ s in (0:ℝ)..r, a * gradSq (u s) ^ 3 := ⟨_, rfl⟩
  have hΦB : ∀ r ∈ Icc (0:ℝ) T, B ≤ Φ r := by
    intro r hr'
    rw [hΦ]
    have h : 0 ≤ ∫ s in (0:ℝ)..r, a * gradSq (u s) ^ 3 :=
      intervalIntegral.integral_nonneg hr'.1 fun s _ => mul_nonneg ha0 (pow_nonneg (gradSq_nn _) 3)
    show B ≤ B + ∫ s in (0:ℝ)..r, a * gradSq (u s) ^ 3
    linarith
  have hGΦ : ∀ r ∈ Icc (0:ℝ) T, gradSq (u r) ≤ Φ r := by
    intro r hr'
    have h := E37P11.gradSq_increment hu hd hr le_rfl hr'.1 hr'.2
    rw [hu.initial] at h
    have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hr')
    have hDi := (E37P11.D_intervalIntegrable hu hd hr hT).mono_set hsub
    have hmono : (∫ s in (0:ℝ)..r, 2 * (stretching (u s) - lapSq (u s)))
        ≤ ∫ s in (0:ℝ)..r, a * gradSq (u s) ^ 3 := by
      refine intervalIntegral.integral_mono_on hr'.1 (hDi.const_mul 2) (hi3.mono_set hsub)
        (fun s hs' => ?_)
      have hsI : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans hr'.2⟩
      obtain ⟨c1, c2, c3⟩ := field_facts hs hu hd hr hsI
      have h1 := E37P20.diff_le_cubic c1 c2 c3
      have e : a * gradSq (u s) ^ 3 = 2 * (3 * gradSq (u s) ^ 3 / (256 * π ^ 2)) := by
        rw [ha]
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rw [e]
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    rw [hΦ]
    show gradSq (u r) ≤ B + ∫ s in (0:ℝ)..r, a * gradSq (u s) ^ 3
    linarith
  have hΦc : ContinuousOn Φ (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi3
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rw [Set.uIcc_of_le hT] at h1
    rw [hΦ]
    exact continuousOn_const.add h1
  have hne : ∀ r ∈ Icc (0:ℝ) T, Φ r ^ 2 ≠ 0 := fun r hr' =>
    pow_ne_zero 2 (lt_of_lt_of_le hB (hΦB r hr')).ne'
  have hΨc : ContinuousOn (fun r => (Φ r ^ 2)⁻¹ + 2 * a * r) (Icc 0 T) :=
    ((hΦc.pow 2).inv₀ hne).add (continuousOn_const.mul continuousOn_id)
  have hmonoΨ : MonotoneOn (fun r => (Φ r ^ 2)⁻¹ + 2 * a * r) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hΨc
      (f' := fun x => -((2:ℕ) * Φ x ^ (2 - 1) * (a * gradSq (u x) ^ 3)) / (Φ x ^ 2) ^ 2 + 2 * a * 1)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have hxI : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hx
      have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hxI)
      have dΦ : HasDerivAt Φ (a * gradSq (u x) ^ 3) x := by
        rw [hΦ]
        exact (intervalIntegral.integral_hasDerivAt_right (hi3.mono_set hsub)
          ((hc3.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hc3.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add B
      exact (((dΦ.pow 2).inv (hne x hxI)).add ((hasDerivAt_id x).const_mul (2 * a))).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxI : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hx
      have hΦp : 0 < Φ x := lt_of_lt_of_le hB (hΦB x hxI)
      have h3 : gradSq (u x) ^ 3 ≤ Φ x ^ 3 := pow_le_pow_left₀ (gradSq_nn _) (hGΦ x hxI) 3
      have e : -((2:ℕ) * Φ x ^ (2 - 1) * (a * gradSq (u x) ^ 3)) / (Φ x ^ 2) ^ 2 + 2 * a * 1
          = 2 * a * (Φ x ^ 3 - gradSq (u x) ^ 3) / Φ x ^ 3 := by
        have := hΦp.ne'
        norm_num
        field_simp
        ring
      rw [e]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two ha0) (sub_nonneg.2 h3)) (pow_pos hΦp 3).le
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have h1 := hmonoΨ h0m ht ht.1
  have hΦ0 : Φ 0 = B := by
    rw [hΦ]
    show B + ∫ s in (0:ℝ)..0, a * gradSq (u s) ^ 3 = B
    rw [intervalIntegral.integral_same, add_zero]
  simp only [hΦ0, mul_zero, add_zero] at h1
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have h2at : 2 * a * t ≤ 3 / 4 * (B ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hB2]
    have hpi : (0:ℝ) < π ^ 2 := by positivity
    have e : 2 * a * t * B ^ 2 = (3 / (64 * π ^ 2)) * (t * B ^ 2) := by
      rw [ha]
      have hpi' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [e]
    have h := mul_le_mul_of_nonneg_left htB (show (0:ℝ) ≤ 3 / (64 * π ^ 2) by positivity)
    refine h.trans (le_of_eq ?_)
    have hpi' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hΦp : 0 < Φ t := lt_of_lt_of_le hB (hΦB t ht)
  have h3 : (4 * B ^ 2)⁻¹ ≤ (Φ t ^ 2)⁻¹ := by
    have e : (4 * B ^ 2)⁻¹ = (B ^ 2)⁻¹ - 3 / 4 * (B ^ 2)⁻¹ := by
      rw [mul_inv]; ring
    rw [e]
    linarith
  have h4 : Φ t ^ 2 ≤ 4 * B ^ 2 :=
    (inv_le_inv₀ (by positivity) (pow_pos hΦp 2)).1 h3
  have h5 : Φ t ≤ 2 * B := by
    have h : Φ t ^ 2 ≤ (2 * B) ^ 2 := by
      rw [mul_pow]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ hΦp.le (by positivity) two_ne_zero).1 h
  exact (hGΦ t ht).trans h5

lemma restart (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) :
    (∀ r, InHs r (u a)) ∧ DivFree (u a) ∧ IsRealField (u a) ∧
      MildSolution 2 1 (T - a) (u a) (fun s => u (a + s)) := by
  obtain ⟨-, hda, hra⟩ := field_facts hs hu hd hr ha
  refine ⟨?_, hda, hra, OpenObligations.Torus.Restart.mild_restart 2 1 T (by norm_num) u₀ u hu a ha⟩
  rcases eq_or_lt_of_le ha.1 with h | h
  · intro r
    rw [← h, hu.initial]
    exact hs r
  · intro r
    exact OpenObligations.Torus.Smooth.K6_smoothing 2 1 T (by norm_num) one_pos u₀ u hu r a ⟨h, ha.2⟩

def th : ℝ := Real.sqrt (Real.sqrt (1 / 2))

lemma th_nonneg : 0 ≤ th := Real.sqrt_nonneg _

lemma th4 : th ^ 4 = 1 / 2 := by
  unfold th
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

lemma th_le : th ≤ 841 / 1000 := by
  refine (pow_le_pow_iff_left₀ th_nonneg (by norm_num) (by norm_num : (4:ℕ) ≠ 0)).1 ?_
  rw [th4]; norm_num

lemma th_lt_one : th < 1 := lt_of_le_of_lt th_le (by norm_num)

lemma exp_factor : Real.exp (27 / (64 * (1 - th))) ≤ 15 := by
  have h1 : (159:ℝ) / 1000 ≤ 1 - th := by linarith [th_le]
  have h2 : 27 / (64 * (1 - th)) ≤ 2 + 654 / 1000 := by
    have h3 : (0:ℝ) < 64 * (1 - th) := by linarith
    rw [div_le_iff₀ h3]
    linarith
  refine (Real.exp_le_exp.2 h2).trans ?_
  rw [Real.exp_add]
  have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 1 ≤ 27182818286 / 10000000000 := by
    have := Real.exp_one_lt_d9
    linarith
  have h5 : Real.exp 2 ≤ 739 / 100 := by
    rw [e2]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le h4 2).trans ?_
    norm_num
  have h6 : Real.exp (654 / 1000) ≤ 1925 / 1000 := by
    have h := Real.exp_bound' (x := 654 / 1000) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h7 := mul_le_mul h5 h6 (Real.exp_pos _).le (by norm_num)
  refine h7.trans (by norm_num)

theorem from_half (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) {a t : ℝ} (ha : a ∈ Icc (0:ℝ) T) (ht : t ∈ Icc a T)
    (hP : eng (u a) * gradSq (u a) ≤ 72 * π ^ 2) : gradSq (u t) ≤ 15 * gradSq (u a) := by
  obtain ⟨hsa, hda, hra, hua⟩ := restart hs hu hd hr ha
  have hta : t - a ∈ Icc (0:ℝ) (T - a) := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hP' : eng (u a) * gradSq (u a) ≤ th ^ 4 * (144 * π ^ 2) := by
    rw [th4]; linarith
  have h := gradSq_bound_strict hsa hua hda hra (sub_nonneg.2 ha.2) th_nonneg th_lt_one hP' (t - a) hta
  have e : a + (t - a) = t := by ring
  simp only [e] at h
  have hg := gradSq_nn (u a)
  have h1θ : 0 < 1 - th := sub_pos.2 th_lt_one
  have hexp : 3 * (eng (u a) * gradSq (u a)) / (512 * π ^ 2 * (1 - th)) ≤ 27 / (64 * (1 - th)) := by
    have h1 : 3 * (eng (u a) * gradSq (u a)) / (512 * π ^ 2 * (1 - th))
        ≤ 3 * (72 * π ^ 2) / (512 * π ^ 2 * (1 - th)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine h1.trans (le_of_eq ?_)
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h1θ' : (1 - th) ≠ 0 := h1θ.ne'
    field_simp
    ring
  have h15 := (Real.exp_le_exp.2 hexp).trans exp_factor
  refine h.trans ?_
  rw [mul_comm (15:ℝ)]
  exact mul_le_mul_of_nonneg_left h15 hg

lemma eng_le (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : eng (u t) ≤ eng u₀ := by
  have h := energy_at hu hd hr hT ht
  have h0 : 0 ≤ ∫ τ in (0:ℝ)..t, gradSq (u τ) :=
    intervalIntegral.integral_nonneg ht.1 fun s _ => gradSq_nn _
  linarith

theorem late_bound (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {B : ℝ} (h0 : gradSq u₀ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hlate : eng u₀ ^ 2 ≤ 144 * π ^ 2 * t) :
    gradSq (u t) ≤ 15 * B := by
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have he0 := eng_nonneg u₀
  by_cases hcase : eng u₀ * B ≤ 72 * π ^ 2
  · have hP : eng (u 0) * gradSq (u 0) ≤ 72 * π ^ 2 := by
      rw [hu.initial]
      exact (mul_le_mul_of_nonneg_left h0 he0).trans hcase
    have h := from_half hs hu hd hr h0m ht hP
    rw [hu.initial] at h
    linarith
  have hcase' := not_le.1 hcase
  have hpi : (0:ℝ) < 144 * π ^ 2 := by positivity
  have he : 0 < eng u₀ := by
    rcases eq_or_lt_of_le he0 with h | h
    · rw [← h, zero_mul] at hcase'
      exact absurd hcase' (not_lt.2 (by positivity))
    · exact h
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = eng u₀ ^ 2 / (144 * π ^ 2) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact div_pos (pow_pos he 2) hpi
  have hτt : τ ≤ t := by rw [hτ, div_le_iff₀ hpi, mul_comm]; exact hlate
  have hτT : τ ∈ Icc (0:ℝ) T := ⟨hτ0.le, hτt.trans ht.2⟩
  have hex : ∃ s ∈ Icc (0:ℝ) τ, eng u₀ * gradSq (u s) ≤ 72 * π ^ 2 := by
    by_contra hcon
    have hall : ∀ s ∈ Icc (0:ℝ) τ, 72 * π ^ 2 / eng u₀ < gradSq (u s) := by
      intro s hs'
      rw [div_lt_iff₀ he]
      by_contra h
      exact hcon ⟨s, hs', by linarith [not_lt.1 h]⟩
    have hgi : IntervalIntegrable (fun s => gradSq (u s)) volume 0 τ :=
      ((gradSq_cont hu).mono (Icc_subset_Icc le_rfl hτT.2)).intervalIntegrable_of_Icc hτ0.le
    have hpos : 0 < ∫ s in (0:ℝ)..τ, (gradSq (u s) - 72 * π ^ 2 / eng u₀) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hgi.sub intervalIntegrable_const)
        (fun s hs' => sub_pos.2 (hall s (Ioo_subset_Icc_self hs'))) hτ0
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hpos
    have hen := energy_at hu hd hr hT hτT
    have hnn := eng_nonneg (u τ)
    have e : τ * (72 * π ^ 2 / eng u₀) = eng u₀ / 2 := by
      rw [hτ]
      have hpi' : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      have he' := he.ne'
      field_simp
      ring
    linarith
  obtain ⟨s, hs', hPs⟩ := hex
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans hτT.2⟩
  have hP : eng (u s) * gradSq (u s) ≤ 72 * π ^ 2 :=
    (mul_le_mul_of_nonneg_right (eng_le hu hd hr hT hsT) (gradSq_nn _)).trans hPs
  have hGs : gradSq (u s) ≤ B :=
    le_of_lt (lt_of_mul_lt_mul_left (lt_of_le_of_lt hPs hcase') he0)
  have h := from_half hs hu hd hr hsT ⟨hs'.2.trans hτt, ht.2⟩ hP
  linarith

theorem failure_history (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {B : ℝ} (h0 : gradSq u₀ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hbig : 15 * B < gradSq (u t)) :
    ∀ s ∈ Icc (0:ℝ) t, 72 * π ^ 2 < eng u₀ * gradSq (u s) := by
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have he0 := eng_nonneg u₀
  have hcase : 72 * π ^ 2 < eng u₀ * B := by
    by_contra h
    have hP : eng (u 0) * gradSq (u 0) ≤ 72 * π ^ 2 := by
      rw [hu.initial]
      exact (mul_le_mul_of_nonneg_left h0 he0).trans (not_lt.1 h)
    have h' := from_half hs hu hd hr h0m ht hP
    rw [hu.initial] at h'
    linarith
  intro s hs'
  by_contra hcon
  have hPs := not_lt.1 hcon
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans ht.2⟩
  have hP : eng (u s) * gradSq (u s) ≤ 72 * π ^ 2 :=
    (mul_le_mul_of_nonneg_right (eng_le hu hd hr hT hsT) (gradSq_nn _)).trans hPs
  have hGs : gradSq (u s) ≤ B :=
    le_of_lt (lt_of_mul_lt_mul_left (lt_of_le_of_lt hPs hcase) he0)
  have h := from_half hs hu hd hr hsT ⟨hs'.2, ht.2⟩ hP
  linarith

lemma datum_facts (hs : ∀ r, InHs r u₀) :
    gradSq u₀ ≤ 4 * π ^ 2 * hsNormSq 1 u₀ ∧ eng u₀ ≤ hsNormSq 1 u₀ := by
  have hsplit := (h1_split (hs 1) (hs 0)).2
  have heng := eng_eq (hs 0)
  have hmean0 : 0 ≤ modeE u₀ 0 := modeE_nn _ _
  have he0 := eng_nonneg u₀
  have hg0 := gradSq_nn u₀
  have hpi : (0:ℝ) < 4 * π ^ 2 := by positivity
  have hq : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hg0 hpi.le
  refine ⟨?_, by linarith⟩
  have h : gradSq u₀ / (4 * π ^ 2) ≤ hsNormSq 1 u₀ := by linarith
  rw [div_le_iff₀ hpi] at h
  linarith

lemma h1_le (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {c : ℝ}
    (hG : gradSq (u t) ≤ c * (4 * π ^ 2 * hsNormSq 1 u₀)) :
    hsNormSq 1 (u t) ≤ (1 + c) * hsNormSq 1 u₀ := by
  obtain ⟨h3, -, -⟩ := field_facts hs hu hd hr ht
  have i1 : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 3) h3
  have i0 : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 3) h3
  have hsplit := (h1_split i1 i0).2
  have h00 : hsNormSq 0 (u t) ≤ hsNormSq 1 u₀ := by
    have a := eng_eq i0
    have b := eng_eq (hs 0)
    have d := (h1_split (hs 1) (hs 0)).2
    have hz : modeE (u t) 0 = modeE u₀ 0 := by
      unfold modeE
      rw [zero_mode_const hu ht]
    have hle := eng_le hu hd hr hT ht
    have hq : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn u₀) (by positivity)
    linarith
  have hq : gradSq (u t) / (4 * π ^ 2) ≤ c * hsNormSq 1 u₀ := by
    rw [div_le_iff₀ (by positivity)]
    refine hG.trans (le_of_eq ?_)
    ring
  rw [hsplit]
  linarith

theorem outside_window (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hw : t * (π ^ 2 * hsNormSq 1 u₀ ^ 2) ≤ 1 ∨ hsNormSq 1 u₀ ^ 2 ≤ 144 * π ^ 2 * t) :
    hsNorm 1 (u t) ≤ 4 * hsNorm 1 u₀ := by
  obtain ⟨hG0, he⟩ := datum_facts hs
  have he0 := eng_nonneg u₀
  have hA0 : 0 ≤ hsNormSq 1 u₀ := he0.trans he
  have finish : ∀ c : ℝ, c ≤ 15 → gradSq (u t) ≤ c * (4 * π ^ 2 * hsNormSq 1 u₀) →
      hsNorm 1 (u t) ≤ 4 * hsNorm 1 u₀ := by
    intro c hc hG
    have h := h1_le hs hu hd hr hT ht hG
    have h16 : hsNormSq 1 (u t) ≤ 16 * hsNormSq 1 u₀ :=
      h.trans (mul_le_mul_of_nonneg_right (by linarith) hA0)
    unfold hsNorm
    refine (Real.sqrt_le_sqrt h16).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
      show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rcases eq_or_lt_of_le hA0 with hz | hApos
  · have hG : gradSq (u t) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlate : eng u₀ ^ 2 ≤ 144 * π ^ 2 * t := by
        have : eng u₀ = 0 := le_antisymm (hz ▸ he) he0
        rw [this]
        have := ht.1
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 144 * π ^ 2 by positivity) ht.1]
      have h := late_bound hs hu hd hr hT (B := ε / 15)
        (by rw [← hz, mul_zero] at hG0; linarith) ht hlate
      linarith
    exact finish 0 (by norm_num) (by rw [zero_mul]; exact hG)
  rcases hw with hearly | hlate
  · have hB : 0 < 4 * π ^ 2 * hsNormSq 1 u₀ := mul_pos (by positivity) hApos
    have htB : t * (4 * π ^ 2 * hsNormSq 1 u₀) ^ 2 ≤ 16 * π ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hearly (show (0:ℝ) ≤ 16 * π ^ 2 by positivity)
      calc t * (4 * π ^ 2 * hsNormSq 1 u₀) ^ 2
          = 16 * π ^ 2 * (t * (π ^ 2 * hsNormSq 1 u₀ ^ 2)) := by ring
        _ ≤ 16 * π ^ 2 * 1 := h
        _ = 16 * π ^ 2 := by ring
    exact finish 2 (by norm_num) (early_bound hs hu hd hr hT hB hG0 ht htB)
  · have hl : eng u₀ ^ 2 ≤ 144 * π ^ 2 * t := (pow_le_pow_left₀ he0 he 2).trans hlate
    exact finish 15 le_rfl (late_bound hs hu hd hr hT hG0 ht hl)

def WindowBound : Prop :=
  ∃ F : ℝ → ℝ, Monotone F ∧ ∀ (u₀ : Field), (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → 1 < T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) →
      144 * π ^ 2 * T < hsNormSq 1 u₀ ^ 2 →
      ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ F (hsNorm 1 u₀)

theorem shortBound_iff_window : OpenObligations.Torus.Tao.ShortBound ↔ WindowBound := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨F, hF, fun u₀ hs hd hr T hT hT1 _ _ u hu => h u₀ hs hd hr T hT hT1 u hu⟩
  · rintro ⟨F, hF, h⟩
    refine ⟨fun x => max (F x) (4 * max x 0), ?_, ?_⟩
    · intro x y hxy
      exact max_le_max (hF hxy) (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by norm_num))
    · intro u₀ hs hd hr T hT hT1 u hu
      by_cases hw : T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) ≤ 1 ∨ hsNormSq 1 u₀ ^ 2 ≤ 144 * π ^ 2 * T
      · have h1 := outside_window hs hu hd hr hT.le (t := T) ⟨hT.le, le_rfl⟩ hw
        exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
          (le_max_right _ _))
      · rw [not_or, not_le, not_le] at hw
        exact (h u₀ hs hd hr T hT hT1 hw.1 hw.2 u hu).trans (le_max_left _ _)

end

end E37P23

#print axioms E37P23.early_bound
#print axioms E37P23.late_bound
#print axioms E37P23.outside_window
#print axioms E37P23.failure_history
#print axioms E37P23.shortBound_iff_window
