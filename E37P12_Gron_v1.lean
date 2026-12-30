import Mathlib

open Set MeasureTheory intervalIntegral
open scoped BigOperators Real

namespace E37P12

theorem gronwall_int {f c : ℝ → ℝ} {a b A : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hc : ContinuousOn c (Icc a b))
    (hc0 : ∀ t ∈ Icc a b, 0 ≤ c t)
    (h : ∀ t ∈ Icc a b, f t ≤ A + ∫ s in a..t, c s * f s) :
    ∀ t ∈ Icc a b, f t ≤ A * Real.exp (∫ s in a..t, c s) := by
  have hcf : ContinuousOn (fun s => c s * f s) (Icc a b) := hc.mul hf
  have hprim : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      ContinuousOn (fun t => ∫ s in a..t, g s) (Icc a b) := by
    intro g hg
    have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi
      (Set.left_mem_uIcc : a ∈ Set.uIcc a b)
    rwa [Set.uIcc_of_le hab] at h1
  have hder : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → ∀ t ∈ Ioo a b,
      HasDerivAt (fun x => ∫ s in a..x, g s) (g t) t := by
    intro g hg t ht
    have hgI : IntervalIntegrable g volume a t :=
      (hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hgo : ContinuousOn g (Ioo a b) := hg.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right hgI
      (hgo.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hgo.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hV_cont : ContinuousOn
      (fun t => (A + ∫ s in a..t, c s * f s) * Real.exp (-∫ s in a..t, c s)) (Icc a b) := by
    have h1 : ContinuousOn (fun t => A + ∫ s in a..t, c s * f s) (Icc a b) :=
      continuousOn_const.add (hprim _ hcf)
    have h2 : ContinuousOn (fun t => Real.exp (-∫ s in a..t, c s)) (Icc a b) :=
      Real.continuous_exp.comp_continuousOn (hprim _ hc).neg
    exact h1.mul h2
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt
      (fun x => (A + ∫ s in a..x, c s * f s) * Real.exp (-∫ s in a..x, c s))
      (c t * f t * Real.exp (-∫ s in a..t, c s) +
        (A + ∫ s in a..t, c s * f s) * (Real.exp (-∫ s in a..t, c s) * -c t)) t := by
    intro t ht
    have hu' : HasDerivAt (fun x => A + ∫ s in a..x, c s * f s) (c t * f t) t :=
      (hder _ hcf t ht).const_add A
    have hI' : HasDerivAt (fun x => ∫ s in a..x, c s) (c t) t := hder _ hc t ht
    exact hu'.mul hI'.neg.exp
  have hV_anti : AntitoneOn
      (fun t => (A + ∫ s in a..t, c s * f s) * Real.exp (-∫ s in a..t, c s)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hV_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have hft := h t ⟨ht.1.le, ht.2.le⟩
      have hct := hc0 t ⟨ht.1.le, ht.2.le⟩
      have hE := (Real.exp_pos (-∫ s in a..t, c s)).le
      have h1 : 0 ≤ Real.exp (-∫ s in a..t, c s) * c t * ((A + ∫ s in a..t, c s * f s) - f t) :=
        mul_nonneg (mul_nonneg hE hct) (sub_nonneg.2 hft)
      nlinarith [h1]
  intro t ht
  have hle := hV_anti (left_mem_Icc.2 hab) ht ht.1
  simp only [intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have hexp := Real.exp_pos (∫ s in a..t, c s)
  have h2 : (A + ∫ s in a..t, c s * f s) ≤ A * Real.exp (∫ s in a..t, c s) := by
    have h3 := mul_le_mul_of_nonneg_right hle hexp.le
    have h4 : (A + ∫ s in a..t, c s * f s) * Real.exp (-∫ s in a..t, c s) *
        Real.exp (∫ s in a..t, c s) = A + ∫ s in a..t, c s * f s := by
      rw [mul_assoc, ← Real.exp_add]; simp
    linarith
  exact (h t ht).trans h2

theorem quad_comparison_int {G D : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ t ∈ Icc a b, D t ≤ C * G t ^ 2) :
    ∀ t ∈ Icc a b, G t ≤ G a * Real.exp (2 * C * ∫ s in a..t, G s) := by
  have hc : ContinuousOn (fun s => 2 * C * G s) (Icc a b) := continuousOn_const.mul hGc
  have key := gronwall_int (f := G) (c := fun s => 2 * C * G s) (A := G a) hab hGc hc
    (fun t ht => mul_nonneg (mul_nonneg (by norm_num) hC) (hG0 t ht)) ?_
  · intro t ht
    have h1 := key t ht
    rwa [intervalIntegral.integral_const_mul] at h1
  · intro t ht
    have hat : a ≤ t := ht.1
    have hDt : IntervalIntegrable D volume a t :=
      hD.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab]; exact ht))
    have hG2 : IntervalIntegrable (fun s => C * G s ^ 2) volume a t :=
      ((continuousOn_const.mul (hGc.pow 2)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc hat
    have hmono : (∫ s in a..t, D s) ≤ ∫ s in a..t, C * G s ^ 2 :=
      intervalIntegral.integral_mono_on hat hDt hG2 (fun s hs => hsev s ⟨hs.1, hs.2.trans ht.2⟩)
    have e : (∫ s in a..t, 2 * C * G s * G s) = 2 * ∫ s in a..t, C * G s ^ 2 := by
      have : ∀ s, 2 * C * G s * G s = 2 * (C * G s ^ 2) := fun s => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul]
    beta_reduce
    rw [e]
    have := hinc t ht
    linarith

theorem quad_zero_stays {G D : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ t ∈ Icc a b, D t ≤ C * G t ^ 2) (h0 : G a = 0) :
    ∀ t ∈ Icc a b, G t = 0 := by
  intro t ht
  have h := quad_comparison_int hab hC hGc hG0 hD hinc hsev t ht
  rw [h0, zero_mul] at h
  exact le_antisymm h (hG0 t ht)

theorem quad_budget {G D : ℝ → ℝ} {a b C R2 : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ t ∈ Icc a b, D t ≤ C * G t ^ 2)
    (hbud : (∫ s in a..b, G s) ≤ R2 / 2) :
    ∀ t ∈ Icc a b, G t ≤ G a * Real.exp (C * R2) := by
  intro t ht
  have h := quad_comparison_int hab hC hGc hG0 hD hinc hsev t ht
  have hGat : IntervalIntegrable G volume a t :=
    (hGc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hGtb : IntervalIntegrable G volume t b :=
    (hGc.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hGat hGtb
  have hnn : 0 ≤ ∫ s in t..b, G s :=
    intervalIntegral.integral_nonneg ht.2 (fun s hs => hG0 s ⟨ht.1.trans hs.1, hs.2⟩)
  have hle : (∫ s in a..t, G s) ≤ R2 / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hC
  have hexp : Real.exp (2 * C * ∫ s in a..t, G s) ≤ Real.exp (C * R2) :=
    Real.exp_le_exp.2 (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_left hexp (hG0 a ⟨le_rfl, hab⟩))

theorem log_gain_le_int {f D φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, f t - f a = 2 * ∫ s in a..t, D s)
    (hφc : ContinuousOn φ (Icc a b)) (hφ0 : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hsev : ∀ t ∈ Icc a b, D t ≤ φ t * f t) :
    Real.log (f b) - Real.log (f a) ≤ 2 * ∫ t in a..b, φ t := by
  have hc : ContinuousOn (fun s => 2 * φ s) (Icc a b) := continuousOn_const.mul hφc
  have key := gronwall_int (f := f) (c := fun s => 2 * φ s) (A := f a) hab hfc hc
    (fun t ht => mul_nonneg (by norm_num) (hφ0 t ht)) ?_
  · have h1 := key b ⟨hab, le_rfl⟩
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : Real.log (f b) ≤ Real.log (f a * Real.exp (2 * ∫ s in a..b, φ s)) :=
      Real.log_le_log (hpos b ⟨hab, le_rfl⟩) h1
    rw [Real.log_mul (hpos a ⟨le_rfl, hab⟩).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  · intro t ht
    beta_reduce
    have hat : a ≤ t := ht.1
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hDt : IntervalIntegrable D volume a t :=
      hD.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab]; exact ht))
    have hφf : IntervalIntegrable (fun s => φ s * f s) volume a t :=
      ((hφc.mul hfc).mono hsub).intervalIntegrable_of_Icc hat
    have hmono := intervalIntegral.integral_mono_on hat hDt hφf
      (fun s hs => hsev s ⟨hs.1, hs.2.trans ht.2⟩)
    have e : (∫ s in a..t, 2 * φ s * f s) = 2 * ∫ s in a..t, φ s * f s := by
      have : ∀ s, 2 * φ s * f s = 2 * (φ s * f s) := fun s => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul]
    rw [e]
    have := hinc t ht
    linarith

theorem increment_from {G D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s) {a' : ℝ} (ha' : a' ∈ Icc a b) :
    ∀ t ∈ Icc a' b, G t - G a' = 2 * ∫ s in a'..t, D s := by
  intro t ht
  have htm : t ∈ Icc a b := ⟨ha'.1.trans ht.1, ht.2⟩
  have hI : ∀ x ∈ Icc a b, IntervalIntegrable D volume a x := fun x hx =>
    hD.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab]; exact hx))
  have hsub := intervalIntegral.integral_interval_sub_left (hI t htm) (hI a' ha')
  have h1 := hinc t htm
  have h2 := hinc a' ha'
  linarith

theorem pos_of_end_pos {G D : ℝ → ℝ} {a b q : ℝ} (hab : a ≤ b) (hq : 0 ≤ q)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ t ∈ Icc a b, D t ≤ q * G t ^ 2) (hb : 0 < G b) :
    ∀ t ∈ Icc a b, 0 < G t := by
  intro t ht
  by_contra hneg
  have h0 : G t = 0 := le_antisymm (not_lt.1 hneg) (hG0 t ht)
  have htb : t ≤ b := ht.2
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hDtb : IntervalIntegrable D volume t b :=
    hD.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact ht)
      (by rw [Set.uIcc_of_le hab]; exact ⟨hab, le_rfl⟩))
  have hz := quad_zero_stays htb hq (hGc.mono hsub) (fun s hs => hG0 s (hsub hs)) hDtb
    (increment_from hab hD hinc ht) (fun s hs => hsev s (hsub hs)) h0 b ⟨htb, le_rfl⟩
  linarith

theorem doubling_cost_int {G D : ℝ → ℝ} {a b q K : ℝ} (hab : a ≤ b) (hq : 0 ≤ q) (hK : 0 < K)
    (hGc : ContinuousOn G (Icc a b)) (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hD : IntervalIntegrable D volume a b)
    (hinc : ∀ t ∈ Icc a b, G t - G a = 2 * ∫ s in a..t, D s)
    (hsev : ∀ t ∈ Icc a b, D t ≤ q * G t ^ 2)
    (hGa : G a = K) (hGb : G b = 2 * K) :
    Real.log 2 ≤ 2 * q * ∫ t in a..b, G t := by
  have hpos := pos_of_end_pos hab hq hGc hG0 hD hinc hsev (by rw [hGb]; linarith)
  have hφ : ContinuousOn (fun t => q * G t) (Icc a b) := continuousOn_const.mul hGc
  have h := log_gain_le_int (f := G) (D := D) (φ := fun t => q * G t) hab hGc hpos hD hinc hφ
    (fun t ht => mul_nonneg hq (hG0 t ht))
    (fun t ht => le_of_le_of_eq (hsev t ht) (by ring))
  rw [hGa, hGb, Real.log_mul (by norm_num) hK.ne', intervalIntegral.integral_const_mul] at h
  linarith

theorem sum_integral_chain {G : ℝ → ℝ} {T : ℝ} (hGc : ContinuousOn G (Icc (0 : ℝ) T))
    (hG0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G t) (a b : ℕ → ℝ) (n : ℕ)
    (hmem : ∀ j, j ≤ n → a j ∈ Icc (0 : ℝ) T)
    (hchain : ∀ j, j < n → a j ≤ b j ∧ b j ≤ a (j + 1)) :
    a 0 ≤ a n ∧ ∑ j ∈ Finset.range n, ∫ s in a j..b j, G s ≤ ∫ s in a 0..a n, G s := by
  have hI : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, IntervalIntegrable G volume x y :=
    fun x hx y hy => (hGc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have key : ∀ m, m ≤ n → a 0 ≤ a m ∧
      ∑ j ∈ Finset.range m, ∫ s in a j..b j, G s ≤ ∫ s in a 0..a m, G s := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨hmono, hsum⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hab, hba⟩ := hchain m (Nat.lt_of_succ_le hm)
      have ham := hmem m (Nat.le_of_succ_le hm)
      have ham1 := hmem (m + 1) hm
      have hbm : b m ∈ Icc (0 : ℝ) T := ⟨ham.1.trans hab, hba.trans ham1.2⟩
      refine ⟨hmono.trans (hab.trans hba), ?_⟩
      rw [Finset.sum_range_succ]
      have hsplit : (∫ s in a m..b m, G s) + (∫ s in b m..a (m + 1), G s) = ∫ s in a m..a (m + 1), G s :=
        intervalIntegral.integral_add_adjacent_intervals (hI _ ham _ hbm) (hI _ hbm _ ham1)
      have hnn : 0 ≤ ∫ s in b m..a (m + 1), G s :=
        intervalIntegral.integral_nonneg hba (fun s hs => hG0 s ⟨hbm.1.trans hs.1, hs.2.trans ham1.2⟩)
      have hadd : (∫ s in a 0..a m, G s) + (∫ s in a m..a (m + 1), G s) = ∫ s in a 0..a (m + 1), G s :=
        intervalIntegral.integral_add_adjacent_intervals (hI _ (hmem 0 (Nat.zero_le _)) _ ham) (hI _ ham _ ham1)
      linarith
  exact key n le_rfl

theorem disjoint_doubling_sum {G D : ℝ → ℝ} {T R2 : ℝ} (hT : 0 ≤ T)
    (hGc : ContinuousOn G (Icc (0 : ℝ) T)) (hG0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G t)
    (hD : IntervalIntegrable D volume 0 T)
    (hinc : ∀ t ∈ Icc (0 : ℝ) T, G t - G 0 = 2 * ∫ s in (0 : ℝ)..t, D s)
    (hbud : (∫ s in (0 : ℝ)..T, G s) ≤ R2 / 2)
    (n : ℕ) (a b q K : ℕ → ℝ)
    (hmem : ∀ j, j ≤ n → a j ∈ Icc (0 : ℝ) T)
    (hchain : ∀ j, j < n → a j ≤ b j ∧ b j ≤ a (j + 1))
    (hq : ∀ j, j < n → 0 < q j) (hK : ∀ j, j < n → 0 < K j)
    (hGa : ∀ j, j < n → G (a j) = K j) (hGb : ∀ j, j < n → G (b j) = 2 * K j)
    (hsev : ∀ j, j < n → ∀ t ∈ Icc (a j) (b j), D t ≤ q j * G t ^ 2) :
    Real.log 2 * ∑ j ∈ Finset.range n, 1 / q j ≤ R2 := by
  have hI : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, IntervalIntegrable G volume x y :=
    fun x hx y hy => (hGc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have hper : ∀ j, j < n → Real.log 2 / (2 * q j) ≤ ∫ s in a j..b j, G s := by
    intro j hj
    obtain ⟨hab, hba⟩ := hchain j hj
    have haj := hmem j hj.le
    have haj1 := hmem (j + 1) hj
    have hbj : b j ∈ Icc (0 : ℝ) T := ⟨haj.1.trans hab, hba.trans haj1.2⟩
    have hsubI : Icc (a j) (b j) ⊆ Icc (0 : ℝ) T := fun s hs => ⟨haj.1.trans hs.1, hs.2.trans hbj.2⟩
    have hDj : IntervalIntegrable D volume (a j) (b j) :=
      hD.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact haj)
        (by rw [Set.uIcc_of_le hT]; exact hbj))
    have hincj := increment_from hT hD hinc haj
    have hq' := hq j hj
    have h := doubling_cost_int hab hq'.le (hK j hj) (hGc.mono hsubI) (fun s hs => hG0 s (hsubI hs)) hDj
      (fun t ht => hincj t ⟨ht.1, ht.2.trans hbj.2⟩) (hsev j hj) (hGa j hj) (hGb j hj)
    rw [div_le_iff₀ (mul_pos two_pos hq')]
    linarith
  obtain ⟨hmono, hsum⟩ := sum_integral_chain hGc hG0 a b n hmem hchain
  have h0n : ∫ s in a 0..a n, G s ≤ ∫ s in (0 : ℝ)..T, G s := by
    have ha0 := hmem 0 (Nat.zero_le _)
    have han := hmem n le_rfl
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hI _ (left_mem_Icc.2 hT) _ ha0) (hI _ ha0 _ han)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hI _ (left_mem_Icc.2 hT) _ han) (hI _ han _ (right_mem_Icc.2 hT))
    have n1 : 0 ≤ ∫ s in (0 : ℝ)..a 0, G s :=
      intervalIntegral.integral_nonneg ha0.1 (fun s hs => hG0 s ⟨hs.1, hs.2.trans ha0.2⟩)
    have n2 : 0 ≤ ∫ s in a n..T, G s :=
      intervalIntegral.integral_nonneg han.2 (fun s hs => hG0 s ⟨han.1.trans hs.1, hs.2⟩)
    linarith
  have hsum2 : ∑ j ∈ Finset.range n, Real.log 2 / (2 * q j) ≤ ∑ j ∈ Finset.range n, ∫ s in a j..b j, G s :=
    Finset.sum_le_sum (fun j hj => hper j (Finset.mem_range.1 hj))
  have heq : ∑ j ∈ Finset.range n, Real.log 2 / (2 * q j) =
      Real.log 2 / 2 * ∑ j ∈ Finset.range n, 1 / q j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

end E37P12

#print axioms E37P12.gronwall_int
#print axioms E37P12.quad_comparison_int
#print axioms E37P12.quad_zero_stays
#print axioms E37P12.quad_budget
#print axioms E37P12.log_gain_le_int
#print axioms E37P12.increment_from
#print axioms E37P12.pos_of_end_pos
#print axioms E37P12.doubling_cost_int
#print axioms E37P12.sum_integral_chain
#print axioms E37P12.disjoint_doubling_sum
