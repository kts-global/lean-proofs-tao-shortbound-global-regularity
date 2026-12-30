import Mathlib

open Set MeasureTheory intervalIntegral

namespace E37P14

theorem barrier_step {Y H : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hYc : ContinuousOn Y (Icc a b))
    (hH : IntervalIntegrable H volume a b) (hH0 : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hsmall : K * ∫ s in a..b, H s ≤ 1 / 2) (hYa : Y a ≤ 0)
    (hint : ∀ t ∈ Icc a b, Y t ≤ Y a + K * ∫ s in a..t, H s * Y s) :
    ∀ t ∈ Icc a b, Y t ≤ 0 := by
  intro t ht
  by_contra hcon
  have hpos : 0 < Y t := not_le.1 hcon
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hYc
  have hmx : ∀ s ∈ Icc a b, Y s ≤ Y x := fun s hs => isMaxOn_iff.1 hmax s hs
  have hM : 0 < Y x := lt_of_lt_of_le hpos (hmx t ht)
  have hxa : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hHx : IntervalIntegrable H volume a x :=
    hH.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab]; exact hx))
  have hHxb : IntervalIntegrable H volume x b :=
    hH.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact hx) Set.right_mem_uIcc)
  have hYx : ContinuousOn Y (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hxa]
    exact hYc.mono (Icc_subset_Icc_right hxb)
  have hHY : IntervalIntegrable (fun s => H s * Y s) volume a x := hHx.mul_continuousOn hYx
  have hHM : IntervalIntegrable (fun s => H s * Y x) volume a x := hHx.mul_const (Y x)
  have h1 : (∫ s in a..x, H s * Y s) ≤ ∫ s in a..x, H s * Y x :=
    intervalIntegral.integral_mono_on hxa hHY hHM (fun s hs =>
      mul_le_mul_of_nonneg_left (hmx s ⟨hs.1, hs.2.trans hxb⟩) (hH0 s ⟨hs.1, hs.2.trans hxb⟩))
  have h2 : (∫ s in a..x, H s * Y x) = (∫ s in a..x, H s) * Y x := by
    rw [intervalIntegral.integral_mul_const]
  have h3 : (∫ s in a..x, H s) ≤ ∫ s in a..b, H s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hHx hHxb
    have hnn : 0 ≤ ∫ s in x..b, H s :=
      intervalIntegral.integral_nonneg hxb (fun s hs => hH0 s ⟨hxa.trans hs.1, hs.2⟩)
    linarith
  have h4 : K * (∫ s in a..x, H s * Y s) ≤ K * ((∫ s in a..x, H s) * Y x) :=
    mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) hK
  have h5 : K * ((∫ s in a..x, H s) * Y x) ≤ K * ((∫ s in a..b, H s) * Y x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hM.le) hK
  have h6 : (K * ∫ s in a..b, H s) * Y x ≤ 1 / 2 * Y x :=
    mul_le_mul_of_nonneg_right hsmall hM.le
  have h7 := hint x hx
  have e : K * ((∫ s in a..b, H s) * Y x) = (K * ∫ s in a..b, H s) * Y x := by ring
  linarith

theorem barrier_gronwall {Y H : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hYc : ContinuousOn Y (Icc 0 T))
    (hH : IntervalIntegrable H volume 0 T) (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (hY0 : Y 0 ≤ 0)
    (hint : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      Y t ≤ Y s + K * ∫ r in s..t, H r * Y r) :
    ∀ t ∈ Icc (0 : ℝ) T, Y t ≤ 0 := by
  have hPc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, H r) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hH
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rwa [Set.uIcc_of_le hT] at h1
  have hPK : ContinuousOn (fun t => K * ∫ r in (0 : ℝ)..t, H r) (Icc 0 T) :=
    continuousOn_const.mul hPc
  have hcl : IsClosed (Y ⁻¹' Iic (0 : ℝ) ∩ Icc (0 : ℝ) T) := by
    rw [Set.inter_comm]
    exact hYc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hgt : ∀ x ∈ Y ⁻¹' Iic (0 : ℝ) ∩ Ico (0 : ℝ) T, ∀ y ∈ Ioi x,
      (Y ⁻¹' Iic (0 : ℝ) ∩ Ioc x y).Nonempty := by
    rintro x ⟨hxS, hx0, hxT⟩ y hy
    have hy' : x < y := hy
    have hxY : Y x ≤ 0 := hxS
    have hxI : x ∈ Icc (0 : ℝ) T := ⟨hx0, hxT.le⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hPK x hxI) (1 / 2) (by norm_num)
    obtain ⟨b, hxb, hby, hbT, hbd⟩ : ∃ b : ℝ, x < b ∧ b ≤ y ∧ b ≤ T ∧ b ≤ x + δ / 2 :=
      ⟨min (min y T) (x + δ / 2), lt_min (lt_min hy' hxT) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hbI : b ∈ Icc (0 : ℝ) T := ⟨hx0.trans hxb.le, hbT⟩
    have hdist := hδ' hbI (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxb)]; linarith)
    have hdist' : dist (K * ∫ r in (0 : ℝ)..b, H r) (K * ∫ r in (0 : ℝ)..x, H r) < 1 / 2 := hdist
    rw [Real.dist_eq] at hdist'
    have hsub : Set.uIcc x b ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hxI) (by rw [Set.uIcc_of_le hT]; exact hbI)
    have hsub0 : Set.uIcc 0 x ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
        (by rw [Set.uIcc_of_le hT]; exact hxI)
    have hHxb : IntervalIntegrable H volume x b := hH.mono_set hsub
    have hH0x : IntervalIntegrable H volume 0 x := hH.mono_set hsub0
    have hadd := intervalIntegral.integral_add_adjacent_intervals hH0x hHxb
    have hsmall : K * ∫ r in x..b, H r ≤ 1 / 2 := by
      have e0 : (∫ r in x..b, H r) = (∫ r in (0 : ℝ)..b, H r) - ∫ r in (0 : ℝ)..x, H r := by linarith
      rw [e0, mul_sub]
      have habs := le_abs_self (K * (∫ r in (0 : ℝ)..b, H r) - K * ∫ r in (0 : ℝ)..x, H r)
      linarith
    have hstep := barrier_step hxb.le hK (hYc.mono (Icc_subset_Icc hx0 hbT)) hHxb
      (fun t ht => hH0 t ⟨hx0.trans ht.1, ht.2.trans hbT⟩) hsmall hxY
      (fun t ht => hint x hxI t ⟨hx0.trans ht.1, ht.2.trans hbT⟩ ht.1)
    exact ⟨b, hstep b ⟨hxb.le, le_rfl⟩, hxb, hby⟩
  have hsub := hcl.Icc_subset_of_forall_exists_gt hY0 hgt
  intro t ht
  exact hsub ht

theorem reserve_of_rate {G D H : ℝ → ℝ} {T kap : ℝ} (hT : 0 ≤ T)
    (hD : IntervalIntegrable D volume 0 T) (hH : IntervalIntegrable H volume 0 T)
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → G t - G s = 2 * ∫ r in s..t, D r)
    (hrate : ∀ t ∈ Icc (0 : ℝ) T, 2 * D t ≤ -kap * H t) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      G t + kap * ∫ r in s..t, H r ≤ G s := by
  intro s hs t ht hst
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hs) (by rw [Set.uIcc_of_le hT]; exact ht)
  have hDst : IntervalIntegrable D volume s t := hD.mono_set hsub
  have hHst : IntervalIntegrable H volume s t := hH.mono_set hsub
  have hmono : (∫ r in s..t, 2 * D r) ≤ ∫ r in s..t, -kap * H r :=
    intervalIntegral.integral_mono_on hst (hDst.const_mul 2) (hHst.const_mul (-kap))
      (fun r hr => hrate r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have e := hinc s hs t ht hst
  linarith

theorem barrier_closed {G D H : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hGc : ContinuousOn G (Icc 0 T))
    (hD : IntervalIntegrable D volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → G t - G s = 2 * ∫ r in s..t, D r)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, 2 * D t ≤ (K * G t - 1) * H t)
    (h0 : K * G 0 ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, K * G t ≤ 1 := by
  have hYc : ContinuousOn (fun t => K * G t - 1) (Icc 0 T) :=
    (continuousOn_const.mul hGc).sub continuousOn_const
  have hint : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      (K * G t - 1) ≤ (K * G s - 1) + K * ∫ r in s..t, H r * (K * G r - 1) := by
    intro s hs t ht hst
    have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact hs) (by rw [Set.uIcc_of_le hT]; exact ht)
    have hDst : IntervalIntegrable D volume s t := hD.mono_set hsub
    have hHst : IntervalIntegrable H volume s t := hH.mono_set hsub
    have hYst : ContinuousOn (fun r => K * G r - 1) (Set.uIcc s t) := by
      rw [Set.uIcc_of_le hst]
      exact hYc.mono (Icc_subset_Icc hs.1 ht.2)
    have hHY : IntervalIntegrable (fun r => H r * (K * G r - 1)) volume s t :=
      hHst.mul_continuousOn hYst
    have hmono : (∫ r in s..t, 2 * D r) ≤ ∫ r in s..t, H r * (K * G r - 1) :=
      intervalIntegral.integral_mono_on hst (hDst.const_mul 2) hHY (fun r hr => by
        have := hdiff r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
        linarith)
    rw [intervalIntegral.integral_const_mul] at hmono
    have e2 := hinc s hs t ht hst
    have h3 : K * (G t - G s) ≤ K * ∫ r in s..t, H r * (K * G r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have key := barrier_gronwall hT hK hYc hH hH0 (by show K * G 0 - 1 ≤ 0; linarith) hint
  intro t ht
  have h' : K * G t - 1 ≤ 0 := key t ht
  linarith

end E37P14

#print axioms E37P14.barrier_step
#print axioms E37P14.barrier_gronwall
#print axioms E37P14.reserve_of_rate
#print axioms E37P14.barrier_closed
