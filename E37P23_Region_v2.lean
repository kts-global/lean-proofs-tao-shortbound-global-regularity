import E37P23_Window_v2

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P23

noncomputable section

open E37P20

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem lattice_sum_reserve {ν : ℝ} (hν : 0 < ν) :
    ∑' k, lamT ν k ≤ (2 * π ^ 2 * ν - (π - 3) * ((1 - Real.exp (-(ν ^ 2 * 3))) / 2)) / ν ^ 2 := by
  have hc : 0 < ν ^ 2 := by positivity
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = (1 - Real.exp (-(ν ^ 2 * 3))) / 2 := ⟨_, rfl⟩
  rw [← hc0def]
  have h3π : (3:ℝ) < π := Real.pi_gt_three
  have hfin : ∀ F : Finset Mode, (∀ k ∈ F, k ≠ 0) →
      ν ^ 2 * ∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹ ≤ 2 * π ^ 2 * ν - (π - 3) * c0 := by
    intro F hF
    have hti : ∀ k ∈ F, IntegrableOn
        (fun t => (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))) (Ioi 0) :=
      fun k hk => (term_integral (modeSq_pos' (hF k hk)) hc).1
    have h1 : ∑ k ∈ F, ν ^ 2 * (modeSq k * (modeSq k + ν ^ 2))⁻¹
        = ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t)) := by
      rw [integral_finsetSum F hti]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(term_integral (modeSq_pos' (hF k hk)) hc).2, div_eq_mul_inv]
    have hgi : IntegrableOn ((Ioc (3:ℝ) π).indicator (fun _ => c0)) (Ioi 0) :=
      ((integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).integrableOn
    have hφ : IntegrableOn
        (fun t => Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))) (Ioi 0) :=
      (integrable_g hc.le).const_mul _
    have h2 : ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))
        ≤ ∫ t in Ioi (0:ℝ), (Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
            - (Ioc (3:ℝ) π).indicator (fun _ => c0) t) := by
      refine setIntegral_mono_on (integrable_finsetSum F hti) (hφ.sub hgi) measurableSet_Ioi
        fun t ht => ?_
      have ht0 : 0 < t := ht
      obtain ⟨h0, _, _⟩ := one_sub_exp_bounds hc.le ht0.le
      have e : Real.sqrt (π / t) ^ 3 = Real.sqrt π ^ 3 * t ^ (-(3/2) : ℝ) := by
        rw [Real.sqrt_div' π ht0.le, div_pow, div_eq_mul_inv]
        congr 1
        rw [Real.sqrt_eq_rpow t, ← Real.rpow_natCast (t ^ (1/2 : ℝ)) 3, ← Real.rpow_mul ht0.le,
          ← Real.rpow_neg ht0.le]
        norm_num
      have eR : Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
          = (1 - Real.exp (-(ν ^ 2 * t))) * Real.sqrt (π / t) ^ 3 := by rw [e]; ring
      rw [← Finset.mul_sum, eR]
      by_cases hm : t ∈ Ioc (3:ℝ) π
      · rw [Set.indicator_of_mem hm]
        have hFsum : ∑ k ∈ F, Real.exp (-(modeSq k * t)) ≤ Real.sqrt (π / t) ^ 3 - 1 / 2 := by
          have a := finite_theta hF ht0
          have b := theta_small hm.1.le
          have h1le : 1 ≤ Real.sqrt (π / t) ^ 3 := by
            refine one_le_pow₀ ?_
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt ((one_le_div ht0).2 hm.2)
          linarith
        have hct : c0 ≤ (1 - Real.exp (-(ν ^ 2 * t))) / 2 := by
          have : Real.exp (-(ν ^ 2 * t)) ≤ Real.exp (-(ν ^ 2 * 3)) :=
            Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hm.1.le hc.le))
          rw [hc0def]
          linarith
        refine (mul_le_mul_of_nonneg_left hFsum h0).trans ?_
        have e2 : (1 - Real.exp (-(ν ^ 2 * t))) * (Real.sqrt (π / t) ^ 3 - 1 / 2)
            = (1 - Real.exp (-(ν ^ 2 * t))) * Real.sqrt (π / t) ^ 3
              - (1 - Real.exp (-(ν ^ 2 * t))) / 2 := by ring
        rw [e2]
        exact sub_le_sub_left hct _
      · rw [Set.indicator_of_notMem hm, sub_zero]
        exact mul_le_mul_of_nonneg_left ((finite_theta hF ht0).trans (E37P19.theta_cube_le ht0)) h0
    have h3 : ∫ t in Ioi (0:ℝ), Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
        = 2 * π ^ 2 * ν := by
      rw [MeasureTheory.integral_const_mul, integral_g hc, Real.sqrt_sq hν.le]
      have h4 : Real.sqrt π ^ 4 = π ^ 2 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
      rw [show Real.sqrt π ^ 3 * (2 * Real.sqrt π * ν) = 2 * Real.sqrt π ^ 4 * ν by ring, h4]
    have h4 : ∫ t in Ioi (0:ℝ), (Ioc (3:ℝ) π).indicator (fun _ => c0) t = (π - 3) * c0 := by
      have hss : Ioi (0:ℝ) ∩ Ioc (3:ℝ) π = Ioc (3:ℝ) π := by
        ext x
        refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
        exact lt_trans (by norm_num : (0:ℝ) < 3) hx.1
      rw [setIntegral_indicator measurableSet_Ioc, hss, setIntegral_const,
        Real.volume_real_Ioc_of_le h3π.le, smul_eq_mul]
    rw [integral_sub hφ hgi, h3, h4] at h2
    rw [Finset.mul_sum, h1]
    exact h2
  have hpart : ∀ s : Finset Mode, ∑ k ∈ s, lamT ν k ≤ (2 * π ^ 2 * ν - (π - 3) * c0) / ν ^ 2 := by
    intro s
    have e : ∑ k ∈ s, lamT ν k = ∑ k ∈ s.filter (fun k => k ≠ 0), (modeSq k * (modeSq k + ν ^ 2))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold lamT
      by_cases hk : k = 0 <;> simp [hk]
    rw [e, le_div_iff₀ hc, mul_comm]
    exact hfin _ fun k hk => (Finset.mem_filter.1 hk).2
  exact Real.tsum_le_of_sum_le (lamT_nonneg ν) hpart

lemma ratio_large {ν : ℝ} (hν : 1 ≤ ν) : ν * Lam ν ≤ 2 * π ^ 2 - (665 / 10000) / ν := by
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have h := lattice_sum_reserve hν0
  have he : Real.exp (-(ν ^ 2 * 3)) ≤ 1 / 20 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
    have h20 : (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : (20 : ℝ) ≤ Real.exp (ν ^ 2 * 3) := by
      have h5 : (1:ℝ) ≤ ν ^ 2 := one_le_pow₀ hν
      have : Real.exp 3 ≤ Real.exp (ν ^ 2 * 3) := Real.exp_le_exp.2 (by linarith)
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hπ : (314 / 100 : ℝ) < π := by
    have := Real.pi_gt_d2
    linarith
  have hδ : (665 / 10000 : ℝ) ≤ (π - 3) * ((1 - Real.exp (-(ν ^ 2 * 3))) / 2) := by
    have h1 : (14 / 100 : ℝ) ≤ π - 3 := by linarith
    have h2 : (19 / 40 : ℝ) ≤ (1 - Real.exp (-(ν ^ 2 * 3))) / 2 := by linarith
    refine le_trans (by norm_num) (mul_le_mul h1 h2 (by norm_num) (by linarith))
  have h' := mul_le_mul_of_nonneg_left h hν0.le
  have e : ν * ((2 * π ^ 2 * ν - (π - 3) * ((1 - Real.exp (-(ν ^ 2 * 3))) / 2)) / ν ^ 2)
      = 2 * π ^ 2 - ((π - 3) * ((1 - Real.exp (-(ν ^ 2 * 3))) / 2)) / ν := by
    have := hν0.ne'
    field_simp
  rw [e] at h'
  have hd := div_le_div_of_nonneg_right hδ hν0.le
  unfold Lam
  linarith

theorem ratio_reserve {Λ ν : ℝ} (hΛ : 1 ≤ Λ) (h0 : 0 ≤ ν) (hνΛ : ν ≤ Λ) :
    ν * Lam ν ≤ 2 * π ^ 2 * (1 - 1 / (300 * Λ)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hπu : π < 315 / 100 := by
    have := Real.pi_lt_d2
    linarith
  have hπ2 : 2 * π ^ 2 / 300 ≤ 665 / 10000 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le hπu.le 2
    have e : (315 / 100 : ℝ) ^ 2 = 99225 / 10000 := by norm_num
    rw [e] at h
    linarith
  have target : 2 * π ^ 2 * (1 - 1 / (300 * Λ)) = 2 * π ^ 2 - (2 * π ^ 2 / 300) / Λ := by
    have := hΛ0.ne'
    field_simp
  rw [target]
  have large : ∀ μ : ℝ, 1 ≤ μ → μ ≤ Λ → μ * Lam μ ≤ 2 * π ^ 2 - (2 * π ^ 2 / 300) / Λ := by
    intro μ hμ hμΛ
    have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
    have h := ratio_large hμ
    have h1 : (2 * π ^ 2 / 300) / Λ ≤ (665 / 10000) / μ :=
      (div_le_div_of_nonneg_right hπ2 hΛ0.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hμ0 hμΛ)
    linarith
  rcases le_total 1 ν with h1 | h1
  · exact large ν h1 hνΛ
  refine le_trans ?_ (large 1 le_rfl hΛ)
  rw [one_mul]
  rcases eq_or_lt_of_le h0 with hz | hp
  · rw [← hz, zero_mul]
    exact tsum_nonneg (lamT_nonneg 1)
  have s1 := (lattice_sum_bound (ν := ν) hp).1
  have s2 := (lattice_sum_bound (ν := 1) one_pos).1
  unfold Lam
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (s1.mul_left ν) s2
  unfold lamT
  by_cases hk : k = 0
  · simp [hk]
  rw [if_neg hk, if_neg hk]
  have hm := one_le_modeSq' hk
  have hm0 : 0 < modeSq k := lt_of_lt_of_le one_pos hm
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (mul_pos hm0 (by positivity)) (mul_pos hm0 (by positivity))]
  have key : 0 ≤ (1 - ν) * (modeSq k - ν) := mul_nonneg (by linarith) (by linarith)
  have := mul_nonneg hm0.le key
  nlinarith

lemma ratio_meanzero {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0)
    (hGp : 0 < gradSq f) (hep : 0 < ∑' k, modeE f k) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ν ^ 2 * (4 * π ^ 2 * gradSq f) = lapSq f ∧
      9 * π ^ 2 * ((∑' k, modeE f k) * stretching f) ^ 4 ≤
        (ν * Lam ν / (2 * π ^ 2)) ^ 2 * ((∑' k, modeE f k) * gradSq f) *
          (((∑' k, modeE f k) * lapSq f) * gradSq f ^ 2 *
            ((∑' k, modeE f k) * lapSq f - gradSq f ^ 2) ^ 2) := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  obtain ⟨-, hGH⟩ := field_balanced h3 hd hr h0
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
  have hgap : 4 * π ^ 2 * gradSq f ≤ lapSq f := by
    have h1 : HasSum (fun j => waveSq j * modeE f j) (gradSq f) := (gradSum_summable h2).hasSum
    have h2' : HasSum (fun j => waveSq j ^ 2 * modeE f j) (lapSq f) := (lap_split h2).summable.hasSum
    refine hasSum_le (fun k => ?_) (h1.mul_left (4 * π ^ 2)) h2'
    by_cases hk : k = 0
    · subst hk
      have : modeE f 0 = 0 := by simp [modeE, h0]
      rw [this]
      simp
    · have hw : 4 * π ^ 2 ≤ waveSq k := by
        rw [waveSq_eq']
        nlinarith [one_le_modeSq' hk, Real.pi_pos]
      have hm' := mul_nonneg (waveSq_nn k) (modeE_nn f k)
      nlinarith [mul_le_mul_of_nonneg_right hw hm']
  have hHp : 0 < lapSq f := lt_of_lt_of_le (mul_pos (by positivity) hGp) hgap
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (gradSq f) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (lapSq f) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.2 hGp
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hHp
  have eG : gradSq f = x ^ 2 := by rw [hx, Real.sq_sqrt hGp.le]
  have eH : lapSq f = y ^ 2 := by rw [hy, Real.sq_sqrt hHp.le]
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = y / (2 * π * x) := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνdef]; exact div_pos hy0 (by positivity)
  refine ⟨ν, hν.le, ?_, ?_⟩
  · rw [hνdef, eG, eH]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ∑' k, modeE f k := ⟨_, rfl⟩
  rw [← he] at hGH hep ⊢
  have key := E37P16.spread_G (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
    (w := waveSq) (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k)
    (fun k => by simpa using E37P16.transfer_sq_le f k) hn hm hlm hllm htt hlt hz (he ▸ hep)
  rw [hS, hH, hG, ← he] at key
  have hNN : ∑' k, modeE (nonlin f) k = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := rfl
  have hbal := nonlin_sq_Lam hν h2 h0 hd
  rw [← hNN] at hbal
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, modeE (nonlin f) k := ⟨_, rfl⟩
  rw [← hN] at key hbal
  have hN0 : 0 ≤ N := by rw [hN]; exact tsum_nonneg fun k => modeE_nn _ k
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ν * Lam ν / (2 * π ^ 2) := ⟨_, rfl⟩
  rw [← hL]
  have eN : (2 / 3) * Lam ν * Am ν f * gradSq f = L * (x ^ 3 * y) / (3 * π) := by
    unfold Am
    rw [hL, hνdef, eG, eH]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hxne := hx0.ne'
    field_simp
    ring
  rw [eN] at hbal
  have hkey : e * stretching f ^ 2 ≤ N * (e * lapSq f - gradSq f ^ 2) := by
    have h := mul_le_mul_of_nonneg_left key hep.le
    have e1 : e * (N * (lapSq f - gradSq f ^ 2 / e)) = N * (e * lapSq f - gradSq f ^ 2) := by
      have hne : e ≠ 0 := hep.ne'
      field_simp
    rwa [e1] at h
  have hsq : (e * stretching f ^ 2) ^ 2 ≤ (N * (e * lapSq f - gradSq f ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hep.le (sq_nonneg _)) hkey 2
  have h9 : 9 * π ^ 2 * N ^ 2 ≤ L ^ 2 * (gradSq f ^ 3 * lapSq f) := by
    have h1 : 3 * π * N ≤ L * (x ^ 3 * y) := by
      rw [le_div_iff₀ (by positivity)] at hbal
      linarith
    have h2'' := pow_le_pow_left₀ (mul_nonneg (by positivity) hN0) h1 2
    rw [eG, eH]
    calc 9 * π ^ 2 * N ^ 2 = (3 * π * N) ^ 2 := by ring
      _ ≤ (L * (x ^ 3 * y)) ^ 2 := h2''
      _ = L ^ 2 * ((x ^ 2) ^ 3 * y ^ 2) := by ring
  calc 9 * π ^ 2 * (e * stretching f) ^ 4 = e ^ 2 * (9 * π ^ 2 * (e * stretching f ^ 2) ^ 2) := by ring
    _ ≤ e ^ 2 * (9 * π ^ 2 * (N * (e * lapSq f - gradSq f ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)
    _ = e ^ 2 * ((9 * π ^ 2 * N ^ 2) * (e * lapSq f - gradSq f ^ 2) ^ 2) := by ring
    _ ≤ e ^ 2 * ((L ^ 2 * (gradSq f ^ 3 * lapSq f)) * (e * lapSq f - gradSq f ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (sq_nonneg _)) (sq_nonneg _)
    _ = L ^ 2 * (e * gradSq f) *
          ((e * lapSq f) * gradSq f ^ 2 * (e * lapSq f - gradSq f ^ 2) ^ 2) := by ring

lemma reserve_algebra {e S H G L μ : ℝ} (he : 0 ≤ e) (hH : 0 ≤ H) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hμ0 : 0 < μ) (hμs : μ ≤ 1 / 600) (hP : e * G ≤ (1 + μ / 4) * (144 * π ^ 2))
    (hsmall : e * H < 31 * G ^ 2 → L ≤ 1 - 2 * μ)
    (hmain : 9 * π ^ 2 * (e * S) ^ 4 ≤ L ^ 2 * (e * G) * ((e * H) * G ^ 2 * (e * H - G ^ 2) ^ 2)) :
    e * S ≤ (1 - μ / 4) * (e * H + G ^ 2) := by
  have hX0' : 0 ≤ e * H := mul_nonneg he hH
  have hY0' : 0 ≤ G ^ 2 := sq_nonneg _
  generalize e * H = X at hX0' hsmall hmain ⊢
  generalize G ^ 2 = Y at hY0' hsmall hmain ⊢
  generalize e * S = W at hmain ⊢
  generalize e * G = P at hmain hP
  have hZ0 : 0 ≤ X * Y * (X - Y) ^ 2 := mul_nonneg (mul_nonneg hX0' hY0') (sq_nonneg _)
  have hS4 : W ^ 4 ≤ L ^ 2 * (1 + μ / 4) * (16 * (X * Y * (X - Y) ^ 2)) := by
    have h := hmain.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (sq_nonneg L)) hZ0)
    have e1 : L ^ 2 * ((1 + μ / 4) * (144 * π ^ 2)) * (X * Y * (X - Y) ^ 2)
        = 9 * π ^ 2 * (L ^ 2 * (1 + μ / 4) * (16 * (X * Y * (X - Y) ^ 2))) := by ring
    rw [e1] at h
    have hpos : (0:ℝ) < 9 * π ^ 2 := by positivity
    exact le_of_mul_le_mul_left h hpos
  have hQ4 : 0 ≤ (X + Y) ^ 4 := pow_nonneg (add_nonneg hX0' hY0') 4
  have hfin : W ^ 4 ≤ (1 - μ) * (X + Y) ^ 4 := by
    rcases le_or_gt (31 * Y) X with hbig | hlt
    · have hZ : 16 * (X * Y * (X - Y) ^ 2) ≤ (X + Y) ^ 4 / 2 := by
        have h1 : (X - Y) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [mul_nonneg hX0' hY0']
        have h2 : X * (X - Y) ^ 2 ≤ (X + Y) * (X + Y) ^ 2 :=
          mul_le_mul (by linarith) h1 (sq_nonneg _) (add_nonneg hX0' hY0')
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 16 * Y by linarith)
        have h4 : 16 * Y ≤ (X + Y) / 2 := by linarith
        have h5 := mul_le_mul_of_nonneg_right h4
          (show (0:ℝ) ≤ (X + Y) ^ 3 from pow_nonneg (add_nonneg hX0' hY0') 3)
        calc 16 * (X * Y * (X - Y) ^ 2) = 16 * Y * (X * (X - Y) ^ 2) := by ring
          _ ≤ 16 * Y * ((X + Y) * (X + Y) ^ 2) := h3
          _ = 16 * Y * (X + Y) ^ 3 := by ring
          _ ≤ (X + Y) / 2 * (X + Y) ^ 3 := h5
          _ = (X + Y) ^ 4 / 2 := by ring
      have hL2 : L ^ 2 ≤ 1 := pow_le_one₀ hL0 hL1
      refine hS4.trans ?_
      have h1 : L ^ 2 * (1 + μ / 4) ≤ 1 + μ / 4 := by
        have := mul_le_mul_of_nonneg_right hL2 (show (0:ℝ) ≤ 1 + μ / 4 by linarith)
        linarith
      refine (mul_le_mul h1 hZ (mul_nonneg (by norm_num) hZ0) (by linarith)).trans ?_
      have h2 : (1 + μ / 4) / 2 ≤ 1 - μ := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hQ4
      linarith
    · have hL2m := hsmall hlt
      have h12 : 0 ≤ 1 - 2 * μ := by linarith
      have hL2 : L ^ 2 ≤ (1 - 2 * μ) ^ 2 := pow_le_pow_left₀ hL0 hL2m 2
      have hcert : 16 * (X * Y * (X - Y) ^ 2) ≤ (X + Y) ^ 4 := by
        have h : (X + Y) ^ 4 - 16 * (X * Y * (X - Y) ^ 2) = (X ^ 2 - 6 * X * Y + Y ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg (X ^ 2 - 6 * X * Y + Y ^ 2)]
      refine hS4.trans ?_
      have h1 : L ^ 2 * (1 + μ / 4) ≤ 1 - μ := by
        refine (mul_le_mul_of_nonneg_right hL2 (show (0:ℝ) ≤ 1 + μ / 4 by linarith)).trans ?_
        have h2 : 0 ≤ μ * (11 / 4 - 3 * μ - μ ^ 2) := by
          refine mul_nonneg hμ0.le ?_
          have h3 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le (by linarith)
          linarith
        have e1 : (1 - 2 * μ) ^ 2 * (1 + μ / 4) = 1 - μ - μ * (11 / 4 - 3 * μ - μ ^ 2) := by ring
        rw [e1]
        linarith
      exact mul_le_mul h1 hcert (mul_nonneg (by norm_num) hZ0) (by linarith)
  have hb : (1 - μ) ≤ (1 - μ / 4) ^ 4 := by
    have h := one_add_mul_le_pow (a := -(μ / 4)) (by linarith) 4
    have e1 : (1:ℝ) + (4:ℕ) * -(μ / 4) = 1 - μ := by push_cast; ring
    rw [e1, ← sub_eq_add_neg] at h
    exact h
  have h4 : W ^ 4 ≤ ((1 - μ / 4) * (X + Y)) ^ 4 := by
    rw [mul_pow (1 - μ / 4)]
    exact hfin.trans (mul_le_mul_of_nonneg_right hb hQ4)
  by_contra hcon
  have hlt := not_le.1 hcon
  have h0' : 0 ≤ (1 - μ / 4) * (X + Y) := mul_nonneg (by linarith) (add_nonneg hX0' hY0')
  have := pow_lt_pow_left₀ hlt h0' (by norm_num : (4 : ℕ) ≠ 0)
  linarith

def Lm (B : ℝ) : ℝ := 1 + B / 14

def eps (B : ℝ) : ℝ := 1 / (9600 * Lm B)

lemma Lm_ge {B : ℝ} (hB : 0 < B) : 1 ≤ Lm B := by unfold Lm; linarith

lemma eps_pos {B : ℝ} (hB : 0 < B) : 0 < eps B := by
  have := lt_of_lt_of_le one_pos (Lm_ge hB)
  unfold eps
  positivity

lemma eps_small {B : ℝ} (hB : 0 < B) : eps B ≤ 1 / 9600 := by
  unfold eps
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [Lm_ge hB])

lemma ratio_le_one {ν : ℝ} (hν : 0 ≤ ν) : ν * Lam ν / (2 * π ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  rcases eq_or_lt_of_le hν with h | h
  · rw [← h, zero_mul]; positivity
  have hb := (lattice_sum_bound (ν := ν) h).2
  have h2 := mul_le_mul_of_nonneg_left hb h.le
  have e : ν * (2 * π ^ 2 / ν) = 2 * π ^ 2 := by
    have := h.ne'
    field_simp
  rw [e] at h2
  exact h2

lemma nu_range {B e G H ν : ℝ} (hB : 0 < B) (hG0 : 0 ≤ G) (hGB : G ≤ 2 * B)
    (hlo : 72 * π ^ 2 ≤ e * G) (hν0 : 0 ≤ ν) (hν2 : ν ^ 2 * (4 * π ^ 2 * G) = H)
    (hsmall : e * H < 31 * G ^ 2) : ν ≤ Lm B := by
  have h2 : ν ^ 2 * (4 * π ^ 2 * (e * G)) ≤ 31 * (2 * B) ^ 2 := by
    have e1 : ν ^ 2 * (4 * π ^ 2 * (e * G)) = e * H := by
      rw [← hν2]; ring
    rw [e1]
    have h3 := pow_le_pow_left₀ hG0 hGB 2
    linarith
  have h4 : ν ^ 2 * (4 * π ^ 2 * (72 * π ^ 2)) ≤ 124 * B ^ 2 := by
    have hc : (0:ℝ) ≤ 4 * π ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hc) (sq_nonneg ν)
    linarith
  have hπ : (314 / 100 : ℝ) ≤ π := by
    have := Real.pi_gt_d2
    linarith
  have hπ4 : (97 : ℝ) ≤ π ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 314 / 100) hπ 4
    exact le_trans (by norm_num) h
  have h6 : ν ^ 2 * 27936 ≤ 124 * B ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ν)) h4
    have e1 : 4 * π ^ 2 * (72 * π ^ 2) = 288 * π ^ 4 := by ring
    rw [e1]
    linarith
  have h7 : ν ^ 2 ≤ (B / 14) ^ 2 := by
    have e1 : (B / 14) ^ 2 = B ^ 2 / 196 := by ring
    rw [e1]
    linarith [sq_nonneg B]
  have h8 : ν ≤ B / 14 :=
    (pow_le_pow_iff_left₀ hν0 (div_nonneg hB.le (by norm_num)) two_ne_zero).1 h7
  unfold Lm
  linarith

theorem production_reserve {B : ℝ} (hB : 0 < B) {f : Field} (h3 : InHs 3 f) (hd : DivFree f)
    (hr : IsRealField f) (hlo : 72 * π ^ 2 ≤ eng f * gradSq f)
    (hhi : eng f * gradSq f ≤ (1 + 2 * eps B) * (144 * π ^ 2)) (hGB : gradSq f ≤ 2 * B) :
    eng f * stretching f ≤ (1 - 4 * eps B) * (eng f * lapSq f + gradSq f ^ 2) := by
  have hpi : (0:ℝ) < 72 * π ^ 2 := by positivity
  have hP0 : 0 < eng f * gradSq f := lt_of_lt_of_le hpi hlo
  have hGp : 0 < gradSq f := by
    rcases eq_or_lt_of_le (gradSq_nn f) with h | h
    · rw [← h, mul_zero] at hP0; exact absurd hP0 (lt_irrefl _)
    · exact h
  have he0 := eng_nonneg f
  have hH0 := lapSq_nn f
  have hep : 0 < eng f := by
    rcases eq_or_lt_of_le he0 with h | h
    · rw [← h, zero_mul] at hP0; exact absurd hP0 (lt_irrefl _)
    · exact h
  have hGn : 0 < gradSq (noMean f) := by rw [gradSq_noMean]; exact hGp
  have hm := ratio_meanzero (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
    hGn hep
  have heng : (∑' k, modeE (noMean f) k) = eng f := rfl
  rw [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean, heng] at hm
  obtain ⟨ν, hν0, hν2, hmain⟩ := hm
  generalize eng f = e at hmain hlo hhi he0 ⊢
  generalize stretching f = S at hmain ⊢
  generalize lapSq f = H at hmain hν2 hH0 ⊢
  generalize gradSq f = G at hmain hν2 hlo hhi hGB hGp ⊢
  have hε := eps_pos hB
  have hεs := eps_small hB
  have hΛ := Lm_ge hB
  have hΛ0 : 0 < Lm B := lt_of_lt_of_le one_pos hΛ
  have h1μ : (1 - 4 * eps B) = 1 - (16 * eps B) / 4 := by ring
  rw [h1μ]
  have hM : (0:ℝ) ≤ 144 * π ^ 2 := by positivity
  have hhi' : e * G ≤ (1 + (16 * eps B) / 4) * (144 * π ^ 2) :=
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hM)
  have hLam0 : 0 ≤ Lam ν := tsum_nonneg (lamT_nonneg ν)
  have h2pi : (0:ℝ) ≤ 2 * π ^ 2 := by positivity
  refine reserve_algebra (L := ν * Lam ν / (2 * π ^ 2)) he0 hH0
    (div_nonneg (mul_nonneg hν0 hLam0) h2pi) (ratio_le_one hν0) (by linarith) (by linarith)
    hhi' (fun hsmall => ?_) hmain
  have hνΛ := nu_range hB hGp.le hGB hlo hν0 hν2 hsmall
  have hR := ratio_reserve hΛ hν0 hνΛ
  have e1 : 1 - 2 * (16 * eps B) = 1 - 1 / (300 * Lm B) := by
    unfold eps
    have := hΛ0.ne'
    field_simp
    ring
  have h2pi' : (0:ℝ) < 2 * π ^ 2 := by positivity
  rw [e1, div_le_iff₀ h2pi']
  linarith

def thB (B : ℝ) : ℝ := Real.sqrt (Real.sqrt (1 - eps B))

def Cbig (B : ℝ) : ℝ :=
  2 * B * Real.exp (3 * (thB B ^ 4 * (144 * π ^ 2)) / (512 * π ^ 2 * (1 - thB B)))

lemma thB4 {B : ℝ} (hB : 0 < B) : thB B ^ 4 = 1 - eps B := by
  have h := eps_small hB
  unfold thB
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith)]

lemma thB_lt {B : ℝ} (hB : 0 < B) : thB B < 1 := by
  have h := eps_pos hB
  have h1 : thB B ^ 4 < 1 ^ 4 := by rw [thB4 hB, one_pow]; linarith
  exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) zero_le_one (by norm_num : (4:ℕ) ≠ 0)).1 h1

lemma two_B_le_Cbig {B : ℝ} (hB : 0 < B) : 2 * B ≤ Cbig B := by
  have h1 : 0 < 1 - thB B := sub_pos.2 (thB_lt hB)
  have h2 : 1 ≤ Real.exp (3 * (thB B ^ 4 * (144 * π ^ 2)) / (512 * π ^ 2 * (1 - thB B))) := by
    refine Real.one_le_exp (div_nonneg ?_ ?_)
    · have : 0 ≤ thB B ^ 4 := pow_nonneg (Real.sqrt_nonneg _) 4
      positivity
    · exact mul_nonneg (by positivity) h1.le
  unfold Cbig
  have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 * B by linarith)
  linarith

theorem enlarged_bound {B : ℝ} (hB : 0 < B) (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u)
    (hd : DivFree u₀) (hr : IsRealField u₀) (hT : 0 ≤ T) (h0 : gradSq u₀ ≤ B)
    (hP : eng u₀ * gradSq u₀ ≤ (1 + eps B) * (144 * π ^ 2)) :
    ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ Cbig B := by
  intro t ht
  have hε := eps_pos hB
  have hεs := eps_small hB
  have hM : (0:ℝ) < 144 * π ^ 2 := by positivity
  have h4 := thB4 hB
  have hgc := gradSq_cont hu
  have hPc : ContinuousOn (fun r => eng (u r) * gradSq (u r)) (Icc 0 T) :=
    (eng_cont hu hd hr hT).mul hgc
  obtain ⟨V, hV⟩ : ∃ V : Set ℝ, V = Icc 0 t ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹'
      Iic (thB B ^ 4 * (144 * π ^ 2)) := ⟨_, rfl⟩
  have hVc : IsClosed V := by
    rw [hV]
    exact (hPc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hVb : BddBelow V := ⟨0, fun r hr' => by rw [hV] at hr'; exact hr'.1.1⟩
  obtain ⟨s, hsI, hbefore, hcase⟩ : ∃ s ∈ Icc (0:ℝ) t,
      (∀ r ∈ Ico (0:ℝ) s, thB B ^ 4 * (144 * π ^ 2) < eng (u r) * gradSq (u r)) ∧
      (s = t ∨ eng (u s) * gradSq (u s) ≤ thB B ^ 4 * (144 * π ^ 2)) := by
    by_cases hne : V.Nonempty
    · have hmem := hVc.csInf_mem hne hVb
      have hm : sInf V ∈ Icc (0:ℝ) t ∧
          eng (u (sInf V)) * gradSq (u (sInf V)) ≤ thB B ^ 4 * (144 * π ^ 2) := by
        have h := hmem
        conv at h => arg 1; rw [hV]
        exact h
      refine ⟨sInf V, hm.1, fun r hr' => ?_, Or.inr hm.2⟩
      by_contra hcon
      have hrV : r ∈ V := by
        rw [hV]
        exact ⟨⟨hr'.1, hr'.2.le.trans hm.1.2⟩, not_lt.1 hcon⟩
      exact absurd (csInf_le hVb hrV) (not_le.2 hr'.2)
    · refine ⟨t, ⟨ht.1, le_rfl⟩, fun r hr' => ?_, Or.inl rfl⟩
      by_contra hcon
      exact hne ⟨r, by rw [hV]; exact ⟨⟨hr'.1, hr'.2.le⟩, not_lt.1 hcon⟩⟩
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hsI.1, hsI.2.trans ht.2⟩
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have hGs : gradSq (u s) ≤ 2 * B := by
    obtain ⟨U, hU⟩ : ∃ U : Set ℝ, U = (Icc 0 s ∩ (fun r => gradSq (u r)) ⁻¹' Ici (2 * B)) ∪
        (Icc 0 s ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹' Ici ((1 + 2 * eps B) * (144 * π ^ 2))) :=
      ⟨_, rfl⟩
    have hUc : IsClosed U := by
      rw [hU]
      exact ((hgc.mono (Icc_subset_Icc le_rfl hsT.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici).union ((hPc.mono (Icc_subset_Icc le_rfl hsT.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
    have hUsub : ∀ r ∈ U, r ∈ Icc (0:ℝ) s := fun r hr' => by
      rw [hU] at hr'
      rcases hr' with h | h
      · exact h.1
      · exact h.1
    have hUe : U = ∅ := by
      by_contra hne
      have hne' : U.Nonempty := Set.nonempty_iff_ne_empty.2 hne
      have hUb : BddBelow U := ⟨0, fun r hr' => (hUsub r hr').1⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = sInf U := ⟨_, rfl⟩
      have hwU : w ∈ U := hw ▸ hUc.csInf_mem hne' hUb
      have hws : w ∈ Icc (0:ℝ) s := hUsub w hwU
      have hwT : w ∈ Icc (0:ℝ) T := ⟨hws.1, hws.2.trans hsT.2⟩
      have hP0lt : eng (u 0) * gradSq (u 0) < (1 + 2 * eps B) * (144 * π ^ 2) := by
        rw [hu.initial]
        exact lt_of_le_of_lt hP (mul_lt_mul_of_pos_right (by linarith) hM)
      have hw0 : 0 < w := by
        rcases eq_or_lt_of_le hws.1 with h | h
        · exfalso
          rw [hU] at hwU
          rcases hwU with hh | hh
          · have h2 : 2 * B ≤ gradSq (u w) := hh.2
            rw [← h, hu.initial] at h2
            linarith
          · have h2 : (1 + 2 * eps B) * (144 * π ^ 2) ≤ eng (u w) * gradSq (u w) := hh.2
            rw [← h] at h2
            linarith
        · exact h
      have hlt : ∀ r ∈ Ico (0:ℝ) w, gradSq (u r) < 2 * B ∧
          eng (u r) * gradSq (u r) < (1 + 2 * eps B) * (144 * π ^ 2) := by
        intro r hr'
        have hrs : r ∈ Icc (0:ℝ) s := ⟨hr'.1, hr'.2.le.trans hws.2⟩
        have hrU : r ∉ U := fun h => by
          have := csInf_le hUb h
          rw [← hw] at this
          exact absurd this (not_le.2 hr'.2)
        refine ⟨lt_of_not_ge fun h => hrU ?_, lt_of_not_ge fun h => hrU ?_⟩
        · rw [hU]; exact Or.inl ⟨hrs, h⟩
        · rw [hU]; exact Or.inr ⟨hrs, h⟩
      have hwsub : Icc (0:ℝ) w ⊆ Icc 0 T := Icc_subset_Icc le_rfl hwT.2
      have hclos : closure (Ico (0:ℝ) w) = Icc 0 w := closure_Ico hw0.ne
      have hGw : ∀ r ∈ Icc (0:ℝ) w, gradSq (u r) ≤ 2 * B := by
        have hC : IsClosed (Icc (0:ℝ) w ∩ (fun r => gradSq (u r)) ⁻¹' Iic (2 * B)) :=
          (hgc.mono hwsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hsub : Ico (0:ℝ) w ⊆ Icc (0:ℝ) w ∩ (fun r => gradSq (u r)) ⁻¹' Iic (2 * B) :=
          fun r hr' => ⟨⟨hr'.1, hr'.2.le⟩, (hlt r hr').1.le⟩
        have h := closure_minimal hsub hC
        rw [hclos] at h
        exact fun r hr' => (h hr').2
      have hPw : ∀ r ∈ Icc (0:ℝ) w, eng (u r) * gradSq (u r) ≤ (1 + 2 * eps B) * (144 * π ^ 2) := by
        have hC : IsClosed (Icc (0:ℝ) w ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹'
            Iic ((1 + 2 * eps B) * (144 * π ^ 2))) :=
          (hPc.mono hwsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hsub : Ico (0:ℝ) w ⊆ Icc (0:ℝ) w ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹'
            Iic ((1 + 2 * eps B) * (144 * π ^ 2)) :=
          fun r hr' => ⟨⟨hr'.1, hr'.2.le⟩, (hlt r hr').2.le⟩
        have h := closure_minimal hsub hC
        rw [hclos] at h
        exact fun r hr' => (h hr').2
      have hPlo : ∀ r ∈ Icc (0:ℝ) w, thB B ^ 4 * (144 * π ^ 2) ≤ eng (u r) * gradSq (u r) := by
        have hC : IsClosed (Icc (0:ℝ) w ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹'
            Ici (thB B ^ 4 * (144 * π ^ 2))) :=
          (hPc.mono hwsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hsub : Ico (0:ℝ) w ⊆ Icc (0:ℝ) w ∩ (fun r => eng (u r) * gradSq (u r)) ⁻¹'
            Ici (thB B ^ 4 * (144 * π ^ 2)) :=
          fun r hr' => ⟨⟨hr'.1, hr'.2.le⟩, (hbefore r ⟨hr'.1, lt_of_lt_of_le hr'.2 hws.2⟩).le⟩
        have h := closure_minimal hsub hC
        rw [hclos] at h
        exact fun r hr' => (h hr').2
      have hhalf : ∀ r ∈ Icc (0:ℝ) w, 72 * π ^ 2 ≤ eng (u r) * gradSq (u r) := by
        intro r hr'
        refine le_trans ?_ (hPlo r hr')
        have h1 : (1:ℝ) / 2 ≤ thB B ^ 4 := by rw [h4]; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hM.le
        linarith
      have hres : ∀ r ∈ Icc (0:ℝ) w, eng (u r) * stretching (u r)
            ≤ (1 - 4 * eps B) * (eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) ∧
          gradSq (u r) ^ 2 ≤ eng (u r) * lapSq (u r) := by
        intro r hr'
        obtain ⟨c1, c2, c3⟩ := field_facts hs hu hd hr (hwsub hr')
        exact ⟨production_reserve hB c1 c2 c3 (hhalf r hr') (hPw r hr') (hGw r hr'),
          (field_any_mean c1 c2 c3).2⟩
      have hsubI : Set.uIcc (0:ℝ) w ⊆ Set.uIcc 0 T :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hwT)
      have hg2 : IntervalIntegrable (fun r => gradSq (u r) ^ 2) volume 0 w :=
        ((hgc.pow 2).intervalIntegrable_of_Icc hT).mono_set hsubI
      have hPinc := product_increment hu hd hr hT h0m hwT hws.1
      have hPmono : (∫ r in (0:ℝ)..w, (eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2))
          ≤ ∫ r in (0:ℝ)..w, -(8 * eps B) * gradSq (u r) ^ 2 := by
        refine intervalIntegral.integral_mono_on hws.1 ((prod_int hu hd hr hT).mono_set hsubI)
          (hg2.const_mul _) (fun r hr' => ?_)
        obtain ⟨a1, a2⟩ := hres r hr'
        have e : eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2
            = eng (u r) * stretching (u r) - (eng (u r) * lapSq (u r) + gradSq (u r) ^ 2) := by ring
        rw [e]
        have h5 := mul_le_mul_of_nonneg_left
          (show 2 * gradSq (u r) ^ 2 ≤ eng (u r) * lapSq (u r) + gradSq (u r) ^ 2 by linarith)
          (show (0:ℝ) ≤ 4 * eps B by linarith)
        linarith
      rw [intervalIntegral.integral_const_mul] at hPmono
      have hI0 : 0 ≤ ∫ r in (0:ℝ)..w, gradSq (u r) ^ 2 :=
        intervalIntegral.integral_nonneg hws.1 fun r _ => sq_nonneg _
      have hPend : eng (u w) * gradSq (u w) + 16 * eps B * ∫ r in (0:ℝ)..w, gradSq (u r) ^ 2
          ≤ eng u₀ * gradSq u₀ := by
        rw [hu.initial] at hPinc
        linarith
      have hI : (∫ r in (0:ℝ)..w, gradSq (u r) ^ 2) ≤ (144 * π ^ 2) / 8 := by
        have h5 := hPlo w ⟨hws.1, le_rfl⟩
        rw [h4] at h5
        have h6 : 16 * eps B * ∫ r in (0:ℝ)..w, gradSq (u r) ^ 2 ≤ 16 * eps B * ((144 * π ^ 2) / 8) := by
          have e : 16 * eps B * ((144 * π ^ 2) / 8) = 2 * eps B * (144 * π ^ 2) := by ring
          rw [e]
          linarith
        exact le_of_mul_le_mul_left h6 (by linarith)
      have hac : ContinuousOn (fun r => 4 / (144 * π ^ 2) * gradSq (u r) ^ 2) (Icc 0 w) :=
        continuousOn_const.mul ((hgc.mono hwsub).pow 2)
      have hint : ∀ r ∈ Icc (0:ℝ) w, gradSq (u r) ≤ gradSq u₀ +
          ∫ q in (0:ℝ)..r, (4 / (144 * π ^ 2) * gradSq (u q) ^ 2) * gradSq (u q) := by
        intro r hr'
        have h := E37P11.gradSq_increment hu hd hr le_rfl hr'.1 (hwsub hr').2
        rw [hu.initial] at h
        have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 T :=
          Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hT]; exact hwsub hr')
        have hDi := (E37P11.D_intervalIntegrable hu hd hr hT).mono_set hsub
        have hri : IntervalIntegrable
            (fun q => (4 / (144 * π ^ 2) * gradSq (u q) ^ 2) * gradSq (u q)) volume 0 r :=
          (((continuousOn_const.mul (hgc.pow 2)).mul hgc).intervalIntegrable_of_Icc hT).mono_set hsub
        have hmono : (∫ q in (0:ℝ)..r, 2 * (stretching (u q) - lapSq (u q)))
            ≤ ∫ q in (0:ℝ)..r, (4 / (144 * π ^ 2) * gradSq (u q) ^ 2) * gradSq (u q) := by
          refine intervalIntegral.integral_mono_on hr'.1 (hDi.const_mul 2) hri (fun q hq => ?_)
          have hqw : q ∈ Icc (0:ℝ) w := ⟨hq.1, hq.2.trans hr'.2⟩
          obtain ⟨a1, a2⟩ := hres q hqw
          have hlo := hhalf q hqw
          have hG := gradSq_nn (u q)
          have he : 0 < eng (u q) := by
            rcases eq_or_lt_of_le (eng_nonneg (u q)) with h | h
            · rw [← h, zero_mul] at hlo
              have : (0:ℝ) < 72 * π ^ 2 := by positivity
              linarith
            · exact h
          have hQ0 : 0 ≤ eng (u q) * lapSq (u q) + gradSq (u q) ^ 2 :=
            add_nonneg (mul_nonneg he.le (lapSq_nn _)) (sq_nonneg _)
          have h7 : eng (u q) * (stretching (u q) - lapSq (u q)) ≤ gradSq (u q) ^ 2 := by
            have h8 : 0 ≤ 4 * eps B * (eng (u q) * lapSq (u q) + gradSq (u q) ^ 2) :=
              mul_nonneg (by linarith) hQ0
            linarith
          have h9 : gradSq (u q) ^ 2 * (144 * π ^ 2)
              ≤ eng (u q) * (2 * gradSq (u q) ^ 3) := by
            have h10 := mul_le_mul_of_nonneg_left hlo (show (0:ℝ) ≤ 2 * gradSq (u q) ^ 2 by positivity)
            linarith
          have h11 : stretching (u q) - lapSq (u q) ≤ 2 * gradSq (u q) ^ 3 / (144 * π ^ 2) := by
            rw [le_div_iff₀ hM]
            refine le_of_mul_le_mul_left ?_ he
            have h12 := mul_le_mul_of_nonneg_right h7 hM.le
            linarith
          have e : (4 / (144 * π ^ 2) * gradSq (u q) ^ 2) * gradSq (u q)
              = 2 * (2 * gradSq (u q) ^ 3 / (144 * π ^ 2)) := by
            have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
            field_simp
            ring
          rw [e]
          linarith
        rw [intervalIntegral.integral_const_mul] at hmono
        linarith
      have hgr := gronwall_var (g := fun r => gradSq (u r))
        (a := fun r => 4 / (144 * π ^ 2) * gradSq (u r) ^ 2) hws.1 (hgc.mono hwsub) hac
        (fun r _ => by positivity) hint w ⟨hws.1, le_rfl⟩
      have hexp : (∫ r in (0:ℝ)..w, 4 / (144 * π ^ 2) * gradSq (u r) ^ 2) ≤ 1 / 2 := by
        rw [intervalIntegral.integral_const_mul]
        have h13 := mul_le_mul_of_nonneg_left hI (show (0:ℝ) ≤ 4 / (144 * π ^ 2) by positivity)
        refine h13.trans (le_of_eq ?_)
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      have he2 : Real.exp (1 / 2) < 2 := by
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 := Real.exp_one_lt_d9
        have h3 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by rw [h1]; linarith
        exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le zero_le_two two_ne_zero).1 h3
      have hGlt : gradSq (u w) < 2 * B := by
        have h14 : gradSq (u w) ≤ B * Real.exp (1 / 2) :=
          hgr.trans (mul_le_mul h0 (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le hB.le)
        have h15 := mul_lt_mul_of_pos_left he2 hB
        linarith
      have hPlt : eng (u w) * gradSq (u w) < (1 + 2 * eps B) * (144 * π ^ 2) := by
        have h16 : 0 ≤ 16 * eps B * ∫ r in (0:ℝ)..w, gradSq (u r) ^ 2 :=
          mul_nonneg (by linarith) hI0
        have h17 : (1 + eps B) * (144 * π ^ 2) < (1 + 2 * eps B) * (144 * π ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith) hM
        linarith
      rw [hU] at hwU
      rcases hwU with hh | hh
      · have h2 : 2 * B ≤ gradSq (u w) := hh.2
        linarith
      · have h2 : (1 + 2 * eps B) * (144 * π ^ 2) ≤ eng (u w) * gradSq (u w) := hh.2
        linarith
    by_contra hcon
    have hsU : s ∈ U := by
      rw [hU]
      exact Or.inl ⟨⟨hsI.1, le_rfl⟩, (not_le.1 hcon).le⟩
    rw [hUe] at hsU
    exact hsU
  rcases hcase with hst | hPs
  · rw [← hst]
    exact hGs.trans (two_B_le_Cbig hB)
  obtain ⟨hsa, hda, hra, hua⟩ := restart hs hu hd hr hsT
  have hta : t - s ∈ Icc (0:ℝ) (T - s) := ⟨sub_nonneg.2 hsI.2, by linarith [ht.2]⟩
  have h := gradSq_bound_strict hsa hua hda hra (sub_nonneg.2 hsT.2) (Real.sqrt_nonneg _)
    (thB_lt hB) (θ := thB B) hPs (t - s) hta
  have e : s + (t - s) = t := by ring
  simp only [e] at h
  refine h.trans ?_
  have h1θ : 0 < 1 - thB B := sub_pos.2 (thB_lt hB)
  unfold Cbig
  refine mul_le_mul hGs (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by positivity) h1θ.le)

theorem global_of_enlarged {B : ℝ} (hB : 0 < B) (hs : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (h0 : gradSq u₀ ≤ B)
    (hP : eng u₀ * gradSq u₀ ≤ (1 + eps B) * (144 * π ^ 2)) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  refine grad_unbounded hs hd hr hmax htop (Cbig B) (fun t ht0 htlt => ?_)
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  exact enlarged_bound hB hs hu hd hr ht0 h0 hP t ⟨ht0, le_rfl⟩

def C0 : ℝ := Real.sqrt (12 + 1 / 100000 + Cbig 520 / (4 * π ^ 2))

lemma radius_data (hs : ∀ r, InHs r u₀) (h : hsNormSq 1 u₀ ≤ 12 + 1 / 100000) :
    gradSq u₀ ≤ 520 ∧ eng u₀ * gradSq u₀ ≤ (1 + eps 520) * (144 * π ^ 2) := by
  obtain ⟨hG0, -⟩ := datum_facts hs
  have hsplit := (h1_split (hs 1) (hs 0)).2
  have heng := eng_eq (hs 0)
  have hmean0 : 0 ≤ modeE u₀ 0 := modeE_nn _ _
  have he0 := eng_nonneg u₀
  have hg0 := gradSq_nn u₀
  have hπ : π < 31416 / 10000 := by
    have := Real.pi_lt_d4
    linarith
  have hπ2 : π ^ 2 ≤ 987 / 100 := by
    have h' := pow_le_pow_left₀ Real.pi_pos.le hπ.le 2
    exact h'.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · refine hG0.trans ?_
    have h1 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hπ2 (show (0:ℝ) ≤ 4 * (12 + 1 / 100000) by norm_num)
    linarith
  have hq : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hg0 (by positivity)
  have hsum : eng u₀ + gradSq u₀ / (4 * π ^ 2) ≤ 12 + 1 / 100000 := by linarith
  have hsq := pow_le_pow_left₀ (add_nonneg he0 hq) hsum 2
  have hprod : eng u₀ * (gradSq u₀ / (4 * π ^ 2)) ≤ (12 + 1 / 100000) ^ 2 / 4 := by
    nlinarith [sq_nonneg (eng u₀ - gradSq u₀ / (4 * π ^ 2))]
  have h4 := mul_le_mul_of_nonneg_left hprod (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
  have e : 4 * π ^ 2 * (eng u₀ * (gradSq u₀ / (4 * π ^ 2))) = eng u₀ * gradSq u₀ := by
    field_simp
  rw [e] at h4
  refine h4.trans ?_
  have hε : (12 + 1 / 100000 : ℝ) ^ 2 ≤ (1 + eps 520) * 144 := by
    unfold eps Lm
    norm_num
  have h5 := mul_le_mul_of_nonneg_left hε (show (0:ℝ) ≤ π ^ 2 by positivity)
  linarith

theorem shortBound_radius (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) (h : hsNormSq 1 u₀ ≤ 12 + 1 / 100000)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : hsNorm 1 (u t) ≤ C0 := by
  obtain ⟨hG, hP⟩ := radius_data hs h
  have hb := enlarged_bound (by norm_num : (0:ℝ) < 520) hs hu hd hr hT hG hP t ht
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
  unfold hsNorm C0
  refine Real.sqrt_le_sqrt ?_
  rw [hsplit]
  have hq := div_le_div_of_nonneg_right hb (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
  linarith

def WindowBound' : Prop :=
  ∃ F : ℝ → ℝ, Monotone F ∧ ∀ (u₀ : Field), (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    12 + 1 / 100000 < hsNormSq 1 u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → 1 < T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) →
      144 * π ^ 2 * T < hsNormSq 1 u₀ ^ 2 →
      ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ F (hsNorm 1 u₀)

theorem shortBound_iff_window' : OpenObligations.Torus.Tao.ShortBound ↔ WindowBound' := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨F, hF, fun u₀ hs hd hr _ T hT hT1 _ _ u hu => h u₀ hs hd hr T hT hT1 u hu⟩
  · rintro ⟨F, hF, h⟩
    refine ⟨fun x => max (max (F x) (4 * max x 0)) C0, ?_, ?_⟩
    · intro x y hxy
      exact max_le_max (max_le_max (hF hxy)
        (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by norm_num))) le_rfl
    · intro u₀ hs hd hr T hT hT1 u hu
      have hTm : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
      by_cases hsmall : hsNormSq 1 u₀ ≤ 12 + 1 / 100000
      · exact (shortBound_radius hs hu hd hr hT.le hsmall hTm).trans (le_max_right _ _)
      by_cases hw : T * (π ^ 2 * hsNormSq 1 u₀ ^ 2) ≤ 1 ∨ hsNormSq 1 u₀ ^ 2 ≤ 144 * π ^ 2 * T
      · have h1 := outside_window hs hu hd hr hT.le hTm hw
        exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      · rw [not_or, not_le, not_le] at hw
        exact (h u₀ hs hd hr (not_le.1 hsmall) T hT hT1 hw.1 hw.2 u hu).trans
          ((le_max_left _ _).trans (le_max_left _ _))

end

end E37P23

#print axioms E37P23.lattice_sum_reserve
#print axioms E37P23.ratio_reserve
#print axioms E37P23.production_reserve
#print axioms E37P23.enlarged_bound
#print axioms E37P23.global_of_enlarged
#print axioms E37P23.shortBound_radius
#print axioms E37P23.shortBound_iff_window'
