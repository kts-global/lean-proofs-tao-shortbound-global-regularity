import E37P20_Entry_v1

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

lemma theta_small {t : ℝ} (h3 : 3 ≤ t) : E37P19.Th t ^ 3 - 1 ≤ 1 / 2 := by
  have htpos : 0 < t := by linarith
  obtain ⟨_, hTh⟩ := E37P19.Th_bound htpos
  have hq0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq1 : Real.exp (-t) ≤ 1 / 20 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
    have h20 : (20 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : (20 : ℝ) ≤ Real.exp t := by
      have : Real.exp 3 ≤ Real.exp t := Real.exp_le_exp.2 h3
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hcube : E37P19.Th t ^ 3 ≤ ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) ^ 3 :=
    pow_le_pow_left₀ (E37P19.Th_nonneg t) hTh 3
  have hb := E37P19.cube_bound hq0 hq1
  linarith

theorem lattice_sum_lt {ν : ℝ} (hν : 0 < ν) : ∑' k, lamT ν k < 2 * π ^ 2 / ν := by
  have hc : 0 < ν ^ 2 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => (1 - Real.exp (-(ν ^ 2 * t))) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ∫ t in Ioc (3:ℝ) π, g t := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]; fun_prop
  have h3π : (3:ℝ) < π := Real.pi_gt_three
  have hδ : 0 < δ := by
    rw [hδdef, ← intervalIntegral.integral_of_le h3π.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _)
      (fun t ht => ?_) h3π
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    have : Real.exp (-(ν ^ 2 * t)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (mul_pos hc ht0)
    rw [hg]
    show 0 < (1 - Real.exp (-(ν ^ 2 * t))) / 2
    linarith
  have hfin : ∀ F : Finset Mode, (∀ k ∈ F, k ≠ 0) →
      ν ^ 2 * ∑ k ∈ F, (modeSq k * (modeSq k + ν ^ 2))⁻¹ ≤ 2 * π ^ 2 * ν - δ := by
    intro F hF
    have hti : ∀ k ∈ F, IntegrableOn
        (fun t => (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))) (Ioi 0) :=
      fun k hk => (term_integral (modeSq_pos' (hF k hk)) hc).1
    have h1 : ∑ k ∈ F, ν ^ 2 * (modeSq k * (modeSq k + ν ^ 2))⁻¹
        = ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t)) := by
      rw [integral_finsetSum F hti]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(term_integral (modeSq_pos' (hF k hk)) hc).2, div_eq_mul_inv]
    have hgi : IntegrableOn ((Ioc (3:ℝ) π).indicator g) (Ioi 0) :=
      ((hgc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).integrableOn
    have hφ : IntegrableOn
        (fun t => Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))) (Ioi 0) :=
      (integrable_g hc.le).const_mul _
    have h2 : ∫ t in Ioi (0:ℝ), ∑ k ∈ F, (1 - Real.exp (-(ν ^ 2 * t))) * Real.exp (-(modeSq k * t))
        ≤ ∫ t in Ioi (0:ℝ), (Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
            - (Ioc (3:ℝ) π).indicator g t) := by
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
        have h1le : 1 ≤ Real.sqrt (π / t) ^ 3 := by
          refine one_le_pow₀ ?_
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((one_le_div ht0).2 hm.2)
        have hFsum : ∑ k ∈ F, Real.exp (-(modeSq k * t)) ≤ Real.sqrt (π / t) ^ 3 - 1 / 2 := by
          have a := finite_theta hF ht0
          have b := theta_small hm.1.le
          linarith
        refine (mul_le_mul_of_nonneg_left hFsum h0).trans (le_of_eq ?_)
        rw [hg]
        show _ = _ - (1 - Real.exp (-(ν ^ 2 * t))) / 2
        ring
      · rw [Set.indicator_of_notMem hm, sub_zero]
        exact mul_le_mul_of_nonneg_left ((finite_theta hF ht0).trans (E37P19.theta_cube_le ht0)) h0
    have h3 : ∫ t in Ioi (0:ℝ), Real.sqrt π ^ 3 * ((1 - Real.exp (-(ν ^ 2 * t))) * t ^ (-(3/2) : ℝ))
        = 2 * π ^ 2 * ν := by
      rw [MeasureTheory.integral_const_mul, integral_g hc, Real.sqrt_sq hν.le]
      have h4 : Real.sqrt π ^ 4 = π ^ 2 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
      rw [show Real.sqrt π ^ 3 * (2 * Real.sqrt π * ν) = 2 * Real.sqrt π ^ 4 * ν by ring, h4]
    have h4 : ∫ t in Ioi (0:ℝ), (Ioc (3:ℝ) π).indicator g t = δ := by
      have hss : Ioi (0:ℝ) ∩ Ioc (3:ℝ) π = Ioc (3:ℝ) π := by
        ext x
        refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
        exact lt_trans (by norm_num : (0:ℝ) < 3) hx.1
      rw [setIntegral_indicator measurableSet_Ioc, hss, hδdef]
    rw [integral_sub hφ hgi, h3, h4] at h2
    rw [Finset.mul_sum, h1]
    exact h2
  have hpart : ∀ s : Finset Mode, ∑ k ∈ s, lamT ν k ≤ (2 * π ^ 2 * ν - δ) / ν ^ 2 := by
    intro s
    have e : ∑ k ∈ s, lamT ν k = ∑ k ∈ s.filter (fun k => k ≠ 0), (modeSq k * (modeSq k + ν ^ 2))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold lamT
      by_cases hk : k = 0 <;> simp [hk]
    rw [e, le_div_iff₀ hc, mul_comm]
    exact hfin _ fun k hk => (Finset.mem_filter.1 hk).2
  refine lt_of_le_of_lt (Real.tsum_le_of_sum_le (lamT_nonneg ν) hpart) ?_
  rw [div_lt_div_iff₀ hc hν]
  nlinarith [mul_pos hδ hν]

lemma nonlin_sq_Lam {ν : ℝ} (hν : 0 < ν) {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f) :
    ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 ≤ (2 / 3) * Lam ν * Am ν f * gradSq f := by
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
  refine Real.tsum_le_of_sum_le (fun k => Finset.sum_nonneg fun a _ => sq_nonneg _) (fun s => ?_)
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
    _ = (2 / 3) * Lam ν * (4 * π ^ 2 * Am ν f * ∑ a : Fin 3, ∑' l, modeSq l * ‖f l a‖ ^ 2) := by ring
    _ = (2 / 3) * Lam ν * Am ν f * gradSq f := by
        rw [← Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin 3)))
          (f := fun (a : Fin 3) (l : Mode) => modeSq l * ‖f l a‖ ^ 2) (fun a _ => hQs a)]
        have key : ∑' l, ∑ a : Fin 3, modeSq l * ‖f l a‖ ^ 2 = ∑' l, modeSq l * modeE f l :=
          tsum_congr fun l => by
            unfold modeE
            rw [Finset.mul_sum]
        rw [key, gradSq_eq_modeSq f]
        ring

theorem nonlin_sq_balanced_lt {f : Field} (hf2 : InHs 2 f) (h0 : f 0 = 0) (hd : DivFree f)
    (hG : 0 < gradSq f) :
    9 * π ^ 2 * (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) ^ 2 < gradSq f ^ 3 * lapSq f := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hgap : 4 * π ^ 2 * gradSq f ≤ lapSq f := by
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
  have h := nonlin_sq_Lam hν hf2 h0 hd
  rw [← hN] at h
  have e : (2 / 3) * (2 * π ^ 2 / (y / (2 * π * x))) * Am (y / (2 * π * x)) f * gradSq f
      = x ^ 3 * y / (3 * π) := by
    unfold Am
    rw [eG, eH]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hc : 0 < (2 / 3 : ℝ) * (2 * π ^ 2 / (y / (2 * π * x))) := by
    have : 0 < 2 * π ^ 2 / (y / (2 * π * x)) := div_pos (by positivity) hν
    positivity
  have hA : 0 < Am (y / (2 * π * x)) f * gradSq f := by
    have hpos : 0 < (2 / 3) * (2 * π ^ 2 / (y / (2 * π * x)))
        * (Am (y / (2 * π * x)) f * gradSq f) := by
      rw [← mul_assoc, e]
      positivity
    exact (mul_pos_iff_of_pos_left hc).1 hpos
  have hlt : N < x ^ 3 * y / (3 * π) := by
    refine lt_of_le_of_lt h ?_
    rw [← e, mul_assoc, mul_assoc ((2 / 3 : ℝ) * (2 * π ^ 2 / (y / (2 * π * x))))]
    refine mul_lt_mul_of_pos_right ?_ hA
    exact mul_lt_mul_of_pos_left (lattice_sum_lt hν) (by norm_num)
  have h2 : 3 * π * N < x ^ 3 * y := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  have h3 : (3 * π * N) ^ 2 < (x ^ 3 * y) ^ 2 :=
    pow_lt_pow_left₀ h2 (mul_nonneg (by positivity) hN0) two_ne_zero
  rw [eG, eH]
  calc 9 * π ^ 2 * N ^ 2 = (3 * π * N) ^ 2 := by ring
    _ < (x ^ 3 * y) ^ 2 := h3
    _ = (x ^ 2) ^ 3 * y ^ 2 := by ring

lemma boundary_meanzero {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0)
    (hP : (∑' k, modeE f k) * gradSq f = 144 * π ^ 2) :
    (∑' k, modeE f k) * (stretching f - lapSq f) - gradSq f ^ 2 < 0 := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (2 : ℝ) ≤ 3) h3
  obtain ⟨hb, hGH⟩ := field_balanced h3 hd hr h0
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
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ∑' k, modeE f k := ⟨_, rfl⟩
  rw [← he] at hb hGH hP ⊢
  have he0 : 0 ≤ e := by rw [he]; exact tsum_nonneg fun k => modeE_nn f k
  have hG0 := gradSq_nn f
  have hpi : (0:ℝ) < 144 * π ^ 2 := by positivity
  have hGp : 0 < gradSq f := by
    rcases eq_or_lt_of_le hG0 with h | h
    · rw [← h, mul_zero] at hP; linarith
    · exact h
  have hep : 0 < e := by
    rcases eq_or_lt_of_le he0 with h | h
    · rw [← h, zero_mul] at hP; linarith
    · exact h
  by_contra hcon
  rw [not_lt, mul_sub] at hcon
  have hY : 0 < gradSq f ^ 2 := pow_pos hGp 2
  have hsum : e * lapSq f + gradSq f ^ 2 ≤ e * stretching f := by linarith
  have hXY0 : 0 < e * lapSq f + gradSq f ^ 2 := by linarith
  have h4 : (e * lapSq f + gradSq f ^ 2) ^ 4 ≤ (e * stretching f) ^ 4 :=
    pow_le_pow_left₀ hXY0.le hsum 4
  have h4p : 0 < (e * lapSq f + gradSq f ^ 2) ^ 4 := pow_pos hXY0 4
  rcases eq_or_lt_of_le hGH with hz0 | hz1
  · have hzero : e * lapSq f - gradSq f ^ 2 = 0 := by rw [← hz0]; ring
    rw [hzero] at hb
    have hc : 0 < 9 * π ^ 2 * e ^ 2 := by positivity
    have hS4 : stretching f ^ 4 ≤ 0 := by
      have : 9 * π ^ 2 * e ^ 2 * stretching f ^ 4 ≤ 9 * π ^ 2 * e ^ 2 * 0 := by
        refine hb.trans (le_of_eq ?_)
        ring
      exact le_of_mul_le_mul_left this hc
    have : (e * stretching f) ^ 4 ≤ 0 := by
      rw [mul_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg he0 4) hS4
    linarith
  · have key := E37P16.spread_G (m := modeE f) (n := modeE (nonlin f)) (t := fun k => -transfer f k)
      (w := waveSq) (fun k => modeE_nn f k) (fun k => modeE_nn (nonlin f) k)
      (fun k => by simpa using E37P16.transfer_sq_le f k) hn hm hlm hllm htt hlt hz (he ▸ hep)
    rw [hS, hH, hG, ← he] at key
    have hNN : ∑' k, modeE (nonlin f) k = ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := rfl
    have hbal := nonlin_sq_balanced_lt h2 h0 hd hGp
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
    have hd0 : 0 < (e * lapSq f - gradSq f ^ 2) ^ 2 := pow_pos (sub_pos.2 hz1) 2
    have h9 : 9 * π ^ 2 * (e * stretching f) ^ 4
        < 144 * π ^ 2 * ((e * lapSq f) * gradSq f ^ 2 * (e * lapSq f - gradSq f ^ 2) ^ 2) := by
      calc 9 * π ^ 2 * (e * stretching f) ^ 4 = e ^ 2 * (9 * π ^ 2 * (e * stretching f ^ 2) ^ 2) := by ring
        _ ≤ e ^ 2 * (9 * π ^ 2 * (N * (e * lapSq f - gradSq f ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)
        _ = e ^ 2 * ((9 * π ^ 2 * N ^ 2) * (e * lapSq f - gradSq f ^ 2) ^ 2) := by ring
        _ < e ^ 2 * ((gradSq f ^ 3 * lapSq f) * (e * lapSq f - gradSq f ^ 2) ^ 2) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hbal hd0) (pow_pos hep 2)
        _ = (e * gradSq f) * ((e * lapSq f) * gradSq f ^ 2 * (e * lapSq f - gradSq f ^ 2) ^ 2) := by ring
        _ = 144 * π ^ 2 * ((e * lapSq f) * gradSq f ^ 2 * (e * lapSq f - gradSq f ^ 2) ^ 2) := by rw [hP]
    have hcert : ∀ X Y : ℝ, 16 * (X * Y * (X - Y) ^ 2) ≤ (X + Y) ^ 4 := fun X Y => by
      have h : (X + Y) ^ 4 - 16 * (X * Y * (X - Y) ^ 2) = (X ^ 2 - 6 * X * Y + Y ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (X ^ 2 - 6 * X * Y + Y ^ 2)]
    have h16 := mul_le_mul_of_nonneg_left (hcert (e * lapSq f) (gradSq f ^ 2))
      (show (0:ℝ) ≤ 9 * π ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 9 * π ^ 2 by positivity)
    linarith

lemma boundary_strict {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (hP : eng f * gradSq f = 144 * π ^ 2) :
    eng f * (stretching f - lapSq f) - gradSq f ^ 2 < 0 := by
  have h := boundary_meanzero (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
    (by rw [gradSq_noMean]; exact hP)
  rwa [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean] at h

theorem global_of_closed_region {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (h : eng u₀ * gradSq u₀ ≤ 144 * π ^ 2) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  have hL : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨T1, hT10, hT1L⟩ := exists_between hL
  have hu : MildSolution 2 1 T1 u₀ u :=
    hmax.mild T1 hT10.le ((ENNReal.ofReal_lt_iff_lt_toReal hT10.le htop).2 hT1L)
  have heq : ∀ r ∈ Icc (0:ℝ) T1, eng (u r) * gradSq (u r) = 144 * π ^ 2 := fun r hr' =>
    le_antisymm (product_region hs hu hd hr hT10.le h r hr')
      (product_ge_of_finite hs hd hr hmax htop hr'.1 (lt_of_le_of_lt hr'.2 hT1L))
  have hinc := product_increment hu hd hr hT10.le (s := 0) (t := T1)
    ⟨le_rfl, hT10.le⟩ ⟨hT10.le, le_rfl⟩ hT10.le
  rw [heq 0 ⟨le_rfl, hT10.le⟩, heq T1 ⟨hT10.le, le_rfl⟩, sub_self] at hinc
  have hneg : 0 < ∫ r in (0:ℝ)..T1,
      -(eng (u r) * (stretching (u r) - lapSq (u r)) - gradSq (u r) ^ 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (prod_int hu hd hr hT10.le).neg
      (fun r hr' => ?_) hT10
    have hrI : r ∈ Icc (0:ℝ) T1 := Ioo_subset_Icc_self hr'
    obtain ⟨a, b, c⟩ := field_facts hs hu hd hr hrI
    exact neg_pos.2 (boundary_strict a b c (heq r hrI))
  rw [intervalIntegral.integral_neg] at hneg
  linarith

theorem global_of_radius_le {u₀ : Field} (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀)
    (h : hsNormSq 1 u₀ ≤ 12) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := by
  refine global_of_closed_region hs hd hr ?_
  have hsplit := (h1_split (hs 1) (hs 0)).2
  have heng := eng_eq (hs 0)
  have hmean0 : 0 ≤ modeE u₀ 0 := modeE_nn _ _
  have hg0 := gradSq_nn u₀
  have he0 := eng_nonneg u₀
  have hG4 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg hg0 (by positivity)
  have h12 : eng u₀ + gradSq u₀ / (4 * π ^ 2) ≤ 12 := by linarith
  have hsq : (eng u₀ + gradSq u₀ / (4 * π ^ 2)) ^ 2 ≤ 144 := by
    have h1 := mul_self_le_mul_self (add_nonneg he0 hG4) h12
    nlinarith
  have hprod : eng u₀ * (gradSq u₀ / (4 * π ^ 2)) ≤ 36 := by
    nlinarith [sq_nonneg (eng u₀ - gradSq u₀ / (4 * π ^ 2))]
  have h4 := mul_le_mul_of_nonneg_left hprod (show (0:ℝ) ≤ 4 * π ^ 2 by positivity)
  have e : 4 * π ^ 2 * (eng u₀ * (gradSq u₀ / (4 * π ^ 2))) = eng u₀ * gradSq u₀ := by
    field_simp
  rw [e] at h4
  linarith

end E37P20

#print axioms E37P20.lattice_sum_lt
#print axioms E37P20.nonlin_sq_balanced_lt
#print axioms E37P20.boundary_strict
#print axioms E37P20.global_of_closed_region
#print axioms E37P20.global_of_radius_le
