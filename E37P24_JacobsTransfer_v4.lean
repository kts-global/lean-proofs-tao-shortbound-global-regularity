import E37P23_Sharpen_v1

open Set MeasureTheory intervalIntegral Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Transfer

abbrev E3 := EuclideanSpace ℂ (Fin 3)

def toE (w : Vec) : E3 := WithLp.toLp 2 w

def freq (k : Mode) : E3 := toE fun a => (k a : ℂ)

def total (u : Field) : ℝ := ∑' k : Mode, modeE u k

lemma norm_toE_sq (w : Vec) : ‖toE w‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma norm_mode_sq (u : Field) (k : Mode) : ‖toE (u k)‖ ^ 2 = modeE u k := norm_toE_sq _

lemma norm_freq_sq (k : Mode) : ‖freq k‖ ^ 2 = modeSq k := by
  unfold freq modeSq
  rw [norm_toE_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.norm_intCast, sq_abs]

lemma inner_freq (k : Mode) (w : Vec) : ⟪freq k, toE w⟫_ℂ = ∑ i, (k i : ℂ) * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show w i * (starRingEnd ℂ) (k i : ℂ) = (k i : ℂ) * w i
  rw [map_intCast, mul_comm]

lemma norm_leray_le (k : Mode) (w : Vec) : ‖toE (leray k w)‖ ≤ ‖toE w‖ := by
  by_cases hk : k = 0
  · have z : toE (leray k w) = 0 := by
      unfold leray toE
      rw [if_pos hk]
      rfl
    rw [z, norm_zero]
    exact norm_nonneg _
  by_cases hq : modeSq k = 0
  · have z : toE (leray k w) = toE w := by
      unfold leray toE
      rw [if_neg hk]
      congr 1
      funext a
      rw [hq]
      simp
    rw [z]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (∑ i, (k i : ℂ) * w i) / (modeSq k : ℂ) := ⟨_, rfl⟩
  have e1 : toE (leray k w) = toE w - c • freq k := by
    unfold leray toE freq toE
    rw [if_neg hk]
    ext a
    simp [hc]
  have o : ⟪c • freq k, toE (leray k w)⟫_ℂ = 0 := by
    have ff : ⟪freq k, freq k⟫_ℂ = (modeSq k : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [← norm_freq_sq k]
    rw [inner_smul_left, e1, inner_sub_right, inner_smul_right, inner_freq, ff]
    have hq' : (modeSq k : ℂ) ≠ 0 := by exact_mod_cast hq
    rw [hc, div_mul_cancel₀ _ hq', sub_self, mul_zero]
  have p := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
  have s : c • freq k + toE (leray k w) = toE w := by rw [e1]; abel
  rw [s] at p
  nlinarith [norm_nonneg (toE (leray k w)), norm_nonneg (toE w), mul_self_nonneg ‖c • freq k‖]

lemma summable_modeE {u : Field} (h : InHs 2 u) : Summable fun k => modeE u k := by
  show Summable fun k => ∑ a, ‖u k a‖ ^ 2
  refine summable_sum (f := fun (a : Fin 3) (k : Mode) => ‖u k a‖ ^ 2) fun a _ => ?_
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h a)
  have m : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _
  have w : (1:ℝ) ≤ weight 2 k ^ 2 := by
    refine one_le_pow₀ ?_
    unfold weight
    exact Real.one_le_rpow (by linarith) (by norm_num)
  nlinarith [sq_nonneg ‖u k a‖]

set_option maxHeartbeats 4000000 in

theorem interaction_bound {u : Field} (h : InHs 2 u) (hd : DivFree u) (k : Mode) :
    ‖toE (lerayField (nonlin u) k)‖ ≤ 2 * π * ‖freq k‖ * total u := by
  refine le_trans (norm_leray_le k (nonlin u k)) ?_
  obtain ⟨c, hc⟩ : ∃ c : Mode → ℂ, c = fun j => ∑ i, u j i * ((((k - j) i : ℤ)) : ℂ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Mode → E3, g = fun j => c j • toE (u (k - j)) := ⟨_, rfl⟩
  have ck : ∀ j, c j = ⟪freq k, toE (u j)⟫_ℂ := by
    intro j
    have d := hd j
    have s : c j = (∑ i, (k i : ℂ) * u j i) - ∑ i, (j i : ℂ) * u j i := by
      rw [hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply]
      push_cast
      ring
    rw [s, d, sub_zero, inner_freq]
  have gn : ∀ j, ‖g j‖ ≤ ‖freq k‖ * ((modeE u j + modeE u (k - j)) / 2) := by
    intro j
    have h1 : ‖c j‖ ≤ ‖freq k‖ * ‖toE (u j)‖ := by
      rw [ck]
      exact norm_inner_le_norm _ _
    have h2 : ‖g j‖ = ‖c j‖ * ‖toE (u (k - j))‖ := by rw [hg]; exact norm_smul _ _
    have h3 : ‖toE (u j)‖ * ‖toE (u (k - j))‖ ≤ (modeE u j + modeE u (k - j)) / 2 := by
      rw [← norm_mode_sq, ← norm_mode_sq]
      nlinarith [sq_nonneg (‖toE (u j)‖ - ‖toE (u (k - j))‖)]
    calc ‖g j‖ = ‖c j‖ * ‖toE (u (k - j))‖ := h2
      _ ≤ (‖freq k‖ * ‖toE (u j)‖) * ‖toE (u (k - j))‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖freq k‖ * (‖toE (u j)‖ * ‖toE (u (k - j))‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have sm := summable_modeE h
  have sm' : Summable fun j => modeE u (k - j) := by
    refine ((Equiv.subLeft k).summable_iff.2 sm).congr fun j => ?_
    rw [Function.comp_apply, Equiv.subLeft_apply]
  have maj : Summable fun j => ‖freq k‖ * ((modeE u j + modeE u (k - j)) / 2) :=
    ((sm.add sm').div_const 2).mul_left _
  have sn : Summable fun j => ‖g j‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) gn maj
  have sg : Summable g := sn.of_norm
  have comp : ∀ a, (∑' j, g j) a = ∑' j, (∑ i, u j i * ((((k - j) i : ℤ)) : ℂ)) * u (k - j) a := by
    intro a
    have q := (PiLp.proj 2 (fun _ : Fin 3 => ℂ) a : E3 →L[ℂ] ℂ).map_tsum sg
    change (∑' j, g j) a = ∑' j, (g j) a at q
    rw [q]
    refine tsum_congr fun j => ?_
    rw [hg, hc]
    rfl
  have e1 : toE (nonlin u k) = (2 * (π:ℂ) * Complex.I) • ∑' j, g j := by
    ext a
    show nonlin u k a = (2 * (π:ℂ) * Complex.I) * (∑' j, g j) a
    rw [comp a]
    rfl
  have tot : ∑' j, ‖freq k‖ * ((modeE u j + modeE u (k - j)) / 2) = ‖freq k‖ * total u := by
    have s2 : ∑' j, modeE u (k - j) = total u := by
      have q := (Equiv.subLeft k).tsum_eq (modeE u)
      simp only [Equiv.subLeft_apply] at q
      exact q
    rw [tsum_mul_left, tsum_div_const, sm.tsum_add sm', s2]
    unfold total
    ring
  have nz : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have re : 2 * π * ‖freq k‖ * total u = 2 * π * (‖freq k‖ * total u) := by ring
  rw [e1, norm_smul, nz, re]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_trans (norm_tsum_le_tsum_norm sn) (le_trans (sn.tsum_le_tsum gn maj) tot.le)

lemma duhamel_norm {ν T E : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u)
    (hd : ∀ τ ∈ Icc (0:ℝ) T, DivFree (u τ)) (hE : ∀ τ ∈ Icc (0:ℝ) T, total (u τ) ≤ E)
    (k : Mode) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ∃ I : E3, toE (u t k) = (heatMult ν t k : ℂ) • toE (u₀ k) - I ∧
      ‖I‖ ≤ ∫ τ in (0:ℝ)..t, heatMult ν (t - τ) k * (2 * π * ‖freq k‖ * E) := by
  let L : Vec →L[ℂ] E3 := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
  have Lv : ∀ w : Vec, L w = toE w := fun _ => rfl
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Vec, F = fun τ => fun a =>
      (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (u τ)) k a := ⟨_, rfl⟩
  have iF : IntervalIntegrable F volume 0 t := by
    rw [hF]
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 (continuousOn_pi.2 fun a => ?_)
    refine ContinuousOn.mul (by unfold heatMult; fun_prop)
      ((leray_cont hu k a).mono (Icc_subset_Icc le_rfl ht.2))
  refine ⟨∫ τ in (0:ℝ)..t, L (F τ), ?_, ?_⟩
  · rw [L.intervalIntegral_comp_comm iF, ← Lv, hu.duhamel t ht k, hF, map_sub]
    congr 1
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun τ hτ => ?_)
    (Continuous.intervalIntegrable (by unfold heatMult; fun_prop) _ _)
  have hτ' : τ ∈ Icc (0:ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
  have v : L (F τ) = (heatMult ν (t - τ) k : ℂ) • toE (lerayField (nonlin (u τ)) k) := by
    rw [hF]
    rfl
  have h0 : 0 ≤ heatMult ν (t - τ) k := (Real.exp_pos _).le
  rw [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ h0
  refine le_trans (interaction_bound (hu.inHs τ hτ') (hd τ hτ') k) ?_
  exact mul_le_mul_of_nonneg_left (hE τ hτ') (by positivity)

theorem mode_bound {ν T E : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u)
    (hd : ∀ τ ∈ Icc (0:ℝ) T, DivFree (u τ)) (hE : ∀ τ ∈ Icc (0:ℝ) T, total (u τ) ≤ E)
    {k : Mode} (hk : 0 < modeSq k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ‖toE (u t k)‖ ≤ heatMult ν t k * ‖toE (u₀ k)‖ + E / (2 * π * ν * ‖freq k‖) := by
  obtain ⟨I, e1, hI⟩ := duhamel_norm hu hd hE k ht
  have hE0 : 0 ≤ E := le_trans (tsum_nonneg fun j => by
    unfold modeE; exact Finset.sum_nonneg fun a _ => sq_nonneg _) (hE t ht)
  have hf2 : ‖freq k‖ ^ 2 = modeSq k := norm_freq_sq k
  have hf : 0 < ‖freq k‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hf2
    norm_num at hf2
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ν * waveSq k := ⟨_, rfl⟩
  have hl : 0 < lam := by
    rw [hlam]
    exact mul_pos hν (mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 2)) hk)
  have hint : ∫ τ in (0:ℝ)..t, heatMult ν (t - τ) k ≤ 1 / lam := by
    have d : ∀ τ, HasDerivAt (fun s => Real.exp (-(lam * (t - s))) / lam) (heatMult ν (t - τ) k) τ := by
      intro τ
      have h1 : HasDerivAt (fun s => -(lam * (t - s))) lam τ := by
        have e : (fun s : ℝ => -(lam * (t - s))) = fun s => lam * s - lam * t := funext fun s => by ring
        rw [e]
        simpa using ((hasDerivAt_id τ).const_mul lam).sub_const (lam * t)
      refine (h1.exp.div_const lam).congr_deriv ?_
      have h2 : heatMult ν (t - τ) k = Real.exp (-(lam * (t - τ))) := by
        unfold heatMult
        rw [hlam]
      rw [h2, mul_div_assoc, div_self hl.ne', mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => d τ)
      (Continuous.intervalIntegrable (by unfold heatMult; fun_prop) _ _)]
    have p : 0 ≤ Real.exp (-(lam * (t - 0))) / lam := div_nonneg (Real.exp_pos _).le hl.le
    have q : Real.exp (-(lam * (t - t))) / lam = 1 / lam := by simp
    rw [q]
    linarith
  have hI' : ‖I‖ ≤ E / (2 * π * ν * ‖freq k‖) := by
    refine le_trans hI ?_
    rw [intervalIntegral.integral_mul_const]
    refine le_trans (mul_le_mul_of_nonneg_right hint (by positivity)) (le_of_eq ?_)
    have w : waveSq k = 4 * π ^ 2 * ‖freq k‖ ^ 2 := by rw [hf2]; rfl
    rw [hlam, w]
    have := Real.pi_pos.ne'
    field_simp
    ring
  have h0 : 0 ≤ heatMult ν t k := (Real.exp_pos _).le
  rw [e1]
  refine le_trans (norm_sub_le _ _) (add_le_add (le_of_eq ?_) hI')
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]

theorem backward_mode_bound {ν T E : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 ≤ ν)
    (hu : MildSolution 2 ν T u₀ u) (hd : ∀ τ ∈ Icc (0:ℝ) T, DivFree (u τ)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) (hE : ∀ τ ∈ Icc a b, total (u τ) ≤ E) (k : Mode) :
    heatMult ν (b - a) k * ‖toE (u a k)‖ ≤ ‖toE (u b k)‖ + 2 * π * ‖freq k‖ * E * (b - a) := by
  have huab : MildSolution 2 ν b u₀ u :=
    { initial := hu.initial
      inHs := fun t ht => hu.inHs t ⟨ht.1, ht.2.trans hb⟩
      continuous := fun t ht ε hε => by
        obtain ⟨δ, hδ, h⟩ := hu.continuous t ⟨ht.1, ht.2.trans hb⟩ ε hε
        exact ⟨δ, hδ, fun t' ht' => h t' ⟨ht'.1, ht'.2.trans hb⟩⟩
      duhamel := fun t ht => hu.duhamel t ⟨ht.1, ht.2.trans hb⟩ }
  have hr := Restart.mild_restart 2 ν b (by norm_num) u₀ u huab a ⟨ha, hab⟩
  have hE0 : 0 ≤ E := le_trans (tsum_nonneg fun j => by
    unfold modeE; exact Finset.sum_nonneg fun a _ => sq_nonneg _) (hE a ⟨le_rfl, hab⟩)
  have hd' : ∀ τ ∈ Icc (0:ℝ) (b - a), DivFree (u (a + τ)) := fun τ hτ =>
    hd (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hE' : ∀ τ ∈ Icc (0:ℝ) (b - a), total (u (a + τ)) ≤ E := fun τ hτ =>
    hE (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have m : (b - a) ∈ Icc (0:ℝ) (b - a) := ⟨by linarith, le_rfl⟩
  obtain ⟨I, e1, hI⟩ := duhamel_norm hr hd' hE' k m
  have eb : a + (b - a) = b := by ring
  simp only [eb] at e1
  have h1 : ∫ τ in (0:ℝ)..(b - a), heatMult ν (b - a - τ) k * (2 * π * ‖freq k‖ * E)
      ≤ ∫ _ in (0:ℝ)..(b - a), 2 * π * ‖freq k‖ * E := by
    refine intervalIntegral.integral_mono_on m.1
      (Continuous.intervalIntegrable (by unfold heatMult; fun_prop) _ _) intervalIntegrable_const
      fun τ hτ => ?_
    have le1 : heatMult ν (b - a - τ) k ≤ 1 := by
      unfold heatMult
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg hν ?_) (by linarith [hτ.2])))
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact mul_le_of_le_one_left (by positivity) le1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h0 : 0 ≤ heatMult ν (b - a) k := (Real.exp_pos _).le
  have n : ‖(heatMult ν (b - a) k : ℂ) • toE (u a k)‖ = heatMult ν (b - a) k * ‖toE (u a k)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  have s : (heatMult ν (b - a) k : ℂ) • toE (u a k) = toE (u b k) + I := by rw [e1]; abel
  rw [← n, s]
  refine le_trans (norm_add_le _ _) (add_le_add le_rfl (le_trans hI (le_trans h1 (le_of_eq ?_))))
  ring

theorem terminal_evacuation {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 ≤ ν)
    (hu : ∀ b ∈ Ico (0:ℝ) T, MildSolution 2 ν b u₀ u) (hd : ∀ τ ∈ Ico (0:ℝ) T, DivFree (u τ))
    {a : ℝ} (ha : a ∈ Ico (0:ℝ) T) (hmono : ∀ τ ∈ Ico a T, total (u τ) ≤ total (u a))
    (h0 : Tendsto (fun b => total (u b)) (𝓝[<] T) (𝓝 0)) (k : Mode) :
    heatMult ν (T - a) k * ‖toE (u a k)‖ ≤ 2 * π * ‖freq k‖ * total (u a) * (T - a) := by
  have ev : ∀ᶠ b in 𝓝[<] T, heatMult ν (b - a) k * ‖toE (u a k)‖
      ≤ Real.sqrt (total (u b)) + 2 * π * ‖freq k‖ * total (u a) * (b - a) := by
    filter_upwards [Ioo_mem_nhdsLT ha.2] with b hb
    have hbI : b ∈ Ico (0:ℝ) T := ⟨le_trans ha.1 hb.1.le, hb.2⟩
    have q := backward_mode_bound (E := total (u a)) hν (hu b hbI)
      (fun τ hτ => hd τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hb.2⟩) ha.1 hb.1.le le_rfl
      (fun τ hτ => hmono τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hb.2⟩) k
    refine le_trans q (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl)
    rw [norm_mode_sq]
    have sm := summable_modeE ((hu b hbI).inHs b ⟨hbI.1, le_rfl⟩)
    exact sm.le_tsum k fun j _ => by unfold modeE; exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have l1 : Tendsto (fun b => heatMult ν (b - a) k * ‖toE (u a k)‖) (𝓝[<] T)
      (𝓝 (heatMult ν (T - a) k * ‖toE (u a k)‖)) := by
    have c : Continuous fun b => heatMult ν (b - a) k * ‖toE (u a k)‖ := by unfold heatMult; fun_prop
    exact (c.tendsto T).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun b => Real.sqrt (total (u b)) + 2 * π * ‖freq k‖ * total (u a) * (b - a)) (𝓝[<] T)
      (𝓝 (Real.sqrt 0 + 2 * π * ‖freq k‖ * total (u a) * (T - a))) := by
    have c : Continuous fun b => 2 * π * ‖freq k‖ * total (u a) * (b - a) := by fun_prop
    exact (h0.sqrt).add ((c.tendsto T).mono_left nhdsWithin_le_nhds)
  have r := le_of_tendsto_of_tendsto l1 l2 ev
  rwa [Real.sqrt_zero, zero_add] at r

theorem half_norm_le {u : Field} (h : InHs 2 u) (s : Finset Mode)
    (hG : Summable fun k => waveSq k * modeE u k) :
    ∑ k ∈ s, Real.sqrt (waveSq k) * modeE u k
      ≤ Real.sqrt (total u) * Real.sqrt (∑' k, waveSq k * modeE u k) := by
  have m0 : ∀ k, 0 ≤ modeE u k := fun k => by
    unfold modeE; exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have w0 : ∀ k, 0 ≤ waveSq k := fun k =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have e1 : ∀ k, Real.sqrt (waveSq k) * modeE u k
      = Real.sqrt (modeE u k) * Real.sqrt (waveSq k * modeE u k) := by
    intro k
    rw [Real.sqrt_mul (w0 k), mul_left_comm, Real.mul_self_sqrt (m0 k)]
  simp only [e1]
  refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt s _ _) (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · simp only [Real.sq_sqrt (m0 _)]
    exact (summable_modeE h).sum_le_tsum s fun k _ => m0 k
  · simp only [Real.sq_sqrt (mul_nonneg (w0 _) (m0 _))]
    exact hG.sum_le_tsum s fun k _ => mul_nonneg (w0 k) (m0 k)

theorem total_le_initial {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hm : u₀ 0 = 0) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    DivFree (u t) ∧ total (u t) ≤ E37P20.eng u₀ := by
  have ff := E37P20.field_facts hs hu hd hr ht
  refine ⟨ff.2.1, ?_⟩
  have z : noMean (u t) = u t := by
    funext k a
    unfold noMean
    by_cases hk : k = 0
    · rw [if_pos hk, hk, meanZero_preserved hu hm ht]
      rfl
    · rw [if_neg hk]
  have e1 : total (u t) = E37P20.eng (u t) := by
    unfold total E37P20.eng
    rw [z]
  rw [e1]
  exact E37P23.eng_le hu hd hr hT ht

theorem mode_bound_data {T : ℝ} {u₀ : Field} {u : ℝ → Field} (hs : ∀ r, InHs r u₀)
    (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) (hm : u₀ 0 = 0) (hT : 0 ≤ T)
    {k : Mode} (hk : 0 < modeSq k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ‖toE (u t k)‖ ≤ heatMult 1 t k * ‖toE (u₀ k)‖ + E37P20.eng u₀ / (2 * π * ‖freq k‖) := by
  have q := mode_bound (E := E37P20.eng u₀) one_pos hu
    (fun τ hτ => (total_le_initial hs hu hd hr hm hT hτ).1)
    (fun τ hτ => (total_le_initial hs hu hd hr hm hT hτ).2) hk ht
  simpa using q

end Jacobs.Geometry.Transfer
