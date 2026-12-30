import Mathlib

open Real Set Filter Topology

namespace E37P19

noncomputable def rr (x : ℝ) : ℝ := Real.sqrt (1 - x)
noncomputable def ww (x : ℝ) : ℝ := (1 - rr x) / (1 + rr x)
noncomputable def FF (x : ℝ) : ℝ := 4 * ww x * Real.exp (-(ww x))
noncomputable def gg (x : ℝ) : ℝ := 8 * Real.exp (-(ww x)) / (1 + rr x) ^ 3
noncomputable def bb (x : ℝ) : ℝ := x * (1 + rr x)

lemma rr_nonneg (x : ℝ) : 0 ≤ rr x := Real.sqrt_nonneg _
lemma one_add_rr_pos (x : ℝ) : 0 < 1 + rr x := by have := rr_nonneg x; linarith
lemma rr_sq {x : ℝ} (hx : x ≤ 1) : rr x ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
lemma rr_le_one {x : ℝ} (hx : 0 ≤ x) : rr x ≤ 1 := by
  have : Real.sqrt (1 - x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
  simpa [rr] using this

lemma ww_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ww x :=
  div_nonneg (by linarith [rr_le_one hx]) (one_add_rr_pos x).le

lemma ww_le_one (x : ℝ) : ww x ≤ 1 := by
  unfold ww
  rw [div_le_one (one_add_rr_pos x)]
  linarith [rr_nonneg x]

lemma gg_nonneg (x : ℝ) : 0 ≤ gg x :=
  div_nonneg (by positivity) (pow_nonneg (one_add_rr_pos x).le 3)

lemma gg_le_eight {x : ℝ} (hx : 0 ≤ x) : gg x ≤ 8 := by
  have h3 : 1 ≤ (1 + rr x) ^ 3 := one_le_pow₀ (by linarith [rr_nonneg x])
  have hE : Real.exp (-(ww x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [ww_nonneg hx]
  unfold gg
  rw [div_le_iff₀ (pow_pos (one_add_rr_pos x) 3)]
  linarith

lemma bb_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bb x := mul_nonneg hx (one_add_rr_pos x).le

lemma continuous_rr : Continuous rr := by
  unfold rr; fun_prop

lemma continuous_ww : Continuous ww := by
  unfold ww
  exact (continuous_const.sub continuous_rr).div (continuous_const.add continuous_rr)
    (fun x => (one_add_rr_pos x).ne')

lemma continuous_FF : Continuous FF := by
  unfold FF
  exact (continuous_const.mul continuous_ww).mul (Real.continuous_exp.comp continuous_ww.neg)

lemma continuous_gg : Continuous gg := by
  unfold gg
  exact (continuous_const.mul (Real.continuous_exp.comp continuous_ww.neg)).div
    ((continuous_const.add continuous_rr).pow 3) (fun x => pow_ne_zero 3 (one_add_rr_pos x).ne')

lemma continuous_bb : Continuous bb := by
  unfold bb
  exact continuous_id.mul (continuous_const.add continuous_rr)

lemma ww_hasDeriv {x : ℝ} (h1 : x < 1) :
    HasDerivAt ww (1 / (rr x * (1 + rr x) ^ 2)) x := by
  have hr0 : 0 < rr x := Real.sqrt_pos.2 (by linarith)
  have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hr : HasDerivAt rr (-1 / (2 * rr x)) x :=
    hd1.sqrt (by show (1 - x) ≠ 0; exact (sub_pos.2 h1).ne')
  have h1' : HasDerivAt (fun y => 1 - rr y) (-(-1 / (2 * rr x))) x := hr.const_sub 1
  have h2' : HasDerivAt (fun y => 1 + rr y) (-1 / (2 * rr x)) x := hr.const_add 1
  have hq := h1'.div h2' (one_add_rr_pos x).ne'
  have hwdef : ww = fun y => (1 - rr y) / (1 + rr y) := rfl
  rw [hwdef]
  convert hq using 1
  have hr0' : rr x ≠ 0 := hr0.ne'
  have hp : 1 + rr x ≠ 0 := (one_add_rr_pos x).ne'
  field_simp
  ring

lemma FF_hasDeriv {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : HasDerivAt FF (gg x) x := by
  have hw := ww_hasDeriv h1
  have hF : HasDerivAt (fun y => 4 * ww y * Real.exp (-(ww y)))
      (4 * (1 / (rr x * (1 + rr x) ^ 2)) * Real.exp (-(ww x)) +
        4 * ww x * (Real.exp (-(ww x)) * (-(1 / (rr x * (1 + rr x) ^ 2))))) x :=
    (hw.const_mul 4).mul hw.neg.exp
  have hFdef : FF = fun y => 4 * ww y * Real.exp (-(ww y)) := rfl
  rw [hFdef]
  convert hF using 1
  have hr0 : 0 < rr x := Real.sqrt_pos.2 (by linarith)
  have hr0' : rr x ≠ 0 := hr0.ne'
  have hp : 1 + rr x ≠ 0 := (one_add_rr_pos x).ne'
  have hggdef : gg x = 8 * Real.exp (-(ww x)) / (1 + rr x) ^ 3 := rfl
  have hwdef : ww x = (1 - rr x) / (1 + rr x) := rfl
  rw [hggdef]
  generalize Real.exp (-(ww x)) = E
  rw [hwdef]
  field_simp
  ring

lemma FF_mvt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧ FF b - FF a = gg ξ * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst h
    exact ⟨a, le_refl a, le_refl a, by simp⟩
  · obtain ⟨ξ, hξ, hxi⟩ := exists_hasDerivAt_eq_slope FF gg h
      continuous_FF.continuousOn
      (fun y hy => FF_hasDeriv (lt_of_le_of_lt ha hy.1) (lt_of_lt_of_le hy.2 hb))
    refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
    have hba : b - a ≠ 0 := (sub_pos.2 h).ne'
    have := (eq_div_iff hba).1 hxi
    linarith

lemma gg_mul_bb {x : ℝ} (h1 : x ≤ 1) : gg x * bb x = 2 * FF x := by
  have hr : rr x ^ 2 = 1 - x := rr_sq h1
  have hpos := one_add_rr_pos x
  unfold gg bb FF ww
  generalize Real.exp (-((1 - rr x) / (1 + rr x))) = E
  generalize rr x = r at *
  have hx : x = 1 - r ^ 2 := by linarith
  subst hx
  have hp : 1 + r ≠ 0 := hpos.ne'
  field_simp
  ring

lemma FF_eq_mul {x : ℝ} (h1 : x ≤ 1) :
    FF x = x * ((1 + ww x) ^ 2 * Real.exp (-(ww x))) := by
  have hr : rr x ^ 2 = 1 - x := rr_sq h1
  have hpos := one_add_rr_pos x
  unfold FF ww
  generalize Real.exp (-((1 - rr x) / (1 + rr x))) = E
  generalize rr x = r at *
  have hx : x = 1 - r ^ 2 := by linarith
  subst hx
  have hp : 1 + r ≠ 0 := hpos.ne'
  field_simp
  ring

lemma psi_ge {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : 1 ≤ (1 + w) ^ 2 * Real.exp (-w) := by
  have hu : 0 < 1 + w := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hu
  have hq : 1 - (1 + w)⁻¹ = w / (1 + w) := by
    field_simp
    ring
  rw [hq] at hl
  have hw : w ≤ Real.log ((1 + w) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    have h2 : w ≤ 2 * (w / (1 + w)) := by
      rw [← mul_div_assoc, le_div_iff₀ hu]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    linarith
  have hexp : Real.exp w ≤ (1 + w) ^ 2 := by
    calc Real.exp w ≤ Real.exp (Real.log ((1 + w) ^ 2)) := Real.exp_le_exp.2 hw
      _ = (1 + w) ^ 2 := Real.exp_log (pow_pos hu 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos w)]
  linarith

lemma psi_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    (1 + w) ^ 2 * Real.exp (-w) ≤ 4 * Real.exp (-1) := by
  have hne : (1 + w) ≠ 0 := by linarith
  have hu0 : 0 ≤ (1 - w) / 2 := by linarith
  have hu1 : (1 - w) / 2 < 1 := by linarith
  have h := Real.exp_bound_div_one_sub_of_interval hu0 hu1
  have h1u : 1 - (1 - w) / 2 = (1 + w) / 2 := by ring
  rw [h1u] at h
  have hsq : Real.exp (1 - w) = Real.exp ((1 - w) / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hbound : Real.exp (1 - w) ≤ (1 / ((1 + w) / 2)) ^ 2 := by
    rw [hsq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h 2
  have h4 : (1 + w) ^ 2 * (1 / ((1 + w) / 2)) ^ 2 = 4 := by
    field_simp
    norm_num
  have h5 : (1 + w) ^ 2 * Real.exp (1 - w) ≤ 4 := by
    calc (1 + w) ^ 2 * Real.exp (1 - w) ≤ (1 + w) ^ 2 * (1 / ((1 + w) / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = 4 := h4
  have hsplit : Real.exp (-w) = Real.exp (1 - w) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  calc (1 + w) ^ 2 * (Real.exp (1 - w) * Real.exp (-1))
      = ((1 + w) ^ 2 * Real.exp (1 - w)) * Real.exp (-1) := by ring
    _ ≤ 4 * Real.exp (-1) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le

lemma FF_ge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : x ≤ FF x := by
  rw [FF_eq_mul hx.2]
  have h := psi_ge (ww_nonneg hx.1) (ww_le_one x)
  calc x = x * 1 := by ring
    _ ≤ x * ((1 + ww x) ^ 2 * Real.exp (-(ww x))) := mul_le_mul_of_nonneg_left h hx.1

theorem FF_dini {x : ℝ → ℝ} {p T : ℝ} (hp : 0 ≤ p) (hxc : Continuous x)
    (hrange : ∀ s ∈ Icc (0:ℝ) T, x s ∈ Icc (0:ℝ) 1)
    (hd : ∀ t ∈ Ico (0:ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → t + h ≤ T →
      x (t + h) - x t ≤ (-(p * bb (x t)) + ε) * h) :
    ∀ t ∈ Ico (0:ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → t + h ≤ T →
      FF (x (t + h)) - FF (x t) ≤ (-(2 * p * FF (x t)) + ε) * h := by
  intro t ht ε hε
  have hm : x t ∈ Icc (0:ℝ) 1 := hrange t ⟨ht.1, ht.2.le⟩
  have hc : 0 ≤ p * bb (x t) := mul_nonneg hp (bb_nonneg hm.1)
  have hid : 2 * p * FF (x t) = gg (x t) * (p * bb (x t)) := by
    rw [mul_left_comm, gg_mul_bb hm.2]
    ring
  have hη : 0 < ε / (2 * (p * bb (x t) + 1)) := div_pos hε (by linarith)
  have hη2 : ε / (2 * (p * bb (x t) + 1)) * (2 * (p * bb (x t) + 1)) = ε := by
    field_simp
  obtain ⟨κ, hκ, hκg⟩ := Metric.continuousAt_iff.1
    (continuous_gg.continuousAt (x := x t)) _ hη
  obtain ⟨δD, hδD, hD⟩ := hd t ht (ε / 16) (by linarith)
  obtain ⟨δx, hδx, hδxc⟩ := Metric.continuousAt_iff.1
    (hxc.continuousAt (x := t)) κ hκ
  refine ⟨min δD δx, lt_min hδD hδx, ?_⟩
  intro h hh hδ hT
  have hδ1 : h < δD := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : h < δx := lt_of_lt_of_le hδ (min_le_right _ _)
  have hy : x (t + h) ∈ Icc (0:ℝ) 1 := hrange (t + h) ⟨by linarith [ht.1], hT⟩
  have hDh := hD h hh hδ1 hT
  have hxy : |x (t + h) - x t| < κ := by
    have hdist : dist (t + h) t < δx := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]; exact hδ2
    have := hδxc hdist
    rwa [Real.dist_eq] at this
  have hxy' := abs_lt.1 hxy
  obtain ⟨ξ, hξ0, hξκ, hξeq⟩ : ∃ ξ, 0 ≤ ξ ∧ |ξ - x t| < κ ∧
      FF (x (t + h)) - FF (x t) = gg ξ * (x (t + h) - x t) := by
    rcases le_total (x (t + h)) (x t) with hle | hle
    · obtain ⟨ξ, h1, h2, h3⟩ := FF_mvt hy.1 hm.2 hle
      refine ⟨ξ, le_trans hy.1 h1, ?_, by linear_combination (-1 : ℝ) * h3⟩
      rw [abs_lt]; constructor <;> linarith [hxy'.1, hxy'.2]
    · obtain ⟨ξ, h1, h2, h3⟩ := FF_mvt hm.1 hy.2 hle
      refine ⟨ξ, le_trans hm.1 h1, ?_, h3⟩
      rw [abs_lt]; constructor <;> linarith [hxy'.1, hxy'.2]
  have hg8 : gg ξ ≤ 8 := gg_le_eight hξ0
  have hg0 : 0 ≤ gg ξ := gg_nonneg ξ
  have hgξ : gg (x t) - ε / (2 * (p * bb (x t) + 1)) ≤ gg ξ := by
    have := hκg (show dist ξ (x t) < κ by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    have := abs_lt.1 this
    linarith [this.1, this.2]
  have step1 : FF (x (t + h)) - FF (x t) ≤ gg ξ * ((-(p * bb (x t)) + ε / 16) * h) := by
    rw [hξeq]
    exact mul_le_mul_of_nonneg_left hDh hg0
  have e1 : gg ξ * (ε / 16) ≤ 8 * (ε / 16) := mul_le_mul_of_nonneg_right hg8 (by linarith)
  have e2 : (gg (x t) - ε / (2 * (p * bb (x t) + 1))) * (p * bb (x t)) ≤ gg ξ * (p * bb (x t)) :=
    mul_le_mul_of_nonneg_right hgξ hc
  have e3 : ε / (2 * (p * bb (x t) + 1)) * (p * bb (x t)) ≤ ε / 2 := by
    nlinarith [hη2, hη]
  have step2 : gg ξ * (ε / 16 - p * bb (x t)) ≤ -(gg (x t) * (p * bb (x t))) + ε := by
    have a1 : gg ξ * (ε / 16 - p * bb (x t)) = gg ξ * (ε / 16) - gg ξ * (p * bb (x t)) := by ring
    have a2 : (gg (x t) - ε / (2 * (p * bb (x t) + 1))) * (p * bb (x t))
        = gg (x t) * (p * bb (x t)) - ε / (2 * (p * bb (x t) + 1)) * (p * bb (x t)) := by ring
    linarith
  calc FF (x (t + h)) - FF (x t)
      ≤ gg ξ * ((-(p * bb (x t)) + ε / 16) * h) := step1
    _ = (gg ξ * (ε / 16 - p * bb (x t))) * h := by ring
    _ ≤ (-(gg (x t) * (p * bb (x t))) + ε) * h := mul_le_mul_of_nonneg_right step2 hh.le
    _ = (-(2 * p * FF (x t)) + ε) * h := by rw [hid]

theorem FF_decay {x : ℝ → ℝ} {p T : ℝ} (hp : 0 ≤ p) (hxc : Continuous x)
    (hrange : ∀ s ∈ Icc (0:ℝ) T, x s ∈ Icc (0:ℝ) 1)
    (hd : ∀ t ∈ Ico (0:ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → t + h ≤ T →
      x (t + h) - x t ≤ (-(p * bb (x t)) + ε) * h) :
    ∀ t ∈ Icc (0:ℝ) T, FF (x t) ≤ FF (x 0) * Real.exp (-(2 * p) * t) := by
  have hdn := FF_dini hp hxc hrange hd
  have hcont : ContinuousOn (fun t => FF (x t)) (Icc (0:ℝ) T) :=
    (continuous_FF.comp hxc).continuousOn
  have hf' : ∀ t ∈ Ico (0:ℝ) T, ∀ r : ℝ, (fun t => -(2 * p * FF (x t))) t < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * ((fun t => FF (x t)) z - (fun t => FF (x t)) t) < r := by
    intro t ht r hr
    have hr' : -(2 * p * FF (x t)) < r := hr
    obtain ⟨δ, hδ, hδh⟩ := hdn t ht ((r + 2 * p * FF (x t)) / 2) (by linarith)
    have hlt : t < t + min δ (T - t) := by
      have : 0 < min δ (T - t) := lt_min hδ (by linarith [ht.2])
      linarith
    apply Filter.Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    have hzt : 0 < z - t := by linarith [hz.1]
    have hz1 : z - t < δ := by
      have := min_le_left δ (T - t); linarith [hz.2]
    have hz2 : t + (z - t) ≤ T := by
      have := min_le_right δ (T - t); linarith [hz.2]
    have := hδh (z - t) hzt hz1 hz2
    rw [add_sub_cancel] at this
    show (z - t)⁻¹ * (FF (x z) - FF (x t)) < r
    calc (z - t)⁻¹ * (FF (x z) - FF (x t))
        ≤ (z - t)⁻¹ * ((-(2 * p * FF (x t)) + (r + 2 * p * FF (x t)) / 2) * (z - t)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hzt.le)
      _ = -(2 * p * FF (x t)) + (r + 2 * p * FF (x t)) / 2 := by field_simp
      _ < r := by linarith
  have hbound : ∀ t ∈ Ico (0:ℝ) T, (fun t => -(2 * p * FF (x t))) t ≤
      (-(2 * p)) * (fun t => FF (x t)) t + 0 := by
    intro t _
    show -(2 * p * FF (x t)) ≤ -(2 * p) * FF (x t) + 0
    linarith
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => FF (x t))
    (f' := fun t => -(2 * p * FF (x t))) (δ := FF (x 0)) (K := -(2 * p)) (ε := 0)
    (a := 0) (b := T) hcont hf' (le_refl _) hbound
  intro t ht
  have := key t ht
  rw [gronwallBound_ε0] at this
  simpa using this

theorem x_decay {x : ℝ → ℝ} {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T) (hxc : Continuous x)
    (hrange : ∀ s ∈ Icc (0:ℝ) T, x s ∈ Icc (0:ℝ) 1)
    (hd : ∀ t ∈ Ico (0:ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → t + h ≤ T →
      x (t + h) - x t ≤ (-(p * bb (x t)) + ε) * h) :
    ∀ t ∈ Icc (0:ℝ) T,
      x t ≤ x 0 * ((1 + ww (x 0)) ^ 2 * Real.exp (-(ww (x 0)))) * Real.exp (-(2 * p) * t) ∧
      x t ≤ 4 * Real.exp (-1) * x 0 * Real.exp (-(2 * p) * t) := by
  intro t ht
  have hx0 : x 0 ∈ Icc (0:ℝ) 1 := hrange 0 ⟨le_refl 0, hT⟩
  have h1 : x t ≤ x 0 * ((1 + ww (x 0)) ^ 2 * Real.exp (-(ww (x 0)))) * Real.exp (-(2 * p) * t) := by
    calc x t ≤ FF (x t) := FF_ge (hrange t ht)
      _ ≤ FF (x 0) * Real.exp (-(2 * p) * t) := FF_decay hp hxc hrange hd t ht
      _ = x 0 * ((1 + ww (x 0)) ^ 2 * Real.exp (-(ww (x 0)))) * Real.exp (-(2 * p) * t) := by
          rw [FF_eq_mul hx0.2]
  refine ⟨h1, ?_⟩
  have hpsi := psi_le (ww_nonneg hx0.1) (ww_le_one (x 0))
  have hE : 0 ≤ Real.exp (-(2 * p) * t) := (Real.exp_pos _).le
  calc x t ≤ x 0 * ((1 + ww (x 0)) ^ 2 * Real.exp (-(ww (x 0)))) * Real.exp (-(2 * p) * t) := h1
    _ ≤ x 0 * (4 * Real.exp (-1)) * Real.exp (-(2 * p) * t) := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul_of_nonneg_left hpsi hx0.1
    _ = 4 * Real.exp (-1) * x 0 * Real.exp (-(2 * p) * t) := by ring

theorem dini_of_integral {x : ℝ → ℝ} {p T : ℝ} (hp : 0 ≤ p) (hxc : Continuous x)
    (hint : ∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ T →
      x (t + h) - x t ≤ -p * ∫ s in t..(t + h), bb (x s)) :
    ∀ t ∈ Ico (0:ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → t + h ≤ T →
      x (t + h) - x t ≤ (-(p * bb (x t)) + ε) * h := by
  intro t ht ε hε
  have hbc : Continuous (fun s => bb (x s)) := continuous_bb.comp hxc
  have hε' : 0 < ε / (p + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1
    (hbc.continuousAt (x := t)) _ hε'
  refine ⟨δ, hδ, fun h hh hhδ hT => ?_⟩
  have hI : (bb (x t) - ε / (p + 1)) * h ≤ ∫ s in t..(t + h), bb (x s) := by
    have hmono := intervalIntegral.integral_mono_on (a := t) (b := t + h)
      (μ := MeasureTheory.volume) (f := fun _ => bb (x t) - ε / (p + 1))
      (g := fun s => bb (x s)) (by linarith) intervalIntegrable_const
      (hbc.intervalIntegrable _ _) (by
        intro s hs
        have hsd : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have := hδc hsd
        rw [Real.dist_eq] at this
        have := (abs_lt.1 this).1
        show bb (x t) - ε / (p + 1) ≤ bb (x s)
        linarith)
    have hconst : ∫ _ in t..(t + h), (bb (x t) - ε / (p + 1))
        = (bb (x t) - ε / (p + 1)) * h := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
    exact (le_of_eq hconst.symm).trans hmono
  have hpe : p * (ε / (p + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have h1 := hint t h ht.1 hh hT
  have h2 : p * ((bb (x t) - ε / (p + 1)) * h) ≤ p * ∫ s in t..(t + h), bb (x s) :=
    mul_le_mul_of_nonneg_left hI hp
  have h3 : -(p * (∫ s in t..(t + h), bb (x s))) ≤ -(p * ((bb (x t) - ε / (p + 1)) * h)) := by
    linarith
  have h4 : -p * (∫ s in t..(t + h), bb (x s)) = -(p * ∫ s in t..(t + h), bb (x s)) := by ring
  rw [h4] at h1
  have h5 : -(p * ((bb (x t) - ε / (p + 1)) * h))
      = (-(p * bb (x t)) + p * (ε / (p + 1))) * h := by ring
  have h6 : (-(p * bb (x t)) + p * (ε / (p + 1))) * h ≤ (-(p * bb (x t)) + ε) * h :=
    mul_le_mul_of_nonneg_right (by linarith) hh.le
  linarith

#print axioms gg_mul_bb
#print axioms FF_hasDeriv
#print axioms FF_mvt
#print axioms FF_eq_mul
#print axioms psi_ge
#print axioms psi_le
#print axioms FF_ge
#print axioms FF_dini
#print axioms FF_decay
#print axioms x_decay

theorem x_decay_of_integral {x : ℝ → ℝ} {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T) (hxc : Continuous x)
    (hrange : ∀ s ∈ Icc (0:ℝ) T, x s ∈ Icc (0:ℝ) 1)
    (hint : ∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ T →
      x (t + h) - x t ≤ -p * ∫ s in t..(t + h), bb (x s)) :
    ∀ t ∈ Icc (0:ℝ) T,
      x t ≤ x 0 * ((1 + ww (x 0)) ^ 2 * Real.exp (-(ww (x 0)))) * Real.exp (-(2 * p) * t) ∧
      x t ≤ 4 * Real.exp (-1) * x 0 * Real.exp (-(2 * p) * t) :=
  fun t ht => x_decay hp hT hxc hrange (dini_of_integral hp hxc hint) t ht

#print axioms dini_of_integral
#print axioms x_decay_of_integral

end E37P19
