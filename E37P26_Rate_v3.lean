import E37P26_Quotient_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open scoped BigOperators Real Topology InnerProductSpace

namespace Jacobs.Geometry.Agmon

lemma grad_pos_along {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u)
    (hD : Data u₀) (h0 : 0 < total u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 < gradSq (u t) := by
  have c := cls_along hν hu hD ht
  have e := energy_never_vanishes hν hu hD h0 t ht
  exact lt_of_lt_of_le (mul_pos (by positivity) e) (total_le_grad c.h2 c.mean)

theorem excess_sharp {f : Field} (c : Cls f) (he : 0 < total f) {ν : Real} (hn : 0 < ν) :
    stretching f - ν * lapSq f ≤ 3 * gradSq f ^ 3 / (256 * π ^ 2 * ν ^ 3) := by
  have G0 := gradSq_nn f
  have H0 : 0 ≤ lapSq f := by rw [← norm_fW f c.h2]; exact sq_nonneg _
  obtain ⟨h, h2⟩ := E37P20.field_any_mean c.h3 c.div c.real
  rw [eng_total c.mean] at h h2
  have D2 : (total f * lapSq f - gradSq f ^ 2) ^ 2 ≤ (total f * lapSq f) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg (gradSq f)]) 2
  have S4 : 9 * π ^ 2 * stretching f ^ 4 ≤ gradSq f ^ 3 * lapSq f ^ 3 := by
    have a := h.trans (mul_le_mul_of_nonneg_left D2 (mul_nonneg (pow_nonneg G0 3) H0))
    have b : total f ^ 2 * (9 * π ^ 2 * stretching f ^ 4) ≤ total f ^ 2 * (gradSq f ^ 3 * lapSq f ^ 3) :=
      le_trans (le_of_eq (by ring)) (a.trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_left b (pow_pos he 2)
  obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt (Real.sqrt (gradSq f)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (Real.sqrt (lapSq f)) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have y0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have g4 : g ^ 4 = gradSq f := by
    rw [hg, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt G0]
  have y4 : y ^ 4 = lapSq f := by
    rw [hy, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt H0]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (3 * π) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have r4 : r ^ 4 = 9 * π ^ 2 := by
    rw [hr, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]; ring
  have le4 : stretching f ^ 4 ≤ (g ^ 3 / r * y ^ 3) ^ 4 := by
    have e : (g ^ 3 / r * y ^ 3) ^ 4 = gradSq f ^ 3 * lapSq f ^ 3 / (9 * π ^ 2) := by
      rw [mul_pow, div_pow, r4, ← g4, ← y4]
      ring
    rw [e, le_div_iff₀ (by positivity), mul_comm]
    exact S4
  have M0 : 0 ≤ g ^ 3 / r * y ^ 3 := by positivity
  have s4 : stretching f ≤ g ^ 3 / r * y ^ 3 := by
    refine (le_abs_self _).trans ?_
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) M0 (show (4:ℕ) ≠ 0 by norm_num)).1 ?_
    rwa [show |stretching f| ^ 4 = stretching f ^ 4 from Even.pow_abs ⟨ 2, rfl ⟩ _]
  have yg := young34 hn (g ^ 3 / r) y
  have M4 : (g ^ 3 / r) ^ 4 = gradSq f ^ 3 / (9 * π ^ 2) := by
    rw [div_pow, r4, ← g4]
    ring
  rw [M4, y4] at yg
  have fin : 27 * (gradSq f ^ 3 / (9 * π ^ 2)) / (256 * ν ^ 3)
      = 3 * gradSq f ^ 3 / (256 * π ^ 2 * ν ^ 3) := by
    have p : π ≠ 0 := Real.pi_ne_zero
    have := hn.ne'
    field_simp
    ring
  rw [fin] at yg
  linarith

theorem inv_sq_lower {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u)
    (hD : Data u₀) (h0 : 0 < total u₀) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ T) :
    (gradSq (u t) ^ 2)⁻¹ - 3 / (64 * π ^ 2 * ν ^ 3) * (s - t) ≤ (gradSq (u s) ^ 2)⁻¹ := by
  have sub : Icc t s ⊆ Icc (0:ℝ) T := Icc_subset_Icc ht hs
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun r => (gradSq (u r) ^ 2)⁻¹ + 3 / (64 * π ^ 2 * ν ^ 3) * r := ⟨_, rfl⟩
  have pos : ∀ r ∈ Icc t s, 0 < gradSq (u r) := fun r hr => grad_pos_along hν hu hD h0 (sub hr)
  have φc : ContinuousOn φ (Icc t s) := by
    rw [hφ]
    refine ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id)
    exact (((gradSq_cont hu).mono sub).pow 2).inv₀ (fun r hr => (pow_pos (pos r hr) 2).ne')
  have mono : MonotoneOn φ (Icc t s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t s) φc
      (f' := fun r => -(2 * gradSq (u r) * (2 * stretching (u r) - 2 * ν * lapSq (u r)))
        / (gradSq (u r) ^ 2) ^ 2 + 3 / (64 * π ^ 2 * ν ^ 3)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have xT : x ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ht hx.1, lt_of_lt_of_le hx.2 hs⟩
      have G0 := pos x (Ioo_subset_Icc_self hx)
      have d := gradSq_deriv hν hu hD xT
      have m := ((d.pow 2).inv (pow_pos G0 2).ne').add ((hasDerivAt_id x).const_mul (3 / (64 * π ^ 2 * ν ^ 3)))
      rw [hφ]
      refine (m.congr_deriv ?_).hasDerivWithinAt
      simp only [Nat.cast_ofNat, Pi.pow_apply]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have xT : x ∈ Icc (0:ℝ) T := sub (Ioo_subset_Icc_self hx)
      have G0 := pos x (Ioo_subset_Icc_self hx)
      have c := cls_along hν hu hD xT
      have ex := excess_sharp c (energy_never_vanishes hν hu hD h0 x xT) hν
      have up : 2 * stretching (u x) - 2 * ν * lapSq (u x) ≤ 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3) := by
        have e : 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3)
            = 2 * (3 * gradSq (u x) ^ 3 / (256 * π ^ 2 * ν ^ 3)) := by ring
        rw [e]; linarith
      have k : 0 ≤ 2 * gradSq (u x) / (gradSq (u x) ^ 2) ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
      have m := mul_le_mul_of_nonneg_left up k
      have r : 2 * gradSq (u x) / (gradSq (u x) ^ 2) ^ 2 * (3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3))
          = 3 / (64 * π ^ 2 * ν ^ 3) := by
        have a := G0.ne'
        have p : π ≠ 0 := Real.pi_ne_zero
        have n := hν.ne'
        field_simp
        ring
      have l : -(2 * gradSq (u x) * (2 * stretching (u x) - 2 * ν * lapSq (u x))) / (gradSq (u x) ^ 2) ^ 2
          = -(2 * gradSq (u x) / (gradSq (u x) ^ 2) ^ 2 * (2 * stretching (u x) - 2 * ν * lapSq (u x))) := by
        ring
      rw [r] at m
      rw [l]
      linarith
  have a := mono ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
  rw [hφ] at a
  simp only at a
  linarith

theorem lifespan_rate {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) (htT : t < Tstar.toReal) :
    64 * π ^ 2 / 3 ≤ gradSq (u t) ^ 2 * (Tstar.toReal - t) := by
  have mild : ∀ s : ℝ, 0 ≤ s → s < Tstar.toReal → MildSolution 2 1 s u₀ u := fun s hs hlt =>
    hmax.mild s hs ((ENNReal.ofReal_lt_iff_lt_toReal hs htop).2 hlt)
  by_contra bad
  have bad' := not_le.1 bad
  have Gt : 0 < gradSq (u t) := grad_pos_along one_pos (mild t ht htT) hD h0 ⟨ht, le_rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / (64 * π ^ 2) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (gradSq (u t) ^ 2)⁻¹ - c * (Tstar.toReal - t) := ⟨_, rfl⟩
  have G2 : 0 < gradSq (u t) ^ 2 := pow_pos Gt 2
  have δ0 : 0 < δ := by
    rw [hδ, sub_pos, ← one_div, lt_div_iff₀ G2]
    have m := mul_lt_mul_of_pos_left bad' c0
    have e : c * (64 * π ^ 2 / 3) = 1 := by
      rw [hc]
      have p : π ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [e] at m
    refine lt_of_eq_of_lt ?_ m
    ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, IsMaxOn (fun s => gradSq (u s)) (Icc 0 t) B ∧ B ∈ Icc (0:ℝ) t := by
    obtain ⟨B, hBm, hBx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) (gradSq_cont (mild t ht htT))
    exact ⟨B, hBx, hBm⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (gradSq (u B)) (Real.sqrt δ⁻¹) := ⟨_, rfl⟩
  have bound : ∀ s : ℝ, 0 ≤ s → s < Tstar.toReal → gradSq (u s) ≤ M := by
    intro s hs hlt
    rcases le_total s t with h | h
    · rw [hM]; exact le_trans (hB.1 ⟨hs, h⟩) (le_max_left _ _)
    have hu := mild s hs hlt
    have a := inv_sq_lower one_pos hu hD h0 ht h le_rfl
    have e3 : (3:ℝ) / (64 * π ^ 2 * 1 ^ 3) = c := by rw [hc]; ring
    rw [e3] at a
    have Gs : 0 < gradSq (u s) := grad_pos_along one_pos hu hD h0 ⟨hs, le_rfl⟩
    have d : δ ≤ (gradSq (u s) ^ 2)⁻¹ := by
      have : c * (s - t) ≤ c * (Tstar.toReal - t) := mul_le_mul_of_nonneg_left (by linarith) c0.le
      linarith
    have inv : gradSq (u s) ^ 2 ≤ δ⁻¹ := by
      have := inv_anti₀ δ0 d
      rwa [inv_inv] at this
    rw [hM]
    exact le_trans (Real.le_sqrt_of_sq_le inv) (le_max_right _ _)
  refine h1_unbounded hD.smooth hD.div hD.real hmax htop
    (Real.sqrt (total u₀ + M / (4 * π ^ 2))) (fun s hs hlt => ?_)
  have hu := mild s hs hlt
  have sI : s ∈ Icc (0:ℝ) s := ⟨hs, le_rfl⟩
  have cl := cls_along one_pos hu hD sI
  unfold hsNorm
  refine Real.sqrt_le_sqrt ?_
  rw [h1_eq cl.h2 cl.mean]
  exact add_le_add (total_le one_pos hu hD sI) (div_le_div_of_nonneg_right (bound s hs hlt) (by positivity))

theorem lifespan_grad_top {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (M : ℝ) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < Tstar.toReal ∧ ∀ t : ℝ, t₀ ≤ t → t < Tstar.toReal → M < gradSq (u t) := by
  have Ts : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = max M 1 := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; exact le_max_right _ _
  have W0 : 0 < W := lt_of_lt_of_le one_pos W1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 64 * π ^ 2 / 3 / (2 * W ^ 2) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  refine ⟨max 0 (Tstar.toReal - g), le_max_left _ _, max_lt Ts (by linarith), fun t ht htT => ?_⟩
  have t0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have gap : Tstar.toReal - t ≤ g := by
    have := le_trans (le_max_right 0 (Tstar.toReal - g)) ht
    linarith
  have r := lifespan_rate hD h0 hmax htop t0 htT
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 htT)
  have Gt : 0 < gradSq (u t) := grad_pos_along one_pos hu hD h0 ⟨t0, le_rfl⟩
  refine lt_of_le_of_lt (show M ≤ W by rw [hW]; exact le_max_left _ _) ?_
  by_contra h
  have h' := not_lt.1 h
  have a : gradSq (u t) ^ 2 * (Tstar.toReal - t) ≤ W ^ 2 * g :=
    mul_le_mul (pow_le_pow_left₀ Gt.le h' 2) gap (by linarith) (sq_nonneg _)
  have b : W ^ 2 * g = 64 * π ^ 2 / 3 / 2 := by
    rw [hg]
    have := W0.ne'
    field_simp
  rw [b] at a
  have c : 0 < 64 * π ^ 2 / 3 := by positivity
  linarith

theorem lifespan_quotient_top {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (M : ℝ) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < Tstar.toReal ∧ ∀ t : ℝ, t₀ ≤ t → t < Tstar.toReal →
      M < gradSq (u t) / total (u t) := by
  obtain ⟨t₀, a, b, c⟩ := lifespan_grad_top hD h0 hmax htop (max M 0 * total u₀)
  refine ⟨t₀, a, b, fun t ht htT => ?_⟩
  have t0 : 0 ≤ t := a.trans ht
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 htT)
  have tI : t ∈ Icc (0:ℝ) t := ⟨t0, le_rfl⟩
  have e := energy_never_vanishes one_pos hu hD h0 t tI
  rw [lt_div_iff₀ e]
  have l1 : M * total (u t) ≤ max M 0 * total u₀ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) e.le)
      (mul_le_mul_of_nonneg_left (total_le one_pos hu hD tI) (le_max_right _ _))
  exact lt_of_le_of_lt l1 (c t ht htT)

theorem high_share {f : Field} (h : InHs 2 f) (he : 0 < total f) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 - θ) * gradSq f
      ≤ ∑' k, if θ * (gradSq f / total f) ≤ waveSq k then waveSq k * modeE f k else 0 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = θ * (gradSq f / total f) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg hθ (div_nonneg (gradSq_nn f) he.le)
  rw [← hκ]
  have sg := summable_grad h
  have nn : ∀ k, 0 ≤ waveSq k * modeE f k := fun k => mul_nonneg (waveSq_nn k) (modeE_nn f k)
  have shi : Summable fun k => if κ ≤ waveSq k then waveSq k * modeE f k else 0 :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp [nn k]) (fun k => by split_ifs <;> simp [nn k]) sg
  have sme := (summable_modeE h).mul_left κ
  have pt : ∀ k, waveSq k * modeE f k ≤ (if κ ≤ waveSq k then waveSq k * modeE f k else 0) + κ * modeE f k := by
    intro k
    split_ifs with hk
    · have := mul_nonneg κ0 (modeE_nn f k); linarith
    · have := mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 hk)) (modeE_nn f k)
      linarith
  have le := Summable.tsum_le_tsum pt sg (shi.add sme)
  rw [shi.tsum_add sme, tsum_mul_left] at le
  have G : ∑' k, waveSq k * modeE f k = gradSq f := rfl
  have E : ∑' k, modeE f k = total f := rfl
  rw [G, E] at le
  have p : κ * total f = θ * gradSq f := by
    rw [hκ]
    have := he.ne'
    field_simp
  rw [p] at le
  linarith

theorem moving_population {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {θ : ℝ} (hθ : 0 < θ) (K : ℝ) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < Tstar.toReal ∧ ∀ t : ℝ, t₀ ≤ t → t < Tstar.toReal →
      (1 - θ) * gradSq (u t) ≤ ∑' k, if K ≤ waveSq k then waveSq k * modeE (u t) k else 0 := by
  obtain ⟨t₀, a, b, c⟩ := lifespan_quotient_top hD h0 hmax htop (K / θ)
  refine ⟨t₀, a, b, fun t ht htT => ?_⟩
  have t0 : 0 ≤ t := a.trans ht
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 htT)
  have tI : t ∈ Icc (0:ℝ) t := ⟨t0, le_rfl⟩
  have cl := cls_along one_pos hu hD tI
  have e := energy_never_vanishes one_pos hu hD h0 t tI
  have big : K ≤ θ * (gradSq (u t) / total (u t)) := by
    have := c t ht htT
    rw [div_lt_iff₀ hθ] at this
    linarith
  refine (high_share cl.h2 e hθ.le).trans ?_
  have sg := summable_grad cl.h2
  have nn : ∀ k, 0 ≤ waveSq k * modeE (u t) k := fun k => mul_nonneg (waveSq_nn k) (modeE_nn (u t) k)
  have s1 : ∀ R : ℝ, Summable fun k => if R ≤ waveSq k then waveSq k * modeE (u t) k else 0 := fun R =>
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp [nn k]) (fun k => by split_ifs <;> simp [nn k]) sg
  refine Summable.tsum_le_tsum (fun k => ?_) (s1 _) (s1 _)
  by_cases h : θ * (gradSq (u t) / total (u t)) ≤ waveSq k
  · rw [if_pos h, if_pos (big.trans h)]
  · rw [if_neg h]
    split_ifs <;> simp [nn k]

end Jacobs.Geometry.Agmon

#print axioms Jacobs.Geometry.Agmon.lifespan_rate
#print axioms Jacobs.Geometry.Agmon.lifespan_grad_top
#print axioms Jacobs.Geometry.Agmon.moving_population
