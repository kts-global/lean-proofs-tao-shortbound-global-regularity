import E37P20_Region_v2
import E37P19_Join_v2

open Set MeasureTheory intervalIntegral
open OpenObligations.Torus OpenObligations.Torus.Energy
open scoped BigOperators Real

namespace E37P20

noncomputable section

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

local notation "Kp" => (2 / 3 * cDir)

lemma Kp_pos : 0 < Kp := by
  have := E37P19J.cDir_pos
  positivity

lemma perp_any_mean {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f ≤ Real.sqrt (Kp * gradSq f) * lapSq f := by
  have h : stretching (noMean f) ≤ Real.sqrt (Kp * gradSq (noMean f)) * lapSq (noMean f) :=
    E37P18.stretching_le_sqrt_perp (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr) (noMean_zero f)
  rwa [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean] at h

lemma centred_any_mean {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f)
    (hx : Kp * gradSq f ≤ 1) :
    stretching f - lapSq f ≤
      -((1 + Real.sqrt (1 - Kp * gradSq f)) / 2 * (4 * Real.pi ^ 2 * gradSq f)) := by
  have h := E37P19J.stretching_centred_perp (noMean_inHs h3) (noMean_divFree hd) (noMean_real hr)
    (noMean_zero f) (by rwa [gradSq_noMean])
  rwa [stretching_noMean h3 hd hr, gradSq_noMean, lapSq_noMean] at h

lemma closed_from (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hsmall : Kp * gradSq (u a) ≤ 1) :
    ∀ t ∈ Icc a T, Kp * gradSq (u t) ≤ 1 := by
  have hK := Kp_pos
  have hTa : 0 ≤ T - a := sub_nonneg.2 ha.2
  have hmaps : ∀ r ∈ Icc (0:ℝ) (T - a), a + r ∈ Icc (0:ℝ) T := fun r hr' =>
    ⟨add_nonneg ha.1 hr'.1, by linarith [hr'.2]⟩
  have hshift : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 T →
      IntervalIntegrable (fun r => f (a + r)) volume 0 (T - a) := by
    intro f hf
    have h1 : IntervalIntegrable f volume a T := hf.mono_set
      (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact ha) Set.right_mem_uIcc)
    have h2 := h1.comp_add_left a
    rwa [sub_self] at h2
  have hcont : ContinuousOn (fun r => gradSq (u (a + r))) (Icc 0 (T - a)) :=
    (gradSq_cont hu).comp (continuous_const.add continuous_id).continuousOn hmaps
  have key := E37P14.barrier_closed (G := fun r => gradSq (u (a + r)))
    (D := fun r => stretching (u (a + r)) - lapSq (u (a + r)))
    (H := fun r => lapSq (u (a + r))) (T := T - a) (K := Kp) hTa hK.le hcont
    (hshift _ (E37P11.D_intervalIntegrable hu hd hr hT))
    (hshift _ (gradient_balance hT one_pos hu hd hr).1)
    (fun r _ => lapSq_nn _)
    (fun s hs' t ht hst => by
      have h := E37P11.gradSq_increment hu hd hr (hmaps s hs').1 (by linarith : a + s ≤ a + t)
        (hmaps t ht).2
      have e := intervalIntegral.integral_comp_add_left
        (fun r => stretching (u r) - lapSq (u r)) (a := s) (b := t) a
      rw [e]
      exact h)
    (fun r hr' => by
      obtain ⟨c1, c2, c3⟩ := field_facts hs hu hd hr (hmaps r hr')
      have h := perp_any_mean c1 c2 c3
      have hx0 : 0 ≤ Kp * gradSq (u (a + r)) := mul_nonneg hK.le (gradSq_nn _)
      have hsq := Real.sq_sqrt hx0
      have h2 : 2 * Real.sqrt (Kp * gradSq (u (a + r))) - 2 ≤ Kp * gradSq (u (a + r)) - 1 := by
        nlinarith [sq_nonneg (Real.sqrt (Kp * gradSq (u (a + r))) - 1)]
      have h3 := mul_le_mul_of_nonneg_right h2 (lapSq_nn (u (a + r)))
      show 2 * (stretching (u (a + r)) - lapSq (u (a + r)))
        ≤ (Kp * gradSq (u (a + r)) - 1) * lapSq (u (a + r))
      linarith)
    (by
      show Kp * gradSq (u (a + 0)) ≤ 1
      rwa [add_zero])
  intro t ht
  have h := key (t - a) ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have e : a + (t - a) = t := by ring
  rwa [e] at h

theorem closed_any_mean (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) (hsmall : Kp * gradSq u₀ ≤ 1) :
    ∀ t ∈ Icc (0:ℝ) T, Kp * gradSq (u t) ≤ 1 :=
  closed_from hs hu hd hr hT ⟨le_rfl, hT⟩ (by rwa [hu.initial])

theorem full_rate_from (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hT : 0 ≤ T) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hsmall : Kp * gradSq (u a) ≤ 1) :
    ∀ t ∈ Icc a T,
      gradSq (u t) ≤ 4 * Real.exp (-1) * gradSq (u a) * Real.exp (-(8 * Real.pi ^ 2) * (t - a)) := by
  intro t ht
  have hK := Kp_pos
  have hTa : 0 ≤ T - a := sub_nonneg.2 ha.2
  have hreg := closed_from hs hu hd hr hT ha hsmall
  generalize hKdef : Kp = K at hK hreg hsmall ⊢
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → ℝ, c = fun s => max a (min (a + s) T) := ⟨_, rfl⟩
  have hc : ∀ s, c s ∈ Icc a T := fun s => by
    rw [hcdef]; exact ⟨le_max_left _ _, max_le ha.2 (min_le_right _ _)⟩
  have hcid : ∀ s ∈ Icc (0:ℝ) (T - a), c s = a + s := fun s hs' => by
    rw [hcdef]
    show max a (min (a + s) T) = a + s
    rw [min_eq_left (by linarith [hs'.2]), max_eq_right (by linarith [hs'.1])]
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ → ℝ, x = fun s => K * gradSq (u (c s)) := ⟨_, rfl⟩
  have hxv : ∀ s ∈ Icc (0:ℝ) (T - a), x s = K * gradSq (u (a + s)) := fun s hs' => by
    rw [hxdef]
    show K * gradSq (u (c s)) = K * gradSq (u (a + s))
    rw [hcid s hs']
  have hsubI : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have hxc : Continuous x := by
    have hcc : Continuous c := by
      rw [hcdef]
      exact continuous_const.max ((continuous_const.add continuous_id).min continuous_const)
    rw [hxdef]
    exact continuous_const.mul ((gradSq_cont hu).comp_continuous hcc (fun s => hsubI (hc s)))
  have hrange : ∀ s ∈ Icc (0:ℝ) (T - a), x s ∈ Icc (0:ℝ) 1 := fun s hs' => by
    rw [hxv s hs']
    exact ⟨mul_nonneg hK.le (gradSq_nn _), hreg _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩⟩
  have hint : ∀ α h : ℝ, 0 ≤ α → 0 < h → α + h ≤ T - a →
      x (α + h) - x α ≤ -(4 * Real.pi ^ 2) * ∫ s in α..(α + h), E37P19.bb (x s) := by
    intro α h hα hh hαT
    have hab : a + α ≤ a + (α + h) := by linarith
    have ham : α ∈ Icc (0:ℝ) (T - a) := ⟨hα, by linarith⟩
    have hbm : α + h ∈ Icc (0:ℝ) (T - a) := ⟨by linarith, hαT⟩
    have haI : a + α ∈ Icc (0:ℝ) T := ⟨add_nonneg ha.1 hα, by linarith [ham.2]⟩
    have hbI : a + (α + h) ∈ Icc (0:ℝ) T := ⟨by linarith [ha.1], by linarith⟩
    have hsub : Set.uIcc (a + α) (a + (α + h)) ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact haI) (by rw [Set.uIcc_of_le hT]; exact hbI)
    have hDi := (E37P11.D_intervalIntegrable hu hd hr hT).mono_set hsub
    have hbi : IntervalIntegrable (fun r => E37P19.bb (x (r - a))) volume (a + α) (a + (α + h)) :=
      (E37P19.continuous_bb.comp (hxc.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hmono : (∫ r in (a + α)..(a + (α + h)), (stretching (u r) - lapSq (u r)))
        ≤ ∫ r in (a + α)..(a + (α + h)), (-(2 * Real.pi ^ 2 / K)) * E37P19.bb (x (r - a)) := by
      refine intervalIntegral.integral_mono_on hab hDi (hbi.const_mul _) (fun r hr' => ?_)
      have hrI : r ∈ Icc (0:ℝ) T := ⟨haI.1.trans hr'.1, hr'.2.trans hbI.2⟩
      have hra : r - a ∈ Icc (0:ℝ) (T - a) := ⟨by linarith [hr'.1], by linarith [hrI.2]⟩
      obtain ⟨c1, c2, c3⟩ := field_facts hs hu hd hr hrI
      have hKr : K * gradSq (u r) ≤ 1 := hreg r ⟨by linarith [hr'.1], hrI.2⟩
      have hb := centred_any_mean c1 c2 c3 (by rw [hKdef]; exact hKr)
      rw [hKdef] at hb
      have e : (-(2 * Real.pi ^ 2 / K)) * E37P19.bb (x (r - a))
          = -((1 + Real.sqrt (1 - K * gradSq (u r))) / 2 * (4 * Real.pi ^ 2 * gradSq (u r))) := by
        have hKne : K ≠ 0 := hK.ne'
        have er : a + (r - a) = r := by ring
        rw [hxv _ hra, er]
        unfold E37P19.bb E37P19.rr
        field_simp
        ring
      rw [e]
      exact hb
    rw [intervalIntegral.integral_const_mul] at hmono
    have ecomp := intervalIntegral.integral_comp_sub_right (fun s => E37P19.bb (x s))
      (a := a + α) (b := a + (α + h)) a
    rw [show a + α - a = α by ring, show a + (α + h) - a = α + h by ring] at ecomp
    rw [ecomp] at hmono
    have hincr := E37P11.gradSq_increment hu hd hr haI.1 hab hbI.2
    have hx' : x (α + h) - x α = K * (gradSq (u (a + (α + h))) - gradSq (u (a + α))) := by
      rw [hxv _ hbm, hxv α ham]; ring
    rw [hx', hincr]
    have h1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK.le)
    have e2 : 2 * K * (-(2 * Real.pi ^ 2 / K) * ∫ s in α..(α + h), E37P19.bb (x s))
        = -(4 * Real.pi ^ 2) * ∫ s in α..(α + h), E37P19.bb (x s) := by
      have hKne : K ≠ 0 := hK.ne'
      field_simp
      ring
    linarith
  have htm : t - a ∈ Icc (0:ℝ) (T - a) := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have key := E37P19.x_decay_of_integral (x := x) (p := 4 * Real.pi ^ 2) (T := T - a)
    (by positivity) hTa hxc hrange hint (t - a) htm
  have h0m : (0:ℝ) ∈ Icc (0:ℝ) (T - a) := ⟨le_rfl, hTa⟩
  have e1 : a + (t - a) = t := by ring
  rw [hxv 0 h0m, hxv _ htm, add_zero, e1] at key
  rw [show -(2 * (4 * Real.pi ^ 2)) = -(8 * Real.pi ^ 2) by ring] at key
  refine le_of_mul_le_mul_left (key.2.trans (le_of_eq ?_)) hK
  ring

theorem eventual_small (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hτ : Kp * eng u₀ / 2 ≤ T) :
    ∃ a ∈ Icc (0:ℝ) (Kp * eng u₀ / 2), Kp * gradSq (u a) ≤ 1 := by
  have hK := Kp_pos
  have he0 := eng_nonneg u₀
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = Kp * eng u₀ / 2 := ⟨_, rfl⟩
  rw [← hτdef] at hτ ⊢
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  have hT : 0 ≤ T := hτ0.trans hτ
  rcases eq_or_lt_of_le hτ0 with h | hτp
  · have hez : eng u₀ = 0 := by
      rcases eq_or_lt_of_le he0 with h' | h'
      · exact h'.symm
      · have : 0 < τ := by rw [hτdef]; positivity
        linarith
    have h3 : InHs 3 u₀ := hs 3
    have hGH := (field_any_mean h3 hd hr).2
    rw [hez, zero_mul] at hGH
    have hG : gradSq u₀ = 0 := by
      have := sq_nonneg (gradSq u₀)
      exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.1 (le_antisymm hGH this)
    refine ⟨0, ⟨le_rfl, hτ0⟩, ?_⟩
    rw [hu.initial, hG, mul_zero]
    exact zero_le_one
  · have hsub : Icc (0:ℝ) τ ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hτ
    have hgc : ContinuousOn (fun r => gradSq (u r)) (Icc 0 τ) := (gradSq_cont hu).mono hsub
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hτ0) hgc
    refine ⟨a, ha, ?_⟩
    have hτI : τ ∈ Icc (0:ℝ) T := ⟨hτ0, hτ⟩
    have hen := energy_at hu hd hr hT hτI
    have heτ := eng_nonneg (u τ)
    have hI : (∫ r in (0:ℝ)..τ, gradSq (u r)) ≤ eng u₀ / 2 := by linarith
    have hlow : (∫ _r in (0:ℝ)..τ, gradSq (u a)) ≤ ∫ r in (0:ℝ)..τ, gradSq (u r) :=
      intervalIntegral.integral_mono_on hτ0 intervalIntegrable_const
        (hgc.intervalIntegrable_of_Icc hτ0) (fun r hr' => isMinOn_iff.1 hmin r hr')
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    have h1 := hlow.trans hI
    have h2 : τ * (Kp * gradSq (u a)) ≤ τ * 1 := by
      have h3 := mul_le_mul_of_nonneg_left h1 hK.le
      have e : Kp * (eng u₀ / 2) = τ := by rw [hτdef]; ring
      rw [e] at h3
      linarith
    exact le_of_mul_le_mul_left h2 hτp

theorem eventual_decay (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (hτ : Kp * eng u₀ / 2 ≤ T) :
    ∀ t ∈ Icc (Kp * eng u₀ / 2) T,
      gradSq (u t) ≤ 4 * Real.exp (-1) * (1 / Kp) *
        Real.exp (-(8 * Real.pi ^ 2) * (t - Kp * eng u₀ / 2)) := by
  intro t ht
  have hK := Kp_pos
  have he0 := eng_nonneg u₀
  have hτ0 : 0 ≤ Kp * eng u₀ / 2 := by positivity
  have hT : 0 ≤ T := hτ0.trans hτ
  obtain ⟨a, ha, hsm⟩ := eventual_small hs hu hd hr hτ
  have haI : a ∈ Icc (0:ℝ) T := ⟨ha.1, ha.2.trans hτ⟩
  have h := full_rate_from hs hu hd hr hT haI hsm t ⟨ha.2.trans ht.1, ht.2⟩
  have hGa : gradSq (u a) ≤ 1 / Kp := by
    rw [le_div_iff₀ hK, mul_comm]
    exact hsm
  have hex : Real.exp (-(8 * Real.pi ^ 2) * (t - a))
      ≤ Real.exp (-(8 * Real.pi ^ 2) * (t - Kp * eng u₀ / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have hπ : 0 ≤ 8 * Real.pi ^ 2 := by positivity
    nlinarith [mul_nonneg hπ (sub_nonneg.2 ha.2)]
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hGa (by positivity)) hex
    (Real.exp_pos _).le ?_)
  exact mul_nonneg (by positivity) (div_nonneg zero_le_one hK.le)

theorem shortBound_below (ρ : ℝ) (hρ : ρ ^ 2 < 12) :
    ∃ C : ℝ, ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ → hsNorm 1 u₀ ≤ ρ →
      ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ C := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ρ ^ 2 := ⟨_, rfl⟩
  refine ⟨Real.sqrt (B + B * Real.exp (3 * B ^ 2 / (512 * (1 - Real.sqrt (B / 12))))), ?_⟩
  intro u₀ hs hd hr hR T hT u hu
  have hsq : hsNormSq 1 u₀ ≤ B := by
    have h1 : Real.sqrt (hsNormSq 1 u₀) ≤ ρ := hR
    have h0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans h1
    rw [hB]
    exact (Real.sqrt_le_left h0).1 h1
  have hB12 : B < 12 := hB ▸ hρ
  have hg := gradSq_bound_radius hs hu hd hr hT hsq hB12 T ⟨hT, le_rfl⟩
  have hTI : T ∈ Icc (0:ℝ) T := ⟨hT, le_rfl⟩
  have h2 : InHs 2 (u T) := hu.inHs T hTI
  have h1' : InHs 1 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h2
  have h0' : InHs 0 (u T) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h2
  have hsplit := (h1_split h1' h0').2
  have hsplit0 := (h1_split (hs 1) (hs 0)).2
  have hen := (energy_identity hT one_pos hu hd hr).2
  have hI : 0 ≤ ∫ t in (0:ℝ)..T, gradSq (u t) :=
    intervalIntegral.integral_nonneg hT (fun t _ => gradSq_nn _)
  have hg0 : 0 ≤ gradSq u₀ / (4 * π ^ 2) := div_nonneg (gradSq_nn _) (by positivity)
  have hpi : (0:ℝ) < 4 * π ^ 2 := by positivity
  have hg4 : gradSq (u T) / (4 * π ^ 2)
      ≤ B * Real.exp (3 * B ^ 2 / (512 * (1 - Real.sqrt (B / 12)))) := by
    rw [div_le_iff₀ hpi]
    linarith
  have hfin : hsNormSq 1 (u T) ≤ B + B * Real.exp (3 * B ^ 2 / (512 * (1 - Real.sqrt (B / 12)))) := by
    linarith
  unfold hsNorm
  exact Real.sqrt_le_sqrt hfin

end

end E37P20

#print axioms E37P20.closed_any_mean
#print axioms E37P20.full_rate_from
#print axioms E37P20.eventual_small
#print axioms E37P20.eventual_decay
#print axioms E37P20.shortBound_below
