import E37P38_Classical_v3

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Transfer (total)
open scoped BigOperators Real

namespace Jacobs.Geometry.Endpoint

lemma total_nonneg' (f : Field) : 0 ≤ total f :=
  tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_total {f : Field} (h : InHs 2 f) (k : Mode) (a : Fin 3) : ‖f k a‖ ^ 2 ≤ total f := by
  have h1 : ‖f k a‖ ^ 2 ≤ modeE f k :=
    Finset.single_le_sum (f := fun a => ‖f k a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact h1.trans ((Jacobs.Geometry.Transfer.summable_modeE h).le_tsum k
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma nonlin_mode_le {f : Field} (h : InHs 2 f) (hd : DivFree f) (k : Mode) (a : Fin 3) :
    ‖nonlin f k a‖ ≤ 2 * π * (∑ i, |((k i : ℤ) : ℝ)|) * total f := by
  have hs : ∀ i : Fin 3, Summable (fun j : Mode => ‖f j i‖ ^ 2) := fun i =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun j => Finset.single_le_sum (f := fun a => ‖f j a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      (Jacobs.Geometry.Transfer.summable_modeE h)
  have hle : ∀ i : Fin 3, (∑' j : Mode, ‖f j i‖ ^ 2) ≤ total f := fun i =>
    Summable.tsum_le_tsum
      (fun j => Finset.single_le_sum (f := fun a => ‖f j a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      (hs i) (Jacobs.Geometry.Transfer.summable_modeE h)
  have hshift : Summable (fun j : Mode => ‖f (k - j) a‖ ^ 2) := (hs a).comp_injective (sub_right_injective (b := k))
  have hshiftv : (∑' j : Mode, ‖f (k - j) a‖ ^ 2) = ∑' j : Mode, ‖f j a‖ ^ 2 :=
    (Equiv.subLeft k).tsum_eq (fun j : Mode => ‖f j a‖ ^ 2)
  set G : Mode → ℝ := fun j => ∑ i, |((k i : ℤ) : ℝ)| * ((‖f j i‖ ^ 2 + ‖f (k - j) a‖ ^ 2) / 2) with hG
  have hGs : Summable G := by
    refine summable_sum fun i _ => ?_
    exact (((hs i).add hshift).div_const 2).mul_left _
  have hpt : ∀ j : Mode, ‖(∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a‖ ≤ G j := by
    intro j
    have hsum : (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) = ∑ i, f j i * ((k i : ℤ) : ℂ) := by
      have hz : ∑ i, ((j i : ℤ) : ℂ) * f j i = 0 := hd j
      have e : (∑ i, f j i * (((k - j) i : ℤ) : ℂ))
          = (∑ i, f j i * ((k i : ℤ) : ℂ)) - ∑ i, ((j i : ℤ) : ℂ) * f j i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.sub_apply]
        push_cast
        ring
      rw [e, hz, sub_zero]
    rw [hsum, norm_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_intCast]
    have hx := two_mul_le_add_sq ‖f j i‖ ‖f (k - j) a‖
    have hm := mul_le_mul_of_nonneg_left
      (show ‖f j i‖ * ‖f (k - j) a‖ ≤ (‖f j i‖ ^ 2 + ‖f (k - j) a‖ ^ 2) / 2 by linarith)
      (abs_nonneg ((k i : ℤ) : ℝ))
    calc ‖f j i‖ * |((k i : ℤ) : ℝ)| * ‖f (k - j) a‖
        = |((k i : ℤ) : ℝ)| * (‖f j i‖ * ‖f (k - j) a‖) := by ring
      _ ≤ _ := hm
  have hns : Summable (fun j : Mode => ‖(∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hGs
  have hGv : (∑' j, G j) ≤ (∑ i, |((k i : ℤ) : ℝ)|) * total f := by
    have e : (∑' j, G j) = ∑ i, |((k i : ℤ) : ℝ)| * (((∑' j, ‖f j i‖ ^ 2) + ∑' j, ‖f j a‖ ^ 2) / 2) := by
      rw [hG, Summable.tsum_finsetSum (fun i _ => (((hs i).add hshift).div_const 2).mul_left _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tsum_mul_left, tsum_div_const, (hs i).tsum_add hshift, hshiftv]
    rw [e, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith [hle i, hle a]
  have hmain : ‖∑' j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a‖
      ≤ (∑ i, |((k i : ℤ) : ℝ)|) * total f :=
    (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hpt hGs).trans hGv)
  have h2 : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  unfold nonlin
  rw [norm_mul, h2, mul_assoc (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

lemma leray_comp_le (k : Mode) (w : Vec) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ b, ‖w b‖ ≤ C) (a : Fin 3) :
    ‖leray k w a‖ ≤ 2 * C := by
  have h1 : ‖leray k w a‖ ≤ ‖Jacobs.Geometry.Transfer.toE (leray k w)‖ := by
    have h := Finset.single_le_sum (f := fun b => ‖leray k w b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [← Jacobs.Geometry.Transfer.norm_toE_sq] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h
  have h2 : ‖Jacobs.Geometry.Transfer.toE w‖ ≤ 2 * C := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Jacobs.Geometry.Transfer.norm_toE_sq, Fin.sum_univ_three]
    have := pow_le_pow_left₀ (norm_nonneg _) (hw 0) 2
    have := pow_le_pow_left₀ (norm_nonneg _) (hw 1) 2
    have := pow_le_pow_left₀ (norm_nonneg _) (hw 2) 2
    nlinarith
  exact h1.trans ((Jacobs.Geometry.Transfer.norm_leray_le k w).trans h2)

theorem coeff_endpoint {u₀ : Field} (hD : Data u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (k : Mode) (a : Fin 3) :
    ∃ l : ℂ, Tendsto (fun t => u t k a) (𝓝[<] Tstar.toReal) (𝓝 l) := by
  set T := Tstar.toReal with hT
  have hT0 : 0 < T := ENNReal.toReal_pos hmax.pos.ne' htop
  set C : ℝ := 1 * waveSq k * (1 + total u₀) + 2 * (2 * π * (∑ i, |((k i : ℤ) : ℝ)|) * total u₀) with hC
  have hw0 : 0 ≤ waveSq k := OpenObligations.Torus.Energy.waveSq_nn k
  have hC0 : 0 ≤ C := by
    have := total_nonneg' u₀
    have : (0:ℝ) ≤ ∑ i, |((k i : ℤ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have := Real.pi_pos
    rw [hC]; positivity
  have hder : ∀ t ∈ Ioo 0 T, ∃ d : ℂ, HasDerivAt (fun s => u s k a) d t ∧ ‖d‖ ≤ C := by
    intro t ht
    obtain ⟨T', h1, h2⟩ := exists_between ht.2
    have hlt : ENNReal.ofReal T' < Tstar :=
      (ENNReal.ofReal_lt_iff_lt_toReal (ht.1.trans h1).le htop).2 h2
    have hm := hmax.mild T' (ht.1.trans h1).le hlt
    have htI : t ∈ Icc (0:ℝ) T' := ⟨ht.1.le, h1.le⟩
    have c := Jacobs.Geometry.Dissipation.cls_along one_pos hm hD htI
    have htot := Jacobs.Geometry.Dissipation.total_le one_pos hm hD htI
    refine ⟨_, OpenObligations.Torus.Energy.mode_deriv hm k a ⟨ht.1, h1⟩, ?_⟩
    have hu : ‖u t k a‖ ≤ 1 + total u₀ := by
      have h := (sq_le_total c.h2 k a).trans htot
      nlinarith [sq_nonneg (‖u t k a‖ - 1), norm_nonneg (u t k a), total_nonneg' u₀]
    have hn : ‖lerayField (nonlin (u t)) k a‖ ≤ 2 * (2 * π * (∑ i, |((k i : ℤ) : ℝ)|) * total u₀) := by
      have hb : ∀ b, ‖nonlin (u t) k b‖ ≤ 2 * π * (∑ i, |((k i : ℤ) : ℝ)|) * total u₀ := fun b =>
        (nonlin_mode_le c.h2 c.div k b).trans (mul_le_mul_of_nonneg_left htot
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      exact leray_comp_le k _ _ (mul_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (total_nonneg' u₀)) hb a
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 * waveSq k), hC]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) hn
  have hlip : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, ‖u y k a - u x k a‖ ≤ C * ‖y - x‖ := by
    intro x hx y hy
    have hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun s => u s k a) (deriv (fun s => u s k a) t) (Ioo 0 T) t := by
      intro t ht
      obtain ⟨d, hd, -⟩ := hder t ht
      rw [hd.deriv]
      exact hd.hasDerivWithinAt
    have hb : ∀ t ∈ Ioo 0 T, ‖deriv (fun s => u s k a) t‖ ≤ C := by
      intro t ht
      obtain ⟨d, hd, hdC⟩ := hder t ht
      rw [hd.deriv]
      exact hdC
    exact (convex_Ioo 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  set δ := ε / (C + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨(fun t => u t k a) '' (Ioo (max 0 (T - δ)) T), ?_, ?_⟩
  · exact image_mem_map (Ioo_mem_nhdsLT (max_lt hT0 (by linarith)))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx0 : x ∈ Ioo 0 T := ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
    have hy0 : y ∈ Ioo 0 T := ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
    have hxy : ‖x - y‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := (le_max_right _ _).trans_lt hx.1
      have h2 := (le_max_right _ _).trans_lt hy.1
      constructor <;> linarith [hx.2, hy.2]
    rw [dist_eq_norm]
    refine (hlip y hy0 x hx0).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hxy hC0).trans_lt ?_
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

theorem blowup_endpoint {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) :
    ∃ w : Field, (∀ k a, Tendsto (fun t => u t k a) (𝓝[<] Tstar.toReal) (𝓝 (w k a))) ∧
      Summable (modeE w) ∧ total w ≤ total u₀ ∧ w 0 = 0 ∧ DivFree w ∧ IsRealField w ∧
      Tendsto (fun t => gradSq (u t)) (𝓝[<] Tstar.toReal) atTop := by
  set T := Tstar.toReal with hT
  have hT0 : 0 < T := ENNReal.toReal_pos hmax.pos.ne' htop
  choose w hw using fun k a => coeff_endpoint hD hmax htop k a
  have hev : ∀ᶠ t in 𝓝[<] T, Jacobs.Geometry.Interaction.Cls (u t) ∧ total (u t) ≤ total u₀ := by
    filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
    have hlt : ENNReal.ofReal t < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).2 ht.2
    have hm := hmax.mild t ht.1.le hlt
    exact ⟨Jacobs.Geometry.Dissipation.cls_along one_pos hm hD (t := t) ⟨ht.1.le, le_rfl⟩,
      Jacobs.Geometry.Dissipation.total_le one_pos hm hD (t := t) ⟨ht.1.le, le_rfl⟩⟩
  have hfin : ∀ s : Finset Mode, ∑ k ∈ s, modeE w k ≤ total u₀ := by
    intro s
    have ht : Tendsto (fun t => ∑ k ∈ s, modeE (u t) k) (𝓝[<] T) (𝓝 (∑ k ∈ s, modeE w k)) :=
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun a _ => ((hw k a).norm).pow 2
    refine le_of_tendsto ht ?_
    filter_upwards [hev] with t ht'
    exact ((Jacobs.Geometry.Transfer.summable_modeE ht'.1.h2).sum_le_tsum s
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ht'.2
  have hsum : Summable (modeE w) :=
    summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hfin
  refine ⟨w, hw, hsum, hsum.tsum_le_of_sum_le hfin, ?_, ?_, ?_, ?_⟩
  · funext a
    refine tendsto_nhds_unique (hw 0 a) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with t ht'
    rw [ht'.1.mean]
  · intro k
    have ht : Tendsto (fun t => ∑ i, (k i : ℂ) * u t k i) (𝓝[<] T) (𝓝 (∑ i, (k i : ℂ) * w k i)) :=
      tendsto_finsetSum _ fun i _ => (hw k i).const_mul _
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with t ht'
    exact (ht'.1.div k).symm
  · intro k i
    refine tendsto_nhds_unique (hw (-k) i) (((hw k i).star).congr' ?_)
    filter_upwards [hev] with t ht'
    exact (ht'.1.real k i).symm
  · refine tendsto_atTop.2 fun M => ?_
    set δ := 64 * π ^ 2 / 3 / (M ^ 2 + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    filter_upwards [Ioo_mem_nhdsLT (max_lt hT0 (show T - δ < T by linarith))] with t ht
    have ht0 : 0 ≤ t := ((le_max_left _ _).trans_lt ht.1).le
    have htd : T - t < δ := by
      have := (le_max_right _ _).trans_lt ht.1
      linarith
    have hr := Jacobs.Geometry.Agmon.lifespan_rate hD h0 hmax htop ht0 ht.2
    have hg : 0 ≤ gradSq (u t) :=
      tsum_nonneg fun k => mul_nonneg (OpenObligations.Torus.Energy.waveSq_nn k)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (M ^ 2 + 1) * δ = 64 * π ^ 2 / 3 := by
      rw [hδ]
      field_simp
    have h2 : (M ^ 2 + 1) * δ ≤ gradSq (u t) ^ 2 * δ := by
      rw [h1]
      exact hr.trans (mul_le_mul_of_nonneg_left htd.le (sq_nonneg _))
    have h3 : M ^ 2 + 1 ≤ gradSq (u t) ^ 2 := le_of_mul_le_mul_right h2 hδ0
    nlinarith [sq_nonneg (M - gradSq (u t))]

theorem one_endpoint_of_not_statementB (h : ¬ Clay.NavierStokes.StatementB) :
    ∃ u₀ : Field, Data u₀ ∧ ∃ (Tstar : ENNReal) (u : ℝ → Field), Tstar ≠ ⊤ ∧ IsMaximalMild 2 1 u₀ Tstar u ∧
      ∃ w : Field, (∀ k a, Tendsto (fun t => u t k a) (𝓝[<] Tstar.toReal) (𝓝 (w k a))) ∧
        Summable (modeE w) ∧ total w ≤ total u₀ ∧ w 0 = 0 ∧ DivFree w ∧ IsRealField w ∧
        Tendsto (fun t => gradSq (u t)) (𝓝[<] Tstar.toReal) atTop := by
  obtain ⟨u₀, hD, h0, Tstar, u, htop, hmax, -, -⟩ :=
    Jacobs.Geometry.Classical.one_solution_of_not_statementB h
  exact ⟨u₀, hD, Tstar, u, htop, hmax, blowup_endpoint hD h0 hmax htop⟩

end Jacobs.Geometry.Endpoint

#print axioms Jacobs.Geometry.Endpoint.nonlin_mode_le
#print axioms Jacobs.Geometry.Endpoint.coeff_endpoint
#print axioms Jacobs.Geometry.Endpoint.blowup_endpoint
#print axioms Jacobs.Geometry.Endpoint.one_endpoint_of_not_statementB
