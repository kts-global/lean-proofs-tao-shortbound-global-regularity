import E37P29_Preserve_v2
import E37P24_JacobsResidual_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction
open scoped Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Dissipation

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u w b : F)

theorem shape_split (he : ‖u‖ ^ 2 ≠ 0) (hb : rin u b = 0) (hg : gap u w ≠ 0) (ν : ℝ) :
    (((‖u‖)⁻¹ : ℝ) : ℂ) • (-((ν : ℂ) • w) - b) - (((-(ν * rin u w)) / ‖u‖ ^ 3 : ℝ) : ℂ) • u
        = (((‖u‖ ^ 2 * stretch w b / gap u w - ν) / ‖u‖ : ℝ) : ℂ) • zed u w
          - (((‖u‖)⁻¹ : ℝ) : ℂ) • hidden u w b
    ∧ ‖(((‖u‖)⁻¹ : ℝ) : ℂ) • (-((ν : ℂ) • w) - b) - (((-(ν * rin u w)) / ‖u‖ ^ 3 : ℝ) : ℂ) • u‖ ^ 2
        = (2 * (‖u‖ ^ 2 * stretch w b - ν * gap u w) / (‖u‖ ^ 2) ^ 2) ^ 2 / (4 * (gap u w / (‖u‖ ^ 2) ^ 2))
          + ‖hidden u w b‖ ^ 2 / ‖u‖ ^ 2 := by
  have n0 : ‖u‖ ≠ 0 := fun h => he (by rw [h]; ring)
  have part : (((‖u‖)⁻¹ : ℝ) : ℂ) • (-((ν : ℂ) • w) - b) - (((-(ν * rin u w)) / ‖u‖ ^ 3 : ℝ) : ℂ) • u
      = (((‖u‖ ^ 2 * stretch w b / gap u w - ν) / ‖u‖ : ℝ) : ℂ) • zed u w
          - (((‖u‖)⁻¹ : ℝ) : ℂ) • hidden u w b := by
    rw [derivative_parts u w b ν]
    have c1 : ((((‖u‖)⁻¹ : ℝ)) : ℂ) * ((-(ν * rin u w / ‖u‖ ^ 2) : ℝ) : ℂ)
        = (((-(ν * rin u w)) / ‖u‖ ^ 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have c2 : ((((‖u‖)⁻¹ : ℝ)) : ℂ) * ((‖u‖ ^ 2 * stretch w b / gap u w - ν : ℝ) : ℂ)
        = (((‖u‖ ^ 2 * stretch w b / gap u w - ν) / ‖u‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, inv_mul_eq_div]
    rw [smul_sub, smul_add, smul_smul, smul_smul, c1, c2]
    abel
  refine ⟨part, ?_⟩
  have o : rin (zed u w) (hidden u w b) = 0 := rin_zed_hidden u w b he hb hg
  rw [part, norm_sub_sq', norm_smul_sq, norm_smul_sq, rin_smul_left, rin_smul_right, o,
    norm_zed_sq u w he]
  field_simp
  ring

lemma rate_sign {e G H S ν : ℝ} (he : e ≠ 0) :
    2 * (e * S - ν * (e * H) - ν * G ^ 2)
      = e ^ 2 * (2 * (e * S - ν * (e * H - G ^ 2)) / e ^ 2 - 4 * ν * (G / e) ^ 2) := by
  field_simp
  ring

lemma increase_forces_speed {e G H S ν : ℝ} (he : 0 < e) (hν : 0 ≤ ν) (hD : 0 < e * H - G ^ 2)
    (hinc : 4 * ν * (G / e) ^ 2 < 2 * (e * S - ν * (e * H - G ^ 2)) / e ^ 2) :
    4 * ν ^ 2 * (G / e) ^ 2 / ((e * H - G ^ 2) / G ^ 2)
      ≤ (2 * (e * S - ν * (e * H - G ^ 2)) / e ^ 2) ^ 2 / (4 * ((e * H - G ^ 2) / e ^ 2)) := by
  have h0 : 0 ≤ 4 * ν * (G / e) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hsq := mul_self_le_mul_self h0 hinc.le
  have den : (0:ℝ) < 4 * ((e * H - G ^ 2) / e ^ 2) := by positivity
  have lhs : 4 * ν ^ 2 * (G / e) ^ 2 / ((e * H - G ^ 2) / G ^ 2)
      = (4 * ν * (G / e) ^ 2) * (4 * ν * (G / e) ^ 2) / (4 * ((e * H - G ^ 2) / e ^ 2)) := by
    by_cases hG : G = 0
    · rw [hG]; simp
    have := hD.ne'
    have := he.ne'
    field_simp
  rw [lhs, pow_two (2 * (e * S - ν * (e * H - G ^ 2)) / e ^ 2)]
  exact div_le_div_of_nonneg_right hsq den.le

end Abstract

lemma mild_horizon {s ν T T' : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution s ν T u₀ u) (h : T' ≤ T) :
    MildSolution s ν T' u₀ u :=
  { initial := hu.initial
    inHs := fun t ht => hu.inHs t ⟨ht.1, ht.2.trans h⟩
    continuous := fun t ht ε hε => by
      obtain ⟨δ, hδ, H⟩ := hu.continuous t ⟨ht.1, ht.2.trans h⟩ ε hε
      exact ⟨δ, hδ, fun t' ht' => H t' ⟨ht'.1, ht'.2.trans h⟩⟩
    duhamel := fun t ht => hu.duhamel t ⟨ht.1, ht.2.trans h⟩ }

lemma total_nn (f : Field) : 0 ≤ total f := tsum_nonneg fun k => modeE_nn f k

lemma total_eq_hs0 {f : Field} (h : InHs 0 f) (h0 : f 0 = 0) : total f = hsNormSq 0 f := by
  have e1 : noMean f = f := by
    funext k a
    unfold noMean
    split_ifs with hk
    · rw [hk, h0]; rfl
    · rfl
  have e2 := E37P20.eng_eq h
  have e3 : modeE f 0 = 0 := by unfold modeE; rw [h0]; simp
  unfold E37P20.eng at e2
  rw [e1, e3, sub_zero] at e2
  exact e2

lemma coeff_cont {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun t => u t k a) (Icc 0 T) := by
  have pt : ∀ g : Field, InHs 2 g → ‖g k a‖ ^ 2 ≤ hsNormSq 2 g := by
    intro g hg
    have w1 : (1:ℝ) ≤ weight 2 k ^ 2 := by
      rw [w2]
      have : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _
      exact one_le_pow₀ (by linarith)
    have s1 : ‖g k a‖ ^ 2 ≤ hsNormSqS 2 (fun k => g k a) := by
      refine le_trans ?_ ((hg a).le_tsum k (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      exact le_mul_of_one_le_left (sq_nonneg _) w1
    refine s1.trans ?_
    exact Finset.single_le_sum (f := fun i => hsNormSqS 2 (fun k => g k i))
      (fun i _ => tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ a)
  have subH : ∀ f g : Field, InHs 2 f → InHs 2 g → InHs 2 (f - g) := by
    intro f g hf hg i
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun j => ?_)
      (((hf i).mul_left 2).add ((hg i).mul_left 2))
    have t : ‖(f - g) j i‖ ≤ ‖f j i‖ + ‖g j i‖ := norm_sub_le (f j i) (g j i)
    have q : ‖(f - g) j i‖ ^ 2 ≤ 2 * ‖f j i‖ ^ 2 + 2 * ‖g j i‖ ^ 2 := by
      nlinarith [norm_nonneg ((f - g) j i), sq_nonneg (‖f j i‖ - ‖g j i‖)]
    nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg (weight 2 j))]
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨δ, hδ, H⟩ := hu.continuous b hb (ε ^ 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hd => ?_⟩
  have h1 := H t ht (by rwa [Real.dist_eq] at hd)
  have h2 := (pt _ (subH _ _ (hu.inHs t ht) (hu.inHs b hb))).trans_lt h1
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

lemma ftc_at {g : ℝ → ℝ} {T t : ℝ} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => ∫ τ in (0:ℝ)..s, g τ) (g t) t := by
  have hi : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  exact intervalIntegral.integral_hasDerivAt_right hi hm (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))

section Solution

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

structure Data (u₀ : Field) : Prop where
  smooth : ∀ r, InHs r u₀
  div : DivFree u₀
  real : IsRealField u₀
  mean : u₀ 0 = 0

lemma cls_along (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Cls (u t) := by
  refine ⟨?_, Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hD.div t ht,
    Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu hD.real t ht,
    mean_zero_along hu hD.mean ht⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, hu.initial]
    exact hD.smooth 3
  · exact OpenObligations.Torus.Smooth.K6_smoothing 2 ν T (by norm_num) hν u₀ u hu 3 t ⟨h, ht.2⟩

lemma energy_along (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    total (u t) = total u₀ - 2 * ν * ∫ s in (0:ℝ)..t, gradSq (u s) := by
  have h := (energy_identity ht.1 hν (mild_horizon hu ht.2) hD.div hD.real).2
  have c := cls_along hν hu hD ht
  rw [← total_eq_hs0 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 3) c.h3) c.mean,
    ← total_eq_hs0 (hD.smooth 0) hD.mean] at h
  linarith

lemma total_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun t => total (u t)) (Icc 0 T) := by
  have hgi := (gradSq_cont hu).intervalIntegrable_of_Icc (μ := volume) hT
  have h1 := intervalIntegral.continuousOn_primitive_interval' hgi
    (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
  rw [Set.uIcc_of_le hT] at h1
  exact (continuousOn_const.sub (continuousOn_const.mul h1)).congr
    (fun t ht => energy_along hν hu hD ht)

lemma total_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    total (u t) ≤ total u₀ := by
  rw [energy_along hν hu hD ht]
  have : 0 ≤ ∫ s in (0:ℝ)..t, gradSq (u s) :=
    intervalIntegral.integral_nonneg ht.1 (fun s _ => gradSq_nn _)
  have := mul_nonneg (by linarith : (0:ℝ) ≤ 2 * ν) this
  linarith

lemma interaction_uniform (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) T, ∑' k, ∑ a, ‖nonlin (u t) k a‖ ^ 2 ≤ M := by
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn (gradSq_cont hu)
  obtain ⟨H0, hH0⟩ := isCompact_Icc.exists_bound_of_continuousOn (lapSq_cont hu)
  obtain ⟨m1, hm1⟩ : ∃ m1 : ℝ, m1 = total u₀ + |G0| / (4 * π ^ 2) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2 : ℝ, m2 = |H0| / (16 * π ^ 4) + 2 * m1 := ⟨_, rfl⟩
  have K0n : 0 ≤ OpenObligations.Torus.NC.K0 2 := by
    unfold OpenObligations.Torus.NC.K0
    refine tsum_nonneg fun k => Real.rpow_nonneg ?_ _
    have : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have m1n : 0 ≤ m1 := hm1 ▸ add_nonneg (total_nn _) (div_nonneg (abs_nonneg _) (by positivity))
  have m2n : 0 ≤ m2 := hm2 ▸ add_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (by linarith)
  refine ⟨4 * π ^ 2 * (3 * OpenObligations.Torus.NC.K0 2 * m2) * m1,
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) K0n) m2n)) m1n,
    fun t ht => ?_⟩
  have c := cls_along hν hu hD ht
  have h2 : InHs 2 (u t) := c.h2
  have h1 : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h2
  have h0 : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h2
  have e0 : hsNormSq 0 (u t) ≤ total u₀ := by
    rw [← total_eq_hs0 h0 c.mean]
    exact total_le hν hu hD ht
  have e0n : 0 ≤ hsNormSq 0 (u t) := by
    rw [← total_eq_hs0 h0 c.mean]
    exact total_nn _
  have s1 := (h1_split h1 h0).2
  have g : gradSq (u t) ≤ |G0| := le_trans ((le_abs_self _).trans (hG0 t ht)) (le_abs_self _)
  have l : lapSq (u t) ≤ |H0| := le_trans ((le_abs_self _).trans (hH0 t ht)) (le_abs_self _)
  have hs1 : hsNormSq 1 (u t) ≤ m1 := by
    rw [s1, hm1]
    exact add_le_add e0 (div_le_div_of_nonneg_right g (by positivity))
  have hs1n : 0 ≤ hsNormSq 1 (u t) := by
    rw [s1]
    exact add_nonneg e0n (div_nonneg (gradSq_nn _) (by positivity))
  have hs2 : hsNormSq 2 (u t) ≤ m2 := by
    have e := (lap_split h2).tsum_eq
    have e' : lapSq (u t) = 16 * π ^ 4 * (hsNormSq 2 (u t) - 2 * hsNormSq 1 (u t) + hsNormSq 0 (u t)) := e
    have p : (0:ℝ) < 16 * π ^ 4 := by positivity
    have d : hsNormSq 2 (u t) - 2 * hsNormSq 1 (u t) + hsNormSq 0 (u t) ≤ |H0| / (16 * π ^ 4) := by
      rw [le_div_iff₀ p, mul_comm, ← e']
      exact l
    rw [hm2]
    linarith
  have P := (OpenObligations.Torus.NC.P_bound 2 (by norm_num) (u t) h2).2
  have N := (nonlin_l2 h2).2
  have P' : (∑' j, OpenObligations.Torus.Fidelity.Acomp (u t) j) ^ 2 ≤ 3 * OpenObligations.Torus.NC.K0 2 * m2 :=
    P.trans (mul_le_mul_of_nonneg_left hs2 (mul_nonneg (by norm_num) K0n))
  refine N.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left P' (by positivity)) hs1 hs1n
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) K0n) m2n))

theorem stretching_continuous (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun t => stretching (u t)) (Icc 0 T) := by
  obtain ⟨M, M0, hM⟩ := interaction_uniform hν hu hD
  obtain ⟨L, hL⟩ : ∃ L : Finset Mode → ℝ → ℝ, L = fun s t => ∑ k ∈ s, waveSq k ^ 2 * modeE (u t) k := ⟨_, rfl⟩
  have modeC : ∀ k, ContinuousOn (fun t => modeE (u t) k) (Icc 0 T) := by
    intro k
    unfold modeE
    exact continuousOn_finsetSum _ fun a _ => ((coeff_cont hu k a).norm).pow 2
  have dini : TendstoUniformlyOn L (fun t => lapSq (u t)) atTop (Icc 0 T) := by
    refine Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun s => ?_) (fun t _ => ?_)
      (lapSq_cont hu) (fun t ht => ?_)
    · rw [hL]
      exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (modeC k)
    · rw [hL]
      intro s1 s2 h
      exact Finset.sum_le_sum_of_subset_of_nonneg h fun k _ _ => mul_nonneg (sq_nonneg _) (modeE_nn _ _)
    · rw [hL]
      exact (summable_lap (cls_along hν hu hD ht).h2).hasSum
  have main : TendstoUniformlyOn (fun s t => -∑ k ∈ s, waveSq k * transfer (u t) k)
      (fun t => stretching (u t)) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (M + 1) / ε := ⟨_, rfl⟩
    have c0 : 0 < c := hc ▸ div_pos (by linarith) hε
    have ev := (Metric.tendstoUniformlyOn_iff.1 dini) (ε / c) (div_pos hε c0)
    filter_upwards [ev] with s hs t ht
    have cl := cls_along hν hu hD ht
    have h2 := cl.h2
    have surv := stretching_survives cl.h3 cl.div cl.real
    have lapS : Summable fun k => waveSq k ^ 2 * modeE (u t) k := summable_lap h2
    have nS : Summable fun k => ∑ a, ‖nonlin (u t) k a‖ ^ 2 := (nonlin_l2 h2).1
    obtain ⟨g, hg⟩ : ∃ g : Mode → ℝ, g = fun k => c / 2 * (waveSq k ^ 2 * modeE (u t) k)
        + 1 / (2 * c) * ∑ a, ‖nonlin (u t) k a‖ ^ 2 := ⟨_, rfl⟩
    have gS : Summable g := by rw [hg]; exact (lapS.mul_left _).add (nS.mul_left _)
    have pt : ∀ k, ‖waveSq k * transfer (u t) k‖ ≤ g k := by
      intro k
      have hw := waveSq_nn k
      have e1 : ‖waveSq k * transfer (u t) k‖ = waveSq k * |transfer (u t) k| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw]
      have e2 : |transfer (u t) k| ≤ ∑ a, ‖u t k a‖ * ‖nonlin (u t) k a‖ := by
        unfold transfer
        calc |(∑ a, star (u t k a) * nonlin (u t) k a).re|
              ≤ ‖∑ a, star (u t k a) * nonlin (u t) k a‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ a, ‖star (u t k a) * nonlin (u t) k a‖ := norm_sum_le _ _
          _ = ∑ a, ‖u t k a‖ * ‖nonlin (u t) k a‖ :=
              Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star]
      rw [e1, hg]
      calc waveSq k * |transfer (u t) k|
            ≤ waveSq k * ∑ a, ‖u t k a‖ * ‖nonlin (u t) k a‖ := mul_le_mul_of_nonneg_left e2 hw
        _ = ∑ a, (waveSq k * ‖u t k a‖) * ‖nonlin (u t) k a‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a, (c / 2 * (waveSq k * ‖u t k a‖) ^ 2 + 1 / (2 * c) * ‖nonlin (u t) k a‖ ^ 2) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have q := sq_nonneg (c * (waveSq k * ‖u t k a‖) - ‖nonlin (u t) k a‖)
            have e : c / 2 * (waveSq k * ‖u t k a‖) ^ 2 + 1 / (2 * c) * ‖nonlin (u t) k a‖ ^ 2
                - (waveSq k * ‖u t k a‖) * ‖nonlin (u t) k a‖
                = (c * (waveSq k * ‖u t k a‖) - ‖nonlin (u t) k a‖) ^ 2 / (2 * c) := by
              field_simp
              ring
            have : 0 ≤ (c * (waveSq k * ‖u t k a‖) - ‖nonlin (u t) k a‖) ^ 2 / (2 * c) :=
              div_nonneg q (by linarith)
            linarith
        _ = c / 2 * (waveSq k ^ 2 * modeE (u t) k) + 1 / (2 * c) * ∑ a, ‖nonlin (u t) k a‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2
            unfold modeE
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
    have split_f := surv.summable.sum_add_tsum_subtype_compl s
    have split_g := gS.sum_add_tsum_subtype_compl s
    have tail : ‖∑' x : { x // x ∉ s }, waveSq x.1 * transfer (u t) x.1‖ ≤ ∑' x : { x // x ∉ s }, g x.1 :=
      tsum_of_norm_bounded (gS.subtype _).hasSum fun x => pt x.1
    have gsum : ∑' k, g k = c / 2 * lapSq (u t) + 1 / (2 * c) * ∑' k, ∑ a, ‖nonlin (u t) k a‖ ^ 2 := by
      rw [hg, (lapS.mul_left _).tsum_add (nS.mul_left _), tsum_mul_left, tsum_mul_left]
      rfl
    have gfin : ∑ k ∈ s, g k = c / 2 * L s t + 1 / (2 * c) * ∑ k ∈ s, ∑ a, ‖nonlin (u t) k a‖ ^ 2 := by
      rw [hg, hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have nfin : 0 ≤ ∑ k ∈ s, ∑ a, ‖nonlin (u t) k a‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    have hd := hs t ht
    rw [Real.dist_eq] at hd
    have hd' : lapSq (u t) - L s t < ε / c := lt_of_le_of_lt (le_abs_self _) hd
    have bound : ∑' x : { x // x ∉ s }, g x.1 < ε := by
      have e : ∑' x : { x // x ∉ s }, g x.1 = ∑' k, g k - ∑ k ∈ s, g k := by linarith
      rw [e, gsum, gfin]
      have a1 : c / 2 * (lapSq (u t) - L s t) ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left hd'.le (by linarith : (0:ℝ) ≤ c / 2)
        have e2 : c / 2 * (ε / c) = ε / 2 := by field_simp
        linarith
      have a2 : 1 / (2 * c) * (∑' k, ∑ a, ‖nonlin (u t) k a‖ ^ 2) < ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hM t ht) (show (0:ℝ) ≤ 1 / (2 * c) by positivity)
        have h2' : 1 / (2 * c) * M < ε / 2 := by
          have e3 : 1 / (2 * c) * M = ε / 2 * (M / (M + 1)) := by
            rw [hc]
            have : M + 1 ≠ 0 := by linarith
            have := hε.ne'
            field_simp
          rw [e3]
          have : M / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
          nlinarith
        linarith
      have a3 : 0 ≤ 1 / (2 * c) * ∑ k ∈ s, ∑ a, ‖nonlin (u t) k a‖ ^ 2 :=
        mul_nonneg (by positivity) nfin
      linarith
    have S : stretching (u t) = -∑' k, waveSq k * transfer (u t) k := by rw [surv.tsum_eq, neg_neg]
    rw [dist_eq_norm, S]
    have e : -∑' k, waveSq k * transfer (u t) k - -∑ k ∈ s, waveSq k * transfer (u t) k
        = -∑' x : { x // x ∉ s }, waveSq x.1 * transfer (u t) x.1 := by
      rw [← split_f]; ring
    rw [e, norm_neg]
    exact lt_of_le_of_lt tail bound
  refine main.continuousOn (Frequently.of_forall fun s => ?_)
  exact (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (transfer_cont hT hu k)).neg

lemma total_deriv (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => total (u s)) (-(2 * ν * gradSq (u t))) t := by
  have h := ((ftc_at (gradSq_cont hu) ht).const_mul (2 * ν)).const_sub (total u₀)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact energy_along hν hu hD (Ioo_subset_Icc_self hs)

lemma gradSq_deriv (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => gradSq (u s)) (2 * stretching (u t) - 2 * ν * lapSq (u t)) t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  have h := (((ftc_at (stretching_continuous hν hu hD hT) ht).const_mul 2).const_add (gradSq u₀)).sub
    ((ftc_at (lapSq_cont hu) ht).const_mul (2 * ν))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have b := (gradient_balance hs.1.le hν (mild_horizon hu hs.2.le) hD.div hD.real).2.2
  simp only [Pi.sub_apply]
  linarith

lemma D_nn {f : Field} (c : Cls f) : 0 ≤ D f := by
  by_cases h : total f = 0
  · have z : ∀ k, modeE f k = 0 := by
      intro k
      have le := (summable_modeE c.h2).le_tsum k (fun j _ => modeE_nn f j)
      have : total f = ∑' k, modeE f k := rfl
      exact le_antisymm (by linarith) (modeE_nn f k)
    have g : gradSq f = 0 := by unfold gradSq; simp [z]
    unfold D
    rw [h, g]
    simp
  have g := gap_nonneg (fU f c.h2) (fW f c.h2) (by rwa [norm_fU])
  rwa [gap_field f c] at g

lemma aligned_le {f : Field} (c : Cls f) (he : 0 < total f) :
    stretching f ^ 2 / D f ≤ (∑' k, ∑ a, ‖nonlin f k a‖ ^ 2) / total f := by
  have N0 : 0 ≤ ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2 := tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  rcases eq_or_lt_of_le (D_nn c) with h | h
  · rw [← h, div_zero]
    exact div_nonneg N0 he.le
  rw [div_le_div_iff₀ h he]
  have v := field_residual_variance c he.ne'
  have B := norm_fB_le f c.h2
  have W := mul_nonneg h.le (sq_nonneg ‖Wf f c‖)
  have := mul_le_mul_of_nonneg_left B h.le
  nlinarith

lemma scale_alg {e S d ν : ℝ} (he : 0 < e) (hν : 0 < ν) (hd : 0 ≤ d) (hS : d = 0 → S = 0) :
    2 * (e * S - ν * d) / e ^ 2 ≤ S ^ 2 / (2 * ν * d) := by
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h, hS h.symm]
    simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (e * S - 2 * ν * d)]

lemma scale_deriv (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T)
    (he : 0 < total (u t)) :
    HasDerivAt (fun s => gradSq (u s) / total (u s))
      (2 * (total (u t) * stretching (u t) - ν * D (u t)) / total (u t) ^ 2) t := by
  have h := (gradSq_deriv hν hu hD ht).div (total_deriv hν hu hD ht) he.ne'
  refine h.congr_deriv ?_
  unfold D
  ring

theorem scale_rate_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T)
    (he : 0 < total (u t)) :
    deriv (fun s => gradSq (u s) / total (u s)) t ≤ stretching (u t) ^ 2 / (2 * ν * D (u t)) := by
  have c := cls_along hν hu hD (Ioo_subset_Icc_self ht)
  rw [(scale_deriv hν hu hD ht he).deriv]
  exact scale_alg he hν (D_nn c) (field_single_shell c he.ne')

theorem energy_never_vanishes (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) :
    ∀ t ∈ Icc (0:ℝ) T, 0 < total (u t) := by
  intro t0 ht0
  by_contra bad
  have hT : 0 ≤ T := ht0.1.trans ht0.2
  have eC := total_cont hν hu hD hT
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = Icc 0 T ∩ (fun t => total (u t)) ⁻¹' {0} := ⟨_, rfl⟩
  have Zc : IsClosed Z := hZ ▸ eC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have Zne : Z.Nonempty := ⟨t0, hZ ▸ ⟨ht0, le_antisymm (not_lt.1 bad) (total_nn _)⟩⟩
  have Zbd : BddBelow Z := ⟨0, fun x hx => by rw [hZ] at hx; exact hx.1.1⟩
  have t1Z : sInf Z ∈ Z := Zc.csInf_mem Zne Zbd
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = sInf Z := ⟨_, rfl⟩
  rw [← ht1] at t1Z
  have t1I : t1 ∈ Icc (0:ℝ) T := by rw [hZ] at t1Z; exact t1Z.1
  have t1z : total (u t1) = 0 := by rw [hZ] at t1Z; exact t1Z.2
  have eu0 : total (u 0) = total u₀ := by rw [hu.initial]
  have t1p : 0 < t1 := by
    refine lt_of_le_of_ne t1I.1 fun h => ?_
    rw [← h, eu0] at t1z
    exact h0.ne' t1z
  have pos : ∀ s ∈ Ico (0:ℝ) t1, 0 < total (u s) := by
    intro s hs
    refine lt_of_le_of_ne (total_nn _) fun h => ?_
    have sZ : s ∈ Z := hZ ▸ ⟨⟨hs.1, hs.2.le.trans t1I.2⟩, h.symm⟩
    have := csInf_le Zbd sZ
    rw [← ht1] at this
    linarith [hs.2]
  have K0 : (0 : ℝ) ≤ 2 / 3 * cDir := by
    have : (0:ℝ) ≤ cDir := by
      unfold cDir
      refine div_nonneg ?_ (by positivity)
      unfold Zlat
      exact tsum_nonneg fun k => by positivity
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / 3 * cDir / (2 * ν) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := hκ ▸ div_nonneg K0 (by linarith)
  have lapC := lapSq_cont hu
  have L00 : 0 ≤ gradSq (u 0) / total (u 0) := div_nonneg (gradSq_nn _) (total_nn _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = gradSq (u 0) / total (u 0) * Real.exp (κ * ∫ s in (0:ℝ)..T, lapSq (u s)) := ⟨_, rfl⟩
  have Lbound : ∀ t ∈ Ico (0:ℝ) t1, gradSq (u t) / total (u t) ≤ A := by
    intro t ht
    have tT : t ≤ T := ht.2.le.trans t1I.2
    have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl tT
    have ep : ∀ s ∈ Icc (0:ℝ) t, 0 < total (u s) := fun s hs => pos s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have lapI := lapC.intervalIntegrable_of_Icc (μ := volume) hT
    have prim := intervalIntegral.continuousOn_primitive_interval' lapI
      (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 T)
    rw [Set.uIcc_of_le hT] at prim
    have anti : AntitoneOn (fun s => gradSq (u s) / total (u s)
        * Real.exp (-(κ * ∫ τ in (0:ℝ)..s, lapSq (u τ)))) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun s => (2 * (total (u s) * stretching (u s) - ν * D (u s)) / total (u s) ^ 2
            - κ * lapSq (u s) * (gradSq (u s) / total (u s)))
          * Real.exp (-(κ * ∫ τ in (0:ℝ)..s, lapSq (u τ)))) ?_ ?_ ?_
      · refine (((gradSq_cont hu).mono sub).div (eC.mono sub) (fun s hs => (ep s hs).ne')).mul ?_
        exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (prim.mono sub)).neg)
      · intro s hs
        rw [interior_Icc] at hs
        have sI : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 tT⟩
        have d1 := scale_deriv hν hu hD sI (ep s (Ioo_subset_Icc_self hs))
        have d2 := (((ftc_at lapC sI).const_mul κ).neg).exp
        refine ((d1.mul d2).congr_deriv ?_).hasDerivWithinAt
        simp only [Pi.neg_apply]
        ring
      · intro s hs
        rw [interior_Icc] at hs
        have sI : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 tT⟩
        have c := cls_along hν hu hD (Ioo_subset_Icc_self sI)
        have es := ep s (Ioo_subset_Icc_self hs)
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        have h1 := scale_alg es hν (D_nn c) (field_single_shell c es.ne')
        have h2 := aligned_le c es
        have h3 := (nonlin_sq_le_perp c.h2 c.mean c.div).2
        have h4 : stretching (u s) ^ 2 / (2 * ν * D (u s))
            ≤ κ * lapSq (u s) * (gradSq (u s) / total (u s)) := by
          have e1 : stretching (u s) ^ 2 / (2 * ν * D (u s))
              = (stretching (u s) ^ 2 / D (u s)) / (2 * ν) := by
            rw [div_div, mul_comm (D (u s))]
          have h5 := h2.trans (div_le_div_of_nonneg_right h3 es.le)
          have h6 := div_le_div_of_nonneg_right h5 (show (0:ℝ) ≤ 2 * ν by linarith)
          rw [e1]
          refine h6.trans (le_of_eq ?_)
          rw [hκ]
          have := es.ne'
          have := hν.ne'
          field_simp
        linarith
    have v := anti (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
    simp only [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one] at v
    have mono : ∫ τ in (0:ℝ)..t, lapSq (u τ) ≤ ∫ τ in (0:ℝ)..T, lapSq (u τ) :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 tT
        (Eventually.of_forall fun s => lapSq_nn _) lapI
    have w := mul_le_mul_of_nonneg_right v (Real.exp_pos (κ * ∫ τ in (0:ℝ)..t, lapSq (u τ))).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at w
    rw [hA]
    exact w.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left mono κ0)) L00)
  have A0 : 0 ≤ A := hA ▸ mul_nonneg L00 (Real.exp_pos _).le
  have low : ∀ t ∈ Ico (0:ℝ) t1, total u₀ * Real.exp (-(2 * ν * A * t1)) ≤ total (u t) := by
    intro t ht
    have tT : t ≤ T := ht.2.le.trans t1I.2
    have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl tT
    have ep : ∀ s ∈ Icc (0:ℝ) t, 0 < total (u s) := fun s hs => pos s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have mono : MonotoneOn (fun s => total (u s) * Real.exp (2 * ν * A * s)) (Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun s => (-(2 * ν * gradSq (u s)) + 2 * ν * A * total (u s)) * Real.exp (2 * ν * A * s)) ?_ ?_ ?_
      · exact (eC.mono sub).mul (by fun_prop)
      · intro s hs
        rw [interior_Icc] at hs
        have sI : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 tT⟩
        have d2 := ((hasDerivAt_id s).const_mul (2 * ν * A)).exp
        refine (((total_deriv hν hu hD sI).mul d2).congr_deriv ?_).hasDerivWithinAt
        simp only [id_eq]
        ring
      · intro s hs
        rw [interior_Icc] at hs
        have es := ep s (Ioo_subset_Icc_self hs)
        have lb := Lbound s ⟨hs.1.le, hs.2.trans ht.2⟩
        have g := (div_le_iff₀ es).1 lb
        refine mul_nonneg ?_ (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ 2 * ν by linarith)
        linarith
    have v := mono (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
    simp only [mul_zero, Real.exp_zero, mul_one] at v
    rw [eu0] at v
    have w := mul_le_mul_of_nonneg_right v (Real.exp_pos (-(2 * ν * A * t1))).le
    refine w.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_right (total_nn _) (Real.exp_le_one_iff.2 ?_)
    have : 2 * ν * A * t ≤ 2 * ν * A * t1 :=
      mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg (by linarith) A0)
    linarith
  have lim : Tendsto (fun t => total (u t)) (𝓝[Ico 0 t1] t1) (𝓝 (total (u t1))) :=
    (eC t1 t1I).mono_left (nhdsWithin_mono _ (fun x hx => ⟨hx.1, hx.2.le.trans t1I.2⟩))
  have ne : (𝓝[Ico (0:ℝ) t1] t1).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ico t1p.ne]
    exact right_mem_Icc.2 t1p.le
  have ge := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with t ht using low t ht)
  rw [t1z] at ge
  have : 0 < total u₀ * Real.exp (-(2 * ν * A * t1)) := mul_pos h0 (Real.exp_pos _)
  linarith

lemma aligned_integrable (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) : IntervalIntegrable (fun s => stretching (u s) ^ 2 / D (u s)) volume 0 T := by
  have eC := total_cont hν hu hD hT
  have ep := energy_never_vanishes hν hu hD h0
  obtain ⟨M, M0, hM⟩ := interaction_uniform hν hu hD
  obtain ⟨t1, ht1, mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) eC
  have m0 := ep t1 ht1
  have DC : ContinuousOn (fun s => D (u s)) (Icc 0 T) :=
    (eC.mul (lapSq_cont hu)).sub ((gradSq_cont hu).pow 2)
  have SC := stretching_continuous hν hu hD hT
  refine IntervalIntegrable.mono_fun' (g := fun _ => M / total (u t1)) intervalIntegrable_const ?_ ?_
  · rw [Set.uIoc_of_le hT]
    have a := ((SC.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have b := (DC.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    exact (a.aemeasurable.div b.aemeasurable).aestronglyMeasurable
  · rw [Set.uIoc_of_le hT]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have sI : s ∈ Icc (0:ℝ) T := Ioc_subset_Icc_self hs
    have c := cls_along hν hu hD sI
    have nn : 0 ≤ stretching (u s) ^ 2 / D (u s) := div_nonneg (sq_nonneg _) (D_nn c)
    show ‖stretching (u s) ^ 2 / D (u s)‖ ≤ M / total (u t1)
    rw [Real.norm_of_nonneg nn]
    refine (aligned_le c (ep s sI)).trans ?_
    exact div_le_div₀ M0 (hM s sI) m0 (mn sI)

theorem scale_integral_le (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) :
    gradSq (u T) / total (u T)
      ≤ gradSq u₀ / total u₀ + (1 / (2 * ν)) * ∫ s in (0:ℝ)..T, stretching (u s) ^ 2 / D (u s) := by
  have eC := total_cont hν hu hD hT
  have ep := energy_never_vanishes hν hu hD h0
  have DC : ContinuousOn (fun s => D (u s)) (Icc 0 T) :=
    (eC.mul (lapSq_cont hu)).sub ((gradSq_cont hu).pow 2)
  have SC := stretching_continuous hν hu hD hT
  have d'C : ContinuousOn (fun s => 2 * (total (u s) * stretching (u s) - ν * D (u s)) / total (u s) ^ 2)
      (Icc 0 T) :=
    (continuousOn_const.mul ((eC.mul SC).sub (continuousOn_const.mul DC))).div (eC.pow 2)
      (fun s hs => pow_ne_zero 2 (ep s hs).ne')
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => gradSq (u s) / total (u s))
    (f' := fun s => 2 * (total (u s) * stretching (u s) - ν * D (u s)) / total (u s) ^ 2) hT
    ((gradSq_cont hu).div eC (fun s hs => (ep s hs).ne'))
    (fun s hs => scale_deriv hν hu hD hs (ep s (Ioo_subset_Icc_self hs)))
    (d'C.intervalIntegrable_of_Icc hT)
  have ai := (aligned_integrable hν hu hD h0 hT).const_mul (1 / (2 * ν))
  have le := intervalIntegral.integral_mono_on hT (d'C.intervalIntegrable_of_Icc hT) ai (fun s hs => by
    have c := cls_along hν hu hD hs
    have h1 := scale_alg (ep s hs) hν (D_nn c) (field_single_shell c (ep s hs).ne')
    refine h1.trans (le_of_eq ?_)
    ring)
  rw [ftc, intervalIntegral.integral_const_mul, hu.initial] at le
  linarith

theorem product_balance (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) :
    total (u T) * gradSq (u T) + 4 * ν * ∫ s in (0:ℝ)..T, gradSq (u s) ^ 2
      ≤ total u₀ * gradSq u₀
        + (1 / (2 * ν)) * ∫ s in (0:ℝ)..T, total (u s) ^ 2 * (stretching (u s) ^ 2 / D (u s)) := by
  have eC := total_cont hν hu hD hT
  have ep := energy_never_vanishes hν hu hD h0
  have SC := stretching_continuous hν hu hD hT
  have GC := gradSq_cont hu
  have HC := lapSq_cont hu
  have d'C : ContinuousOn (fun s => 2 * (total (u s) * stretching (u s) - ν * (total (u s) * lapSq (u s))
      - ν * gradSq (u s) ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul (((eC.mul SC).sub (continuousOn_const.mul (eC.mul HC))).sub
      (continuousOn_const.mul (GC.pow 2)))
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => total (u s) * gradSq (u s))
    (f' := fun s => 2 * (total (u s) * stretching (u s) - ν * (total (u s) * lapSq (u s)) - ν * gradSq (u s) ^ 2))
    hT (eC.mul GC)
    (fun s hs => ((total_deriv hν hu hD hs).mul (gradSq_deriv hν hu hD hs)).congr_deriv (by ring))
    (d'C.intervalIntegrable_of_Icc hT)
  have ai : IntervalIntegrable (fun s => total (u s) ^ 2 * (stretching (u s) ^ 2 / D (u s))) volume 0 T :=
    (aligned_integrable hν hu hD h0 hT).continuousOn_mul (by rw [Set.uIcc_of_le hT]; exact eC.pow 2)
  have G2 : IntervalIntegrable (fun s => gradSq (u s) ^ 2) volume 0 T := (GC.pow 2).intervalIntegrable_of_Icc hT
  have le := intervalIntegral.integral_mono_on hT (d'C.intervalIntegrable_of_Icc hT)
    ((ai.const_mul (1 / (2 * ν))).sub (G2.const_mul (4 * ν))) (fun s hs => by
      have c := cls_along hν hu hD hs
      have es := ep s hs
      have h1 := scale_alg es hν (D_nn c) (field_single_shell c es.ne')
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (total (u s)))
      have e1 : total (u s) ^ 2 * (2 * (total (u s) * stretching (u s) - ν * D (u s)) / total (u s) ^ 2)
          = 2 * (total (u s) * stretching (u s) - ν * D (u s)) := by
        have := es.ne'
        field_simp
      have e2 : total (u s) ^ 2 * (stretching (u s) ^ 2 / (2 * ν * D (u s)))
          = 1 / (2 * ν) * (total (u s) ^ 2 * (stretching (u s) ^ 2 / D (u s))) := by ring
      rw [e1, e2] at h2
      have e3 : D (u s) = total (u s) * lapSq (u s) - gradSq (u s) ^ 2 := rfl
      rw [e3] at h2 ⊢
      linarith)
  rw [ftc, intervalIntegral.integral_sub (ai.const_mul _) (G2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu.initial] at le
  linarith

end Solution

theorem aligned_criterion {u₀ : Field} (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal} {u : ℝ → Field}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (M : ℝ)
    (hM : ∀ t : ℝ, 0 ≤ t → t < Tstar.toReal → ∫ s in (0:ℝ)..t, stretching (u s) ^ 2 / D (u s) ≤ M) : False := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (gradSq u₀ / total u₀ + |M| / 2) * total u₀ := ⟨_, rfl⟩
  refine h1_unbounded hD.smooth hD.div hD.real hmax htop (Real.sqrt (total u₀ + B / (4 * π ^ 2)))
    (fun t ht0 htlt => ?_)
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht0 ((ENNReal.ofReal_lt_iff_lt_toReal ht0 htop).2 htlt)
  have tI : t ∈ Icc (0:ℝ) t := ⟨ht0, le_rfl⟩
  have c := cls_along one_pos hu hD tI
  have et := energy_never_vanishes one_pos hu hD h0 t tI
  have sc := scale_integral_le one_pos hu hD h0 ht0
  have mm := (hM t ht0 htlt).trans (le_abs_self M)
  have Lb : gradSq (u t) / total (u t) ≤ gradSq u₀ / total u₀ + |M| / 2 := by
    refine sc.trans ?_
    linarith
  have g : gradSq (u t) ≤ B := by
    have h1 := (div_le_iff₀ et).1 Lb
    have nn : 0 ≤ gradSq u₀ / total u₀ + |M| / 2 :=
      add_nonneg (div_nonneg (gradSq_nn _) h0.le) (div_nonneg (abs_nonneg _) (by norm_num))
    rw [hB]
    exact h1.trans (mul_le_mul_of_nonneg_left (total_le one_pos hu hD tI) nn)
  have h2 : InHs 2 (u t) := c.h2
  have h1' : InHs 1 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (1:ℝ) ≤ 2) h2
  have h0' : InHs 0 (u t) := OpenObligations.Torus.Smooth.inHs_mono (by norm_num : (0:ℝ) ≤ 2) h2
  unfold hsNorm
  refine Real.sqrt_le_sqrt ?_
  rw [(h1_split h1' h0').2, ← total_eq_hs0 h0' c.mean]
  exact add_le_add (total_le one_pos hu hD tI) (div_le_div_of_nonneg_right g (by positivity))

def scaled (a0 : ℝ) (f : Field) : Field := fun k a => (a0 : ℂ) * f k a

lemma modeE_scaled (c : ℝ) (f : Field) (k : Mode) : modeE (scaled c f) k = c ^ 2 * modeE f k := by
  unfold modeE scaled
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma total_scaled (c : ℝ) (f : Field) : total (scaled c f) = c ^ 2 * total f := by
  unfold total
  simp only [modeE_scaled]
  rw [tsum_mul_left]

lemma gradSq_scaled (c : ℝ) (f : Field) : gradSq (scaled c f) = c ^ 2 * gradSq f := by
  unfold gradSq
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [modeE_scaled]; ring

lemma lapSq_scaled (c : ℝ) (f : Field) : lapSq (scaled c f) = c ^ 2 * lapSq f := by
  unfold lapSq
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [modeE_scaled]; ring

lemma data_scaled (c : ℝ) {f : Field} (h : Data f) : Data (scaled c f) := by
  refine ⟨fun r a => ?_, fun k => ?_, fun k i => ?_, ?_⟩
  · refine ((h.smooth r a).mul_left (c ^ 2)).congr fun k => ?_
    unfold scaled
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · have z := h.div k
    have e : ∑ i, (k i : ℂ) * scaled c f k i = (c : ℂ) * ∑ i, (k i : ℂ) * f k i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold scaled; ring
    rw [e, z, mul_zero]
  · unfold scaled
    rw [h.real k i, star_mul', Complex.star_def, Complex.conj_ofReal]
  · funext a
    unfold scaled
    rw [h.mean]
    simp

lemma cls_of_data {f : Field} (h : Data f) : Cls f := ⟨h.smooth 3, h.div, h.real, h.mean⟩

lemma stretching_scaled (c : ℝ) {f : Field} (h : Data f) : stretching (scaled c f) = c ^ 3 * stretching f := by
  have a := cls_of_data (data_scaled c h)
  have b := cls_of_data h
  have s1 := stretching_survives a.h3 a.div a.real
  have s2 := (stretching_survives b.h3 b.div b.real).mul_left (c ^ 3)
  have e : (fun k => waveSq k * transfer (scaled c f) k) = fun k => c ^ 3 * (waveSq k * transfer f k) := by
    funext k
    have n : ∀ i, nonlin (scaled c f) k i = (c : ℂ) ^ 2 * nonlin f k i := by
      intro i
      unfold nonlin scaled
      have e1 : ∀ j : Mode, (∑ l, (c : ℂ) * f j l * (((k - j) l : ℤ) : ℂ)) * ((c : ℂ) * f (k - j) i)
          = (c : ℂ) ^ 2 * ((∑ l, f j l * (((k - j) l : ℤ) : ℂ)) * f (k - j) i) := by
        intro j
        have e2 : ∑ l, (c : ℂ) * f j l * (((k - j) l : ℤ) : ℂ)
            = (c : ℂ) * ∑ l, f j l * (((k - j) l : ℤ) : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [e2]
        ring
      rw [tsum_congr e1, tsum_mul_left]
      ring
    have t : transfer (scaled c f) k = c ^ 3 * transfer f k := by
      unfold transfer
      have e3 : ∑ i, star (scaled c f k i) * nonlin (scaled c f) k i
          = ((c ^ 3 : ℝ) : ℂ) * ∑ i, star (f k i) * nonlin f k i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [n i]
        unfold scaled
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [e3, Complex.re_ofReal_mul]
    rw [t]
    ring
  rw [e] at s1
  have u := s1.unique s2
  linarith

theorem any_datum_product_increases {ν : ℝ} (hν : 0 < ν) {f : Field} (hf : Data f) (hS : stretching f ≠ 0) :
    ∃ (c T : ℝ) (u : ℝ → Field), 0 < T ∧ MildSolution 2 ν T (scaled c f) u
      ∧ ∃ t ∈ Ioc (0:ℝ) T, total (scaled c f) * gradSq (scaled c f) < total (u t) * gradSq (u t) := by
  have cf := cls_of_data hf
  have zero : (∀ k, modeE f k = 0) → False := by
    intro z
    have fz : f = 0 := by
      funext k a
      have h := z k
      unfold modeE at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h a (Finset.mem_univ a)
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    apply hS
    have s := (stretching_survives cf.h3 cf.div cf.real)
    have e : (fun k => waveSq k * transfer f k) = fun _ => (0:ℝ) := by
      funext k
      have : transfer f k = 0 := by unfold transfer; rw [fz]; simp
      rw [this, mul_zero]
    rw [e] at s
    have := s.unique hasSum_zero
    linarith
  have e0 : 0 < total f := by
    refine lt_of_le_of_ne (total_nn f) fun h => zero fun k => ?_
    have le := (summable_modeE cf.h2).le_tsum k (fun j _ => modeE_nn f j)
    have : total f = ∑' k, modeE f k := rfl
    exact le_antisymm (by linarith) (modeE_nn f k)
  have G0 : 0 < gradSq f := by
    refine lt_of_le_of_ne (gradSq_nn f) fun h => zero fun k => ?_
    by_cases hk : k = 0
    · rw [hk]
      unfold modeE
      rw [hf.mean]
      simp
    have sm : Summable fun k => waveSq k * modeE f k :=
      (h1_split (hf.smooth 1) (hf.smooth 0)).1
    have le := sm.le_tsum k (fun j _ => mul_nonneg (waveSq_nn j) (modeE_nn f j))
    have gz : ∑' k, waveSq k * modeE f k = 0 := h.symm
    have prod : waveSq k * modeE f k = 0 :=
      le_antisymm (by linarith) (mul_nonneg (waveSq_nn k) (modeE_nn f k))
    have wp : 0 < waveSq k := by
      unfold waveSq
      have : 0 < modeSq k := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
        have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
        exact lt_of_lt_of_le (by positivity : (0:ℝ) < (k i : ℝ) ^ 2)
          (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      positivity
    exact (mul_eq_zero.1 prod).resolve_left wp.ne'
  have H0 : 0 ≤ lapSq f := lapSq_nn f
  have K : 0 < total f * lapSq f + gradSq f ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg e0.le H0) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * ν * (total f * lapSq f + gradSq f ^ 2) / (total f * stretching f) := ⟨_, rfl⟩
  have eS : total f * stretching f ≠ 0 := mul_ne_zero e0.ne' hS
  have c0 : c ≠ 0 := by
    rw [hc]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hν.ne') K.ne') eS
  have hD := data_scaled c hf
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν (scaled c f) (hD.smooth 2) hD.div
  obtain ⟨r, r0, rlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hmax.pos
  have T0 : (0:ℝ) < r := by exact_mod_cast r0
  have hu : MildSolution 2 ν (r : ℝ) (scaled c f) u :=
    hmax.mild r T0.le (by rwa [ENNReal.ofReal_coe_nnreal])
  refine ⟨c, r, u, T0, hu, ?_⟩
  have eC := total_cont hν hu hD T0.le
  have SC := stretching_continuous hν hu hD T0.le
  have GC := gradSq_cont hu
  have HC := lapSq_cont hu
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, d = fun s => 2 * (total (u s) * stretching (u s)
      - ν * (total (u s) * lapSq (u s)) - ν * gradSq (u s) ^ 2) := ⟨_, rfl⟩
  have dC : ContinuousOn d (Icc 0 (r:ℝ)) := by
    rw [hd]
    exact continuousOn_const.mul (((eC.mul SC).sub (continuousOn_const.mul (eC.mul HC))).sub
      (continuousOn_const.mul (GC.pow 2)))
  have d0 : 0 < d 0 := by
    have v : d 0 = 2 * (c ^ 4 * (ν * (total f * lapSq f + gradSq f ^ 2))) := by
      rw [hd]
      simp only [hu.initial]
      rw [total_scaled, gradSq_scaled, lapSq_scaled, stretching_scaled c hf]
      have key : c * (total f * stretching f) = 2 * ν * (total f * lapSq f + gradSq f ^ 2) := by
        rw [hc, div_mul_cancel₀ _ eS]
      linear_combination (2 * c ^ 4) * key
    rw [v]
    have c4 : 0 < c ^ 4 := by
      have := mul_self_pos.2 (pow_ne_zero 2 c0)
      nlinarith
    exact mul_pos two_pos (mul_pos c4 (mul_pos hν K))
  have nb : ∀ᶠ s in 𝓝[Icc 0 (r:ℝ)] 0, 0 < d s :=
    (dC 0 (left_mem_Icc.2 T0.le)).eventually (eventually_gt_nhds d0)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.1 nb
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (δ / 2) (r:ℝ) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ lt_min (by linarith) T0
  have tr : t ≤ (r:ℝ) := ht ▸ min_le_right _ _
  have td : t < δ := lt_of_le_of_lt (ht ▸ min_le_left _ _) (by linarith)
  refine ⟨t, ⟨t0, tr⟩, ?_⟩
  have sub : Icc (0:ℝ) t ⊆ Icc 0 (r:ℝ) := Icc_subset_Icc le_rfl tr
  have pos : ∀ s ∈ Icc (0:ℝ) t, 0 < d s := by
    intro s hs
    refine hδ ⟨?_, sub hs⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 td
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => total (u s) * gradSq (u s))
    (f' := d) t0.le ((eC.mul GC).mono sub)
    (fun s hs => by
      have sI : s ∈ Ioo (0:ℝ) (r:ℝ) := ⟨hs.1, lt_of_lt_of_le hs.2 tr⟩
      rw [hd]
      exact ((total_deriv hν hu hD sI).mul (gradSq_deriv hν hu hD sI)).congr_deriv (by ring))
    ((dC.mono sub).intervalIntegrable_of_Icc t0.le)
  have ip : 0 < ∫ s in (0:ℝ)..t, d s :=
    intervalIntegral.integral_pos t0 (dC.mono sub) (fun s hs => (pos s (Ioc_subset_Icc_self hs)).le)
      ⟨0, left_mem_Icc.2 t0.le, d0⟩
  rw [ftc, hu.initial] at ip
  linarith

end Jacobs.Geometry.Dissipation
