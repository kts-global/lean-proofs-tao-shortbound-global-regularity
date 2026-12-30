import E37P35_Planar2D_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.Duration (Planar)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Near

variable {ν T : ℝ} {u₀ a f g : Field} {u U : ℝ → Field}

lemma mode_deriv (hu : MildSolution 2 ν T u₀ u) (k : Mode) (c : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => u s k c) (-((ν * waveSq k : ℝ) : ℂ) * u t k c - lerayField (nonlin (u t)) k c) t := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ν * waveSq k := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun τ => lerayField (nonlin (u τ)) k c := ⟨_, rfl⟩
  have nc : ∀ e : Fin 3, ContinuousOn (fun τ => nonlin (u τ) k e) (Icc 0 T) := fun e =>
    OpenObligations.Torus.Fidelity.nonlin_continuousOn 2 (by norm_num) T u hu.inHs hu.continuous k e
  have Fc : ContinuousOn F (Icc 0 T) := by
    rw [hF]
    show ContinuousOn (fun τ => leray k (nonlin (u τ) k) c) (Icc 0 T)
    unfold leray
    by_cases hk : k = 0
    · simp only [hk, if_true, Pi.zero_apply]; exact continuousOn_const
    · simp only [hk, if_false]
      exact (nc c).sub (((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (nc i)).div_const _).mul
        continuousOn_const)
  have heat : ∀ s, heatMult ν s k = Real.exp (-(α * s)) := fun s => by
    rw [hα]; unfold heatMult; ring_nf
  have Gc : ContinuousOn (fun τ => ((Real.exp (α * τ) : ℝ) : ℂ) * F τ) (Icc 0 T) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul Fc
  have rep : ∀ s ∈ Icc (0:ℝ) T, u s k c
      = ((Real.exp (-(α * s)) : ℝ) : ℂ) * (u₀ k c - ∫ τ in (0:ℝ)..s, ((Real.exp (α * τ) : ℝ) : ℂ) * F τ) := by
    intro s hs
    have d := hu.duhamel s hs k
    have int := OpenObligations.Torus.Fidelity.mild_duhamel_integrable 2 ν T (by norm_num) u₀ u hu s hs k
    have dc := congrFun d c
    simp only [Pi.sub_apply] at dc
    have comp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).intervalIntegral_comp_comm int
    simp only [ContinuousLinearMap.proj_apply] at comp
    rw [← comp] at dc
    have e : (∫ τ in (0:ℝ)..s, (heatMult ν (s - τ) k : ℂ) * lerayField (nonlin (u τ)) k c)
        = ((Real.exp (-(α * s)) : ℝ) : ℂ) * ∫ τ in (0:ℝ)..s, ((Real.exp (α * τ) : ℝ) : ℂ) * F τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have m : Real.exp (-(α * (s - τ))) = Real.exp (-(α * s)) * Real.exp (α * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [heat, m, hF, Complex.ofReal_mul]
      ring
    rw [dc, e, heat]
    ring
  have I : IntervalIntegrable (fun τ => ((Real.exp (α * τ) : ℝ) : ℂ) * F τ) volume 0 t :=
    (Gc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have dI : HasDerivAt (fun s => ∫ τ in (0:ℝ)..s, ((Real.exp (α * τ) : ℝ) : ℂ) * F τ)
      (((Real.exp (α * t) : ℝ) : ℂ) * F t) t :=
    intervalIntegral.integral_hasDerivAt_right I
      ((Gc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (Gc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have dQ : HasDerivAt (fun s => ((Real.exp (-(α * s)) : ℝ) : ℂ))
      ((Real.exp (-(α * t)) * -α : ℝ) : ℂ) t := by
    have d1 : HasDerivAt (fun s => Real.exp (-(α * s))) (Real.exp (-(α * t)) * -α) t := by
      have := ((hasDerivAt_id' t).const_mul α).neg.exp
      simpa using this
    exact d1.ofReal_comp
  have prod := dQ.mul (dI.const_sub (u₀ k c))
  have ev : (fun s => u s k c) =ᶠ[𝓝 t] fun s => ((Real.exp (-(α * s)) : ℝ) : ℂ)
      * (u₀ k c - ∫ τ in (0:ℝ)..s, ((Real.exp (α * τ) : ℝ) : ℂ) * F τ) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => rep s hs
  refine (prod.congr_of_eventuallyEq ev).congr_deriv ?_
  have r := rep t (Ioo_subset_Icc_self ht)
  have one : ((Real.exp (-(α * t)) : ℝ) : ℂ) * ((Real.exp (α * t) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have Ft : F t = lerayField (nonlin (u t)) k c := by rw [hF]
  rw [r, ← Ft, ← hα, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination (-(F t)) * one

lemma decay (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (D : Data u₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      modeE (u t) k ≤ M * (1 + modeSq k) ^ (-(7:ℝ))
        ∧ modeE (nonlin (u t)) k ≤ M * (1 + modeSq k) ^ (-(7:ℝ)) := by
  obtain ⟨M, hM⟩ := Jacobs.Geometry.Moments.uniform_hs hν hu D 8 (by norm_num)
  obtain ⟨C, C0, hC⟩ := OpenObligations.Torus.K5.Closed.K5a_nonlin_closed 8 (by norm_num)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have M0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  refine ⟨M' + C * M' ^ 2, add_nonneg M0 (mul_nonneg C0.le (sq_nonneg _)), fun t ht k => ?_⟩
  have b1 : 1 ≤ 1 + modeSq k := by have := Jacobs.Geometry.Agmon.modeSq_nn k; linarith
  have b0 : 0 < 1 + modeSq k := by linarith
  have hs := Jacobs.Geometry.Moments.inHs_along hν hu D 8 ht
  have hsM : hsNormSq 8 (u t) ≤ M' := (hM t ht).trans (by rw [hM']; exact le_max_left _ _)
  have hs0 : 0 ≤ hsNormSq 8 (u t) :=
    Finset.sum_nonneg fun i _ => tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have dv : DivFree (u t) := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu D.div t ht
  obtain ⟨Ns, Nb⟩ := hC (u t) hs dv
  have Nb' : hsNormSq (8 - 1) (nonlin (u t)) ≤ C * M' ^ 2 :=
    Nb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsM 2) C0.le)
  have E := Jacobs.Geometry.Moments.mode_decay hs hsM k
  have N := Jacobs.Geometry.Moments.mode_decay Ns Nb' k
  rw [show -((8:ℝ) - 1) = -7 by norm_num] at N
  have r7 : 0 ≤ (1 + modeSq k) ^ (-(7:ℝ)) := Real.rpow_nonneg b0.le _
  have le87 : (1 + modeSq k) ^ (-(8:ℝ)) ≤ (1 + modeSq k) ^ (-(7:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le b1 (by norm_num)
  have x1 : 0 ≤ M' * (1 + modeSq k) ^ (-(7:ℝ)) := mul_nonneg M0 r7
  have x2 : 0 ≤ C * M' ^ 2 * (1 + modeSq k) ^ (-(7:ℝ)) := mul_nonneg (mul_nonneg C0.le (sq_nonneg _)) r7
  constructor
  · have := E.trans (mul_le_mul_of_nonneg_left le87 M0)
    nlinarith
  · nlinarith

lemma pair_leray_div {k : Mode} {v X : Vec} (dv : ∑ i, ((k i : ℤ) : ℂ) * v i = 0) (v0 : k = 0 → v = 0) :
    ∑ c, star (v c) * leray k X c = ∑ c, star (v c) * X c := by
  by_cases hk : k = 0
  · simp [v0 hk]
  · have z : ∑ c, star (v c) * ((k c : ℤ) : ℂ) = 0 := by
      have h := congrArg star dv
      rw [star_sum, star_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', mul_comm]
      simp
    unfold leray
    simp only [hk, if_false]
    have e : ∀ c, star (v c) * (X c - (∑ i, ((k i : ℤ) : ℂ) * X i) / ((modeSq k : ℝ) : ℂ) * ((k c : ℤ) : ℂ))
        = star (v c) * X c
          - ((∑ i, ((k i : ℤ) : ℂ) * X i) / ((modeSq k : ℝ) : ℂ)) * (star (v c) * ((k c : ℤ) : ℂ)) :=
      fun c => by ring
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, ← Finset.mul_sum, z, mul_zero, sub_zero]

lemma amp_summable (h : InHs 2 f) (h0 : f 0 = 0) : Summable (amp f) := (l1_sq_le h h0).1

lemma nonlin_add {p q : Field} (hp : InHs 2 p) (hq : InHs 2 q) (sp : Summable (amp p)) (sq : Summable (amp q))
    (k : Mode) (c : Fin 3) :
    nonlin (p + q) k c = nonlin p k c + (Bq p q k c + Bq q p k c + Bq q q k c) := by
  have s1 := term_summable hp sp k c
  have s2 := term_summable hq sp k c
  have s3 := term_summable hp sq k c
  have s4 := term_summable hq sq k c
  rw [nonlin_eq_Bq, nonlin_eq_Bq]
  unfold Bq
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← s2.tsum_add s3, ← (s2.add s3).tsum_add s4, ← s1.tsum_add ((s2.add s3).add s4)]
  refine tsum_congr fun j => ?_
  have e : ∑ i, (p + q) j i * (((k - j) i : ℤ) : ℂ)
      = (∑ i, p j i * (((k - j) i : ℤ) : ℂ)) + ∑ i, q j i * (((k - j) i : ℤ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, Pi.add_apply, add_mul]
  rw [e, Pi.add_apply, Pi.add_apply]
  ring

set_option maxHeartbeats 1000000 in

lemma absorb {g h P Q A b S : ℝ} (hν : 0 < ν) (g0 : 0 ≤ g) (h0 : 0 ≤ h) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q)
    (A0 : 0 ≤ A) (b0 : 0 ≤ b) (pg : 4 * π ^ 2 * g ≤ h) (hA : A ^ 2 ≤ Q / (4 * π ^ 2))
    (hb : b ^ 2 ≤ Real.sqrt (g * h) / (2 * π)) (small : g ≤ π ^ 2 * ν ^ 2)
    (hS : |S| ≤ Real.sqrt h * (A * Real.sqrt g) + Real.sqrt h * (b * Real.sqrt P)
      + Real.sqrt h * (b * Real.sqrt g)) :
    -(2 * ν) * h - 2 * S ≤ (Q / (2 * π ^ 2 * ν) + 27 * P ^ 2 / (8 * π ^ 2 * ν ^ 3)) * g := by
  have π0 := Real.pi_pos
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (Real.sqrt h) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (Real.sqrt g) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.sqrt P := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt (2 * π) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have p0 : 0 ≤ p := by rw [hp]; exact Real.sqrt_nonneg _
  have w0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.2 (by positivity)
  have w2 : w ^ 2 = 2 * π := by rw [hw]; exact Real.sq_sqrt (by positivity)
  have r2 : r ^ 2 = Real.sqrt h := by rw [hr]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have s2 : s ^ 2 = Real.sqrt g := by rw [hs]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have r4 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, r2, Real.sq_sqrt h0]
  have s4 : s ^ 4 = g := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2, Real.sq_sqrt g0]
  have p2 : p ^ 2 = P := by rw [hp]; exact Real.sq_sqrt P0

  have T1 : 2 * (r ^ 2 * (A * s ^ 2)) ≤ ν / 2 * h + Q * g / (2 * π ^ 2 * ν) := by
    have a1 : 2 * (r ^ 2 * (A * s ^ 2)) ≤ ν / 2 * r ^ 4 + 2 / ν * (A ^ 2 * s ^ 4) := by
      have key : 0 ≤ (ν * r ^ 2 - 2 * (A * s ^ 2)) ^ 2 / (2 * ν) := by positivity
      have e : (ν * r ^ 2 - 2 * (A * s ^ 2)) ^ 2 / (2 * ν)
          = ν / 2 * r ^ 4 + 2 / ν * (A ^ 2 * s ^ 4) - 2 * (r ^ 2 * (A * s ^ 2)) := by
        field_simp; ring
      rw [e] at key; linarith
    have a2 : 2 / ν * (A ^ 2 * g) ≤ Q * g / (2 * π ^ 2 * ν) := by
      have := mul_le_mul_of_nonneg_right hA g0
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 / ν by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    rw [r4, s4] at a1
    linarith

  have bb : b * w ≤ s * r := by
    have e : Real.sqrt (g * h) = (s * r) ^ 2 := by
      rw [mul_pow, s2, r2, Real.sqrt_mul g0]
    have h1 : (b * w) ^ 2 ≤ (s * r) ^ 2 := by
      rw [mul_pow, w2]
      have := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2 * π by positivity)
      rw [div_mul_cancel₀ _ (by positivity : (2 * π) ≠ 0), e] at this
      exact this
    exact (pow_le_pow_iff_left₀ (mul_nonneg b0 w0.le) (mul_nonneg s0 r0) two_ne_zero).1 h1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = s * p / w := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (mul_nonneg s0 p0) w0.le
  have T2 : 2 * (r ^ 2 * (b * p)) ≤ ν / 2 * h + 27 * P ^ 2 * g / (8 * π ^ 2 * ν ^ 3) := by
    have bz : b * p ≤ r * z := by
      have e : r * z = (s * r) * p / w := by rw [hz]; ring
      rw [e, le_div_iff₀ w0]
      have := mul_le_mul_of_nonneg_right bb p0
      linarith [show b * p * w = b * w * p by ring]
    have a1 := mul_le_mul_of_nonneg_left bz (show (0:ℝ) ≤ 2 * r ^ 2 by positivity)
    have young : 2 * r ^ 3 * z ≤ ν / 2 * r ^ 4 + 27 / (2 * ν ^ 3) * z ^ 4 := by
      have key : 0 ≤ (ν * r - 3 * z) ^ 2 * (ν ^ 2 * r ^ 2 + 2 * ν * r * z + 3 * z ^ 2) / (2 * ν ^ 3) := by
        have : 0 ≤ ν ^ 2 * r ^ 2 + 2 * ν * r * z + 3 * z ^ 2 := by
          have := mul_nonneg (mul_nonneg hν.le r0) z0
          nlinarith [sq_nonneg (ν * r), sq_nonneg z]
        exact div_nonneg (mul_nonneg (sq_nonneg _) this) (by positivity)
      have e : (ν * r - 3 * z) ^ 2 * (ν ^ 2 * r ^ 2 + 2 * ν * r * z + 3 * z ^ 2) / (2 * ν ^ 3)
          = ν / 2 * r ^ 4 + 27 / (2 * ν ^ 3) * z ^ 4 - 2 * r ^ 3 * z := by
        field_simp; ring
      rw [e] at key; linarith
    have z4 : 27 / (2 * ν ^ 3) * z ^ 4 = 27 * P ^ 2 * g / (8 * π ^ 2 * ν ^ 3) := by
      have w4 : w ^ 4 = 4 * π ^ 2 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, w2]; ring
      have p4 : p ^ 4 = P ^ 2 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, p2]
      rw [hz, div_pow, mul_pow, s4, p4, w4]
      field_simp; ring
    rw [r4] at young
    rw [z4] at young
    calc 2 * (r ^ 2 * (b * p)) = 2 * r ^ 2 * (b * p) := by ring
      _ ≤ 2 * r ^ 2 * (r * z) := a1
      _ = 2 * r ^ 3 * z := by ring
      _ ≤ _ := young

  have T3 : 2 * (r ^ 2 * (b * s ^ 2)) ≤ ν * h := by
    have ws : w * s ≤ r := by
      have h1 : (w * s) ^ 4 ≤ r ^ 4 := by
        rw [mul_pow, show w ^ 4 = (w ^ 2) ^ 2 by ring, w2, s4, r4]
        linarith [show (2 * π) ^ 2 * g = 4 * π ^ 2 * g by ring]
      exact (pow_le_pow_iff_left₀ (mul_nonneg w0.le s0) r0 (by norm_num : (4:ℕ) ≠ 0)).1 h1
    have sm : s ^ 2 ≤ π * ν := by
      have h1 : (s ^ 2) ^ 2 ≤ (π * ν) ^ 2 := by
        rw [show (s ^ 2) ^ 2 = s ^ 4 by ring, s4, mul_pow]; exact small
      exact (pow_le_pow_iff_left₀ (sq_nonneg s) (mul_nonneg π0.le hν.le) two_ne_zero).1 h1
    have c1 : (b * w) * (r ^ 2 * s ^ 2) ≤ (s * r) * (r ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right bb (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have c2 : (w * s) * (r ^ 3 * s ^ 2) ≤ r * (r ^ 3 * s ^ 2) :=
      mul_le_mul_of_nonneg_right ws (mul_nonneg (pow_nonneg r0 3) (sq_nonneg _))
    have c3 : w ^ 2 * (b * (r ^ 2 * s ^ 2)) ≤ r ^ 4 * s ^ 2 :=
      calc w ^ 2 * (b * (r ^ 2 * s ^ 2)) = w * ((b * w) * (r ^ 2 * s ^ 2)) := by ring
        _ ≤ w * ((s * r) * (r ^ 2 * s ^ 2)) := mul_le_mul_of_nonneg_left c1 w0.le
        _ = (w * s) * (r ^ 3 * s ^ 2) := by ring
        _ ≤ r * (r ^ 3 * s ^ 2) := c2
        _ = r ^ 4 * s ^ 2 := by ring
    rw [w2, r4] at c3
    have c4 : h * s ^ 2 ≤ h * (π * ν) := mul_le_mul_of_nonneg_left sm h0
    have c5 : π * (2 * (r ^ 2 * (b * s ^ 2))) ≤ π * (ν * h) :=
      calc π * (2 * (r ^ 2 * (b * s ^ 2))) = (2 * π) * (b * (r ^ 2 * s ^ 2)) := by ring
        _ ≤ h * s ^ 2 := c3
        _ ≤ h * (π * ν) := c4
        _ = π * (ν * h) := by ring
    exact le_of_mul_le_mul_left c5 π0
  rw [← r2, ← s2, ← hp] at hS
  have S2 : -S ≤ |S| := neg_le_abs S
  have fin : (Q / (2 * π ^ 2 * ν) + 27 * P ^ 2 / (8 * π ^ 2 * ν ^ 3)) * g
      = Q * g / (2 * π ^ 2 * ν) + 27 * P ^ 2 * g / (8 * π ^ 2 * ν ^ 3) := by ring
  rw [fin]
  linarith

set_option maxHeartbeats 1000000 in

lemma diff_deriv (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hU : MildSolution 2 ν T a U) (D : Data u₀)
    (Da : Data a) :
    ContinuousOn (fun s => gradSq (u s - U s)) (Icc 0 T) ∧ ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt (fun s => gradSq (u s - U s))
        (-(2 * ν) * lapSq (u t - U t)
          - 2 * ∑' k, waveSq k * (∑ c, star ((u t - U t) k c) * (nonlin (u t) k c - nonlin (U t) k c)).re) t := by
  obtain ⟨M1, M10, h1⟩ := decay hν hu D
  obtain ⟨M2, M20, h2⟩ := decay hν hU Da
  have π0 := Real.pi_pos
  set M := M1 + M2 with hM
  have M0 : 0 ≤ M := add_nonneg M10 M20
  set K : ℝ := (4 * ν * (4 * π ^ 2) ^ 2 + 8 * (4 * π ^ 2)) * M with hK
  set B : Mode → ℝ := fun k => K * (1 + modeSq k) ^ (-(3:ℝ)) with hB
  have sB : Summable B := (OpenObligations.Torus.K2.summable_weight_inv 3 (by norm_num)).mul_left K
  have two : ∀ x y : ℂ, ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y => by
    have t : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖x‖ - ‖y‖)]
  have msub : ∀ (p q : Field) (k : Mode), modeE (p - q) k ≤ 2 * (modeE p k + modeE q k) := fun p q k => by
    unfold modeE
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => two _ _
  have bnd : ∀ s ∈ Icc (0:ℝ) T, ∀ k,
      waveSq k * modeE (u s - U s) k ≤ B k
      ∧ |waveSq k * (-(2 * ν) * (waveSq k * modeE (u s - U s) k)
          - 2 * (∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re)| ≤ B k := by
    intro s hs k
    have b1 : 1 ≤ 1 + modeSq k := by have := Jacobs.Geometry.Agmon.modeSq_nn k; linarith
    have b0 : 0 < 1 + modeSq k := by linarith
    set b := 1 + modeSq k with hb
    set q := b ^ (-(7:ℝ)) with hq
    have q0 : 0 ≤ q := Real.rpow_nonneg b0.le _
    have bq : b * b * q ≤ b ^ (-(3:ℝ)) := by
      have e : b * b * q = b ^ (-(5:ℝ)) := by
        have e2 : b * b = b ^ (2:ℝ) := by
          rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [e2, hq, ← Real.rpow_add b0]
        norm_num
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le b1 (by norm_num)
    have lam0 : 0 ≤ waveSq k := Jacobs.Geometry.Agmon.waveSq_nn k
    have lam : waveSq k ≤ 4 * π ^ 2 * b := by
      rw [hb]; unfold waveSq
      nlinarith [sq_nonneg π]
    have eU := h1 s hs k
    have eV := h2 s hs k
    have eU1 : modeE (u s) k ≤ M1 * q := eU.1
    have eV1 : modeE (U s) k ≤ M2 * q := eV.1
    have eU2 : modeE (nonlin (u s)) k ≤ M1 * q := eU.2
    have eV2 : modeE (nonlin (U s)) k ≤ M2 * q := eV.2
    have Mq2 : 2 * M * q = 2 * (M1 * q + M2 * q) := by rw [hM]; ring
    have vE : modeE (u s - U s) k ≤ 2 * M * q := by
      refine (msub _ _ k).trans ?_
      rw [Mq2]; linarith
    have v0 : 0 ≤ modeE (u s - U s) k := modeE_nn _ _
    have nE : modeE (nonlin (u s) - nonlin (U s)) k ≤ 2 * M * q := by
      refine (msub _ _ k).trans ?_
      rw [Mq2]; linarith
    have pr : |(∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re|
        ≤ (modeE (u s - U s) k + modeE (nonlin (u s) - nonlin (U s)) k) / 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      unfold modeE
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [norm_mul, norm_star]
      have e : (nonlin (u s) - nonlin (U s)) k c = nonlin (u s) k c - nonlin (U s) k c := rfl
      rw [e]
      nlinarith [sq_nonneg (‖(u s - U s) k c‖ - ‖nonlin (u s) k c - nonlin (U s) k c‖)]
    have pr2 : |(∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re| ≤ 2 * M * q :=
      pr.trans (by linarith)
    have lv : waveSq k * modeE (u s - U s) k ≤ (4 * π ^ 2 * b) * (2 * M * q) :=
      mul_le_mul lam vE v0 (by positivity)
    have bbq : 0 ≤ b * b * q := mul_nonneg (mul_nonneg b0.le b0.le) q0
    have bq1 : b * q ≤ b * b * q := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left b0.le b1) q0
    have Mbb : 0 ≤ (4 * π ^ 2) * M * (b * b * q) := mul_nonneg (mul_nonneg (by positivity) M0) bbq
    have Mbq : (4 * π ^ 2) * M * (b * q) ≤ (4 * π ^ 2) * M * (b * b * q) :=
      mul_le_mul_of_nonneg_left bq1 (mul_nonneg (by positivity) M0)
    have x1 : 0 ≤ 4 * ν * (4 * π ^ 2) ^ 2 * M * (b * b * q) :=
      mul_nonneg (mul_nonneg (by positivity) M0) bbq
    have x2 : 4 * π ^ 2 * b * (2 * M * q) ≤ 8 * (4 * π ^ 2) * M * (b * b * q) :=
      calc 4 * π ^ 2 * b * (2 * M * q) = 2 * ((4 * π ^ 2) * M * (b * q)) := by ring
        _ ≤ 8 * ((4 * π ^ 2) * M * (b * b * q)) := by linarith
        _ = 8 * (4 * π ^ 2) * M * (b * b * q) := by ring
    have KB : K * (b * b * q) ≤ B k := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left bq (by rw [hK]; positivity)
    have eK : K * (b * b * q) = 4 * ν * (4 * π ^ 2) ^ 2 * M * (b * b * q)
        + 8 * (4 * π ^ 2) * M * (b * b * q) := by rw [hK]; ring
    constructor
    · refine lv.trans (x2.trans (le_trans ?_ KB))
      rw [eK]; linarith
    · refine le_trans ?_ KB
      rw [abs_mul, abs_of_nonneg lam0]
      have inner : |-(2 * ν) * (waveSq k * modeE (u s - U s) k)
          - 2 * (∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re|
          ≤ 2 * ν * ((4 * π ^ 2 * b) * (2 * M * q)) + 2 * (2 * M * q) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 2 * ν by linarith),
            abs_of_nonneg (mul_nonneg lam0 v0)]
          exact mul_le_mul_of_nonneg_left lv (by linarith)
        · rw [abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left pr2 (by norm_num)
      have tot := mul_le_mul lam inner (abs_nonneg _) (by positivity)
      refine tot.trans ?_
      have e : 4 * π ^ 2 * b * (2 * ν * ((4 * π ^ 2 * b) * (2 * M * q)) + 2 * (2 * M * q))
          = 4 * ν * (4 * π ^ 2) ^ 2 * M * (b * b * q) + 4 * (4 * π ^ 2) * M * (b * q) := by ring
      rw [e, eK]
      have y1 : 4 * (4 * π ^ 2) * M * (b * q) = 4 * ((4 * π ^ 2) * M * (b * q)) := by ring
      have y2 : 8 * (4 * π ^ 2) * M * (b * b * q) = 8 * ((4 * π ^ 2) * M * (b * b * q)) := by ring
      rw [y1, y2]; linarith
  have gE : ∀ s, gradSq (u s - U s) = ∑' k, waveSq k * modeE (u s - U s) k := fun s => rfl
  have cont : ∀ k, ContinuousOn (fun s => waveSq k * modeE (u s - U s) k) (Icc 0 T) := fun k => by
    refine continuousOn_const.mul ?_
    unfold modeE
    exact continuousOn_finsetSum _ fun c _ =>
      ((Jacobs.Geometry.Moments.coeff_cont hu k c).sub (Jacobs.Geometry.Moments.coeff_cont hU k c)).norm.pow 2
  have C : ContinuousOn (fun s => gradSq (u s - U s)) (Icc 0 T) := by
    refine (continuousOn_tsum cont sB fun k s hs => ?_).congr fun s _ => gE s
    rw [Real.norm_of_nonneg (mul_nonneg (Jacobs.Geometry.Agmon.waveSq_nn k) (modeE_nn _ _))]
    exact (bnd s hs k).1
  refine ⟨C, fun t ht => ?_⟩
  have tI := Ioo_subset_Icc_self ht
  set g' : Mode → ℝ → ℝ := fun k s => waveSq k * (-(2 * ν) * (waveSq k * modeE (u s - U s) k)
          - 2 * (∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re) with hg'
  have each : ∀ k, ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (fun r => waveSq k * modeE (u r - U r) k) (g' k s) s := by
    intro k s hs
    have sI := Ioo_subset_Icc_self hs
    have dv : ∑ i, ((k i : ℤ) : ℂ) * (u s - U s) k i = 0 := by
      have d1 := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu D.div s sI k
      have d2 := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T a U hU Da.div s sI k
      have e : ∀ i, ((k i : ℤ) : ℂ) * (u s - U s) k i = ((k i : ℤ) : ℂ) * u s k i - ((k i : ℤ) : ℂ) * U s k i :=
        fun i => by rw [Pi.sub_apply, Pi.sub_apply]; ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, d1, d2, sub_zero]
    have v0 : k = 0 → (u s - U s) k = 0 := fun hk => by
      rw [hk, Pi.sub_apply, mean_along hu D.mean sI, mean_along hU Da.mean sI, sub_zero]
    have dc : ∀ c : Fin 3, HasDerivAt (fun r => ‖(u r - U r) k c‖ ^ 2)
        (2 * (-(ν * waveSq k) * ‖(u s - U s) k c‖ ^ 2
          - (star ((u s - U s) k c) * (lerayField (nonlin (u s)) k c - lerayField (nonlin (U s)) k c)).re)) s := by
      intro c
      have d := (mode_deriv hu k c hs).sub (mode_deriv hU k c hs)
      have q := d.norm_sq
      refine q.congr_deriv ?_
      rw [Complex.inner]
      have e : (-((ν * waveSq k : ℝ) : ℂ) * u s k c - lerayField (nonlin (u s)) k c
            - (-((ν * waveSq k : ℝ) : ℂ) * U s k c - lerayField (nonlin (U s)) k c))
          = -((ν * waveSq k : ℝ) : ℂ) * (u s - U s) k c
            - (lerayField (nonlin (u s)) k c - lerayField (nonlin (U s)) k c) := by
        rw [Pi.sub_apply, Pi.sub_apply]; ring
      have v : u s k c - U s k c = (u s - U s) k c := rfl
      simp only [Pi.sub_apply (f := fun r => u r k c), v]
      rw [e]
      generalize (u s - U s) k c = z
      generalize lerayField (nonlin (u s)) k c - lerayField (nonlin (U s)) k c = y
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have dm : HasDerivAt (fun r => modeE (u r - U r) k)
        (∑ c : Fin 3, 2 * (-(ν * waveSq k) * ‖(u s - U s) k c‖ ^ 2
          - (star ((u s - U s) k c) * (lerayField (nonlin (u s)) k c - lerayField (nonlin (U s)) k c)).re)) s := by
      unfold modeE
      exact HasDerivAt.fun_sum fun c _ => dc c
    refine (dm.const_mul (waveSq k)).congr_deriv ?_
    have p1 := pair_leray_div (X := nonlin (u s) k) dv v0
    have p2 := pair_leray_div (X := nonlin (U s) k) dv v0
    have pp : ∑ c, star ((u s - U s) k c) * (lerayField (nonlin (u s)) k c - lerayField (nonlin (U s)) k c)
        = ∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) p1 p2
    rw [hg']
    simp only []
    rw [← pp]
    congr 1
    unfold modeE
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have sm : Summable fun k => waveSq k * modeE (u t - U t) k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (Jacobs.Geometry.Agmon.waveSq_nn k) (modeE_nn _ _))
      (fun k => (bnd t tI k).1) sB
  have d := hasDerivAt_tsum_of_isPreconnected sB isOpen_Ioo isPreconnected_Ioo each
    (fun k s hs => by
      rw [Real.norm_eq_abs]; exact (bnd s (Ioo_subset_Icc_self hs) k).2) ht sm ht
  refine d.congr_deriv ?_
  have hv : InHs 2 (u t - U t) := Jacobs.Geometry.Moments.inHs_sub (hu.inHs t tI) (hU.inHs t tI)
  have sl := summable_lap hv
  have sp : Summable fun k => waveSq k *
      (∑ c, star ((u t - U t) k c) * (nonlin (u t) k c - nonlin (U t) k c)).re := by
    have sg : Summable fun k => g' k t := Summable.of_norm_bounded sB fun k => by
      rw [Real.norm_eq_abs]; exact (bnd t tI k).2
    refine ((sg.add (sl.mul_left (2 * ν))).mul_left (-(1/2))).congr fun k => ?_
    rw [hg']; simp only []; ring
  have split : (fun k => g' k t) = fun k => -(2 * ν) * (waveSq k ^ 2 * modeE (u t - U t) k)
      - 2 * (waveSq k * (∑ c, star ((u t - U t) k c) * (nonlin (u t) k c - nonlin (U t) k c)).re) := by
    funext k; rw [hg']; simp only []; ring
  rw [split, (sl.mul_left (-(2 * ν))).tsum_sub (sp.mul_left 2), tsum_mul_left, tsum_mul_left]
  rfl

lemma diff_le (hν : 0 < ν) {p v : Field} (hp : InHs 2 p) (p0 : p 0 = 0) (hv : InHs 2 v) (v0 : v 0 = 0)
    (small : gradSq v ≤ π ^ 2 * ν ^ 2) :
    -(2 * ν) * lapSq v - 2 * ∑' k, waveSq k * (∑ c, star (v k c) * (nonlin (p + v) k c - nonlin p k c)).re
      ≤ (lapSq p / (2 * π ^ 2 * ν) + 27 * gradSq p ^ 2 / (8 * π ^ 2 * ν ^ 3)) * gradSq v := by
  have π0 := Real.pi_pos
  have sp := amp_summable hp p0
  have sv := amp_summable hv v0
  have Ap : 0 ≤ ∑' j, amp p j := tsum_nonneg (amp_nn _)
  have Av : 0 ≤ ∑' j, amp v j := tsum_nonneg (amp_nn _)
  have sl := summable_lap hv
  have one : ∀ (x y : Field), InHs 2 y → Summable (amp x) →
      Summable (fun k => waveSq k * (∑ c, star (v k c) * Bq x y k c).re)
      ∧ |∑' k, waveSq k * (∑ c, star (v k c) * Bq x y k c).re|
        ≤ Real.sqrt (lapSq v) * ((∑' j, amp x j) * Real.sqrt (gradSq y)) := by
    intro x y hy sx
    refine pair_le sl (mul_nonneg (tsum_nonneg (amp_nn x)) (Real.sqrt_nonneg _)) fun s => ?_
    rw [mul_pow, Real.sq_sqrt (gradSq_nonneg' _)]
    exact bq_sum_sq_le hy sx s
  obtain ⟨s1, b1⟩ := one p v hv sp
  obtain ⟨s2, b2⟩ := one v p hp sv
  obtain ⟨s3, b3⟩ := one v v hv sv
  have split : (fun k => waveSq k * (∑ c, star (v k c) * (nonlin (p + v) k c - nonlin p k c)).re)
      = fun k => waveSq k * (∑ c, star (v k c) * Bq p v k c).re + waveSq k * (∑ c, star (v k c) * Bq v p k c).re
        + waveSq k * (∑ c, star (v k c) * Bq v v k c).re := by
    funext k
    have e : ∀ c, star (v k c) * (nonlin (p + v) k c - nonlin p k c)
        = star (v k c) * Bq p v k c + star (v k c) * Bq v p k c + star (v k c) * Bq v v k c := fun c => by
      rw [nonlin_add hp hv sp sv k c]; ring
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Complex.add_re, Complex.add_re]
    ring
  rw [split, (s1.add s2).tsum_add s3, s1.tsum_add s2]
  have l1p : (∑' j, amp p j) ^ 2 ≤ lapSq p / (4 * π ^ 2) := l1_le_lap hp p0
  have l1v : (∑' j, amp v j) ^ 2 ≤ Real.sqrt (gradSq v * lapSq v) / (2 * π) := (l1_sq_le hv v0).2
  refine absorb (A := ∑' j, amp p j) (b := ∑' j, amp v j) hν (gradSq_nonneg' v) (lapSq_nonneg' v)
    (gradSq_nonneg' p) (lapSq_nonneg' p) Ap Av (grad_le_lap hv) l1p l1v small ?_
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)

def Xb (ν R : ℝ) : ℝ := Mb ν R / (π ^ 2 * ν ^ 2)

def Kb (ν R : ℝ) : ℝ := Xb ν R / 2 + 27 * Xb ν R ^ 2 / 32

set_option maxHeartbeats 1000000 in

theorem near_bound (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a)
    (hu : MildSolution 2 ν T u₀ u) (hU : MildSolution 2 ν T a U)
    (small : gradSq (u₀ - a) * Real.exp (Kb ν (gradSq a)) < π ^ 2 * ν ^ 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t - U t) < π ^ 2 * ν ^ 2 := by
  have π0 := Real.pi_pos
  have hT : 0 ≤ T := ht.1.trans ht.2
  set θ : ℝ := π ^ 2 * ν ^ 2 with hθ
  set Gv : ℝ → ℝ := fun s => gradSq (u s - U s) with hGv
  set H : ℝ → ℝ := fun s => lapSq (U s) with hH
  set M : ℝ := Mb ν (gradSq a) with hM
  have M0 : 0 ≤ M := by
    rw [hM]; unfold Mb
    exact mul_nonneg (gradSq_nonneg' _) (Real.exp_pos _).le
  set Cs : ℝ := 1 / (2 * π ^ 2 * ν) + 27 * M / (32 * π ^ 4 * ν ^ 3) with hCs
  have Cs0 : 0 ≤ Cs := by rw [hCs]; positivity
  obtain ⟨cG, dG⟩ := diff_deriv hν hu hU D Da
  have cH : ContinuousOn H (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont hν hU Da 2
  have hHint : ∀ s ∈ Icc (0:ℝ) T, IntervalIntegrable H volume 0 s := fun s hs =>
    (cH.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have cI : ContinuousOn (fun s => ∫ r in (0:ℝ)..s, H r) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hHint T (right_mem_Icc.2 hT))
      (left_mem_uIcc)
    rwa [uIcc_of_le hT] at this
  have G0 : Gv 0 = gradSq (u₀ - a) := by simp only [hGv, hu.initial, hU.initial]
  have expK : 1 ≤ Real.exp (Kb ν (gradSq a)) := by
    refine Real.one_le_exp ?_
    unfold Kb Xb
    rw [← hM]
    have : 0 ≤ M / (π ^ 2 * ν ^ 2) := div_nonneg M0 (by positivity)
    positivity
  have start : Gv 0 < θ := by
    rw [G0]
    exact lt_of_le_of_lt (le_mul_of_one_le_right (gradSq_nonneg' _) expK) small
  by_contra bad
  rw [not_lt] at bad
  set S : Set ℝ := Icc 0 T ∩ Gv ⁻¹' Ici θ with hS
  have Sc : IsClosed S := cG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have Sne : S.Nonempty := ⟨t, ht, bad⟩
  have Sb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have mem := Sc.csInf_mem Sne Sb
  set τ := sInf S with hτ
  have τI : τ ∈ Icc (0:ℝ) T := mem.1
  have τθ : θ ≤ Gv τ := mem.2
  have below : ∀ s ∈ Ico (0:ℝ) τ, Gv s < θ := by
    intro s hs
    by_contra c
    rw [not_lt] at c
    have : τ ≤ s := csInf_le Sb ⟨⟨hs.1, hs.2.le.trans τI.2⟩, c⟩
    exact absurd hs.2 (not_lt.2 this)
  have sub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl τI.2
  set Φ : ℝ → ℝ := fun s => Gv s * Real.exp (-(Cs * ∫ r in (0:ℝ)..s, H r)) with hΦ
  have anti : AntitoneOn Φ (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => (-(2 * ν) * lapSq (u s - U s)
          - 2 * ∑' k, waveSq k * (∑ c, star ((u s - U s) k c) * (nonlin (u s) k c - nonlin (U s) k c)).re) *
            Real.exp (-(Cs * ∫ r in (0:ℝ)..s, H r))
          + Gv s * (Real.exp (-(Cs * ∫ r in (0:ℝ)..s, H r)) * -(Cs * H s)))
      (convex_Icc _ _)
      ((cG.mono sub).mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul cI).neg.mono sub)))
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs ⊢
      have sT : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 τI.2⟩
      have sI := Ioo_subset_Icc_self sT
      have d3 : HasDerivAt (fun r => ∫ x in (0:ℝ)..r, H x) (H s) s :=
        intervalIntegral.integral_hasDerivAt_right (hHint s sI)
          ((cH.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s sT)
          (cH.continuousAt (Icc_mem_nhds sT.1 sT.2))
      exact ((dG s sT).mul (d3.const_mul Cs).neg.exp).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have sT : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 τI.2⟩
      have sI := Ioo_subset_Icc_self sT
      have gs : Gv s ≤ θ := (below s ⟨hs.1.le, hs.2⟩).le
      have hp : InHs 2 (U s) := hU.inHs s sI
      have hv : InHs 2 (u s - U s) := Jacobs.Geometry.Moments.inHs_sub (hu.inHs s sI) (hU.inHs s sI)
      have p0 : U s 0 = 0 := mean_along hU Da.mean sI
      have v0 : (u s - U s) 0 = 0 := by
        rw [Pi.sub_apply, mean_along hu D.mean sI, p0, sub_zero]
      have q := diff_le hν hp p0 hv v0 (by rw [← hθ]; exact gs)
      have eu : U s + (u s - U s) = u s := by abel
      rw [eu] at q
      have bU := (planar_bounds hν Da pl hU sI).1
      rw [← hM] at bU
      have gl := grad_le_lap hp
      have GU0 := gradSq_nonneg' (U s)
      have HU0 := lapSq_nonneg' (U s)
      have coef : lapSq (U s) / (2 * π ^ 2 * ν) + 27 * gradSq (U s) ^ 2 / (8 * π ^ 2 * ν ^ 3) ≤ Cs * H s := by
        have sq : gradSq (U s) ^ 2 ≤ M * (lapSq (U s) / (4 * π ^ 2)) := by
          have h4 : gradSq (U s) ≤ lapSq (U s) / (4 * π ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          rw [sq]
          exact mul_le_mul bU h4 GU0 M0
        have h5 : 27 * gradSq (U s) ^ 2 / (8 * π ^ 2 * ν ^ 3) ≤ 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U s) := by
          have := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 27 / (8 * π ^ 2 * ν ^ 3) by positivity)
          have e1 : 27 * gradSq (U s) ^ 2 / (8 * π ^ 2 * ν ^ 3)
              = 27 / (8 * π ^ 2 * ν ^ 3) * gradSq (U s) ^ 2 := by ring
          have e2 : 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U s)
              = 27 / (8 * π ^ 2 * ν ^ 3) * (M * (lapSq (U s) / (4 * π ^ 2))) := by
            field_simp; ring
          rw [e1, e2]; exact this
        have e3 : Cs * H s = lapSq (U s) / (2 * π ^ 2 * ν) + 27 * M / (32 * π ^ 4 * ν ^ 3) * lapSq (U s) := by
          simp only [hCs, hH]; ring
        rw [e3]; linarith
      have key := q.trans (mul_le_mul_of_nonneg_right coef (gradSq_nonneg' (u s - U s)))
      have E0 := (Real.exp_pos (-(Cs * ∫ r in (0:ℝ)..s, H r))).le
      have fin := mul_le_mul_of_nonneg_right key E0
      have eG : gradSq (u s - U s) = Gv s := rfl
      rw [eG] at fin
      nlinarith
  have m := anti (left_mem_Icc.2 τI.1) (right_mem_Icc.2 τI.1) τI.1
  have Φ0 : Φ 0 = Gv 0 := by simp [hΦ]
  rw [Φ0, G0] at m
  have total : Cs * ∫ r in (0:ℝ)..τ, H r ≤ Kb ν (gradSq a) := by
    have b := (planar_bounds hν Da pl hU τI).2
    rw [← hM] at b
    have I : ∫ r in (0:ℝ)..τ, H r ≤ M / ν := by
      rw [le_div_iff₀ hν, mul_comm]; exact b
    refine (mul_le_mul_of_nonneg_left I Cs0).trans (le_of_eq ?_)
    unfold Kb Xb
    rw [← hM, hCs]
    field_simp
    try ring
  have E1 : Real.exp (Cs * ∫ r in (0:ℝ)..τ, H r) ≤ Real.exp (Kb ν (gradSq a)) := Real.exp_le_exp.2 total
  have inv : Real.exp (-(Cs * ∫ r in (0:ℝ)..τ, H r)) * Real.exp (Cs * ∫ r in (0:ℝ)..τ, H r) = 1 := by
    rw [← Real.exp_add]; simp
  have m2 := mul_le_mul_of_nonneg_right m (Real.exp_pos (Cs * ∫ r in (0:ℝ)..τ, H r)).le
  simp only [hΦ] at m2
  rw [mul_assoc, inv, mul_one] at m2
  have m3 := m2.trans (mul_le_mul_of_nonneg_left E1 (gradSq_nonneg' _))
  exact absurd (lt_of_le_of_lt (τθ.trans m3) small) (lt_irrefl _)

theorem near_global (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a)
    (small : gradSq (u₀ - a) * Real.exp (Kb ν (gradSq a)) < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * Mb ν (gradSq a) + 2 * (π ^ 2 * ν ^ 2) := by
  obtain ⟨U, Usol, _⟩ := planar_global hν Da pl
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    u₀ (D.smooth 2) D.div
  have bound : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u → gradSq (u T) ≤ 2 * Mb ν (gradSq a) + 2 * (π ^ 2 * ν ^ 2) := by
    intro T hT hu
    have v := near_bound hν D Da pl hu (Usol T hT) small (t := T) ⟨hT, le_rfl⟩
    have bU := (planar_bounds hν Da pl (Usol T hT) (t := T) ⟨hT, le_rfl⟩).1
    have h1 : InHs 2 (U T) := (Usol T hT).inHs T ⟨hT, le_rfl⟩
    have h2 : InHs 2 (u T - U T) :=
      Jacobs.Geometry.Moments.inHs_sub (hu.inHs T ⟨hT, le_rfl⟩) h1
    have le : gradSq (u T) ≤ 2 * gradSq (U T) + 2 * gradSq (u T - U T) := by
      unfold gradSq
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_grad h1).mul_left 2).tsum_add ((summable_grad h2).mul_left 2)]
      refine (summable_grad (hu.inHs T ⟨hT, le_rfl⟩)).tsum_le_tsum (fun k => ?_)
        (((summable_grad h1).mul_left 2).add ((summable_grad h2).mul_left 2))
      have m : modeE (u T) k ≤ 2 * modeE (U T) k + 2 * modeE (u T - U T) k := by
        unfold modeE
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        have t : ‖u T k c‖ ≤ ‖U T k c‖ + ‖(u T - U T) k c‖ := by
          have e : u T k c = U T k c + (u T - U T) k c := by
            rw [Pi.sub_apply, Pi.sub_apply]; ring
          rw [e]; exact norm_add_le _ _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖U T k c‖ - ‖(u T - U T) k c‖)]
      have := mul_le_mul_of_nonneg_left m (Jacobs.Geometry.Agmon.waveSq_nn k)
      nlinarith
    linarith
  have sol : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
    intro T hT
    by_cases htop : Tstar = ⊤
    · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
    exfalso
    refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
      (2 * Mb ν (gradSq a) + 2 * (π ^ 2 * ν ^ 2)) fun t t0 tlt => ?_
    exact bound t t0 (hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt))
  exact ⟨u, sol, fun t ht => bound t ht (sol t ht)⟩

def zav (f : Field) : Field := fun k => if k 2 = 0 then f k else 0

lemma zav_planar (f : Field) : Planar (zav f) := fun k hk => by simp [zav, hk]

lemma zav_data (D : Data f) : Data (zav f) := by
  have le : ∀ k c, ‖zav f k c‖ ≤ ‖f k c‖ := fun k c => by
    unfold zav; split_ifs <;> simp
  refine ⟨fun r => (Jacobs.Geometry.Duration.hs_mono le (D.smooth r)).1, fun k => ?_, fun k i => ?_, ?_⟩
  · unfold zav
    split_ifs
    · exact D.div k
    · simp
  · have e : ((-k) 2 = 0) ↔ (k 2 = 0) := by simp
    unfold zav
    by_cases h : k 2 = 0
    · rw [if_pos (e.2 h), if_pos h]; exact D.real k i
    · rw [if_neg (mt e.1 h), if_neg h]; simp
  · unfold zav
    simp [D.mean]

theorem zav_global (hν : 0 < ν) (D : Data u₀)
    (small : gradSq (u₀ - zav u₀) * Real.exp (Kb ν (gradSq (zav u₀))) < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
  obtain ⟨u, sol, _⟩ := near_global hν D (zav_data D) (zav_planar u₀) small
  exact ⟨u, sol⟩

theorem solTorus_near {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (D : Data (coeff (E34P4.shiftMean c3)))
    (small : gradSq (coeff (E34P4.shiftMean c3) - zav (coeff (E34P4.shiftMean c3)))
        * Real.exp (Kb ν (gradSq (zav (coeff (E34P4.shiftMean c3))))) < π ^ 2 * ν ^ 2) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_of_global hν c3 h1 h2 (zav_global hν D small)

theorem solTorus_synth_near {ν : ℝ} (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a)
    (small : gradSq (u₀ - a) * Real.exp (Kb ν (gradSq a)) < π ^ 2 * ν ^ 2) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce := by
  obtain ⟨u, sol, _⟩ := near_global hν D Da pl small
  exact Jacobs.Geometry.Middle.solTorus_synth_of_global hν D ⟨u, sol⟩

end Jacobs.Geometry.Near

end
