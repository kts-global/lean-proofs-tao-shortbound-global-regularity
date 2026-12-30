import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2c
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K5.HeatCont
import OpenObligations.K5.K5c
import OpenObligations.K5.Smooth

section S1

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Uniq (duhamelOf)

namespace E35P1

def Bdd0 (T : ℝ) (u : ℝ → Field) (σ : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, InHs σ (u t) ∧ hsNormSq σ (u t) ≤ M ^ 2

lemma hsNormSq_mono {r r' : ℝ} (h : r ≤ r') {f : Field} (hf : InHs r' f) : hsNormSq r f ≤ hsNormSq r' f := by
  unfold hsNormSq hsNormSqS
  refine Finset.sum_le_sum fun i _ => ?_
  have hf' : Summable fun k => weight r' k ^ 2 * ‖f k i‖ ^ 2 := hf i
  have hf'' : Summable fun k => weight r k ^ 2 * ‖f k i‖ ^ 2 := OpenObligations.Torus.Smooth.inHs_mono h hf i
  refine hf''.tsum_le_tsum (fun k => ?_) hf'
  have hw0 : 0 ≤ weight r k := (OpenObligations.Torus.Uniq.wpos r k).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 (OpenObligations.Torus.Smooth.weight_mono h k) 2) (sq_nonneg _)

theorem bdd0_base (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field) (hu : MildSolution s ν T u₀ u) : Bdd0 T u s := by
  obtain ⟨M, hM0, hM⟩ := OpenObligations.Torus.Uniq.bounded_on_Icc s T u hu.inHs hu.continuous
  exact ⟨M, hM0, fun t ht => ⟨hu.inHs t ht, hM t ht⟩⟩

theorem step0 (s ν T θ : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hT : 0 ≤ T)
    (u₀ : Field) (u : ℝ → Field) (hu : MildSolution s ν T u₀ u) (σ : ℝ) (hσ : s ≤ σ)
    (hu₀ : InHs (σ + θ) u₀) (hB : Bdd0 T u σ) : Bdd0 T u (σ + θ) := by
  have hσ' : 3 / 2 < σ := lt_of_lt_of_le hs hσ
  obtain ⟨CN, hCN, hN⟩ := OpenObligations.Torus.NC.nonconservative_estimate σ hσ'
  obtain ⟨CG, hCG, hG⟩ := OpenObligations.Torus.Smooth.duhamel_gain (σ - 1) θ ν hθ0 hθ1 hν
  obtain ⟨M, hM0, hM⟩ := hB
  have hB'0 : 0 ≤ Real.sqrt CN * M ^ 2 := by positivity
  have hd : 0 < 1 - (1 + θ) / 2 := by linarith
  refine ⟨Real.sqrt (2 * hsNormSq (σ + θ) u₀ + 2 * (Real.sqrt CG * (Real.sqrt CN * M ^ 2) *
        (T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)))) ^ 2), Real.sqrt_nonneg _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hdu : u t = heat ν t u₀ - duhamelOf ν t (OpenObligations.Torus.K5c.Gf u) := by
    funext k
    exact hu.duhamel t ht k
  have hGb : ∀ τ ∈ Icc (0 : ℝ) t, InHs (σ - 1) (OpenObligations.Torus.K5c.Gf u τ) ∧
      hsNormSq (σ - 1) (OpenObligations.Torus.K5c.Gf u τ) ≤ (Real.sqrt CN * M ^ 2) ^ 2 := by
    intro τ hτ
    have hm := hM τ ⟨hτ.1, hτ.2.trans htT⟩
    obtain ⟨h1, h2⟩ := hN (u τ) (u τ) hm.1 hm.1
    refine ⟨h1, h2.trans ?_⟩
    have hn := hsNormSq_nn σ (u τ)
    have e2 : (Real.sqrt CN * M ^ 2) ^ 2 = CN * M ^ 2 * M ^ 2 := by rw [mul_pow, Real.sq_sqrt hCN.le]; ring
    rw [e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hCN.le) hm.2 hn (by positivity)
  obtain ⟨hDI0, hDn0⟩ := hG (OpenObligations.Torus.K5c.Gf u) t (Real.sqrt CN * M ^ 2) ht0 hB'0 hGb
  have eσ : σ - 1 + (1 + θ) = σ + θ := by ring
  rw [eσ] at hDI0 hDn0
  have hmono : t + ν ^ (-((1 + θ) / 2)) * (t ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) ≤
      T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) := by
    have h1 : t ^ (1 - (1 + θ) / 2) ≤ T ^ (1 - (1 + θ) / 2) := Real.rpow_le_rpow ht0 htT hd.le
    have h2 := div_le_div_of_nonneg_right h1 hd.le
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν.le (-((1 + θ) / 2)))
    linarith
  have hS0 : 0 ≤ t + ν ^ (-((1 + θ) / 2)) * (t ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) := by
    have h5 := Real.rpow_nonneg ht0 (1 - (1 + θ) / 2)
    have h6 := Real.rpow_nonneg hν.le (-((1 + θ) / 2))
    have h7 := div_nonneg h5 hd.le
    nlinarith [mul_nonneg h6 h7]
  have hDn : hsNormSq (σ + θ) (duhamelOf ν t (OpenObligations.Torus.K5c.Gf u)) ≤
      (Real.sqrt CG * (Real.sqrt CN * M ^ 2) *
        (T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)))) ^ 2 := by
    refine hDn0.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  obtain ⟨hHI, hHn⟩ := OpenObligations.Torus.HeatCont.heat_contract (σ + θ) ν t hν ht0 u₀ hu₀
  rw [hdu]
  refine ⟨inHs_sub hHI hDI0, ?_⟩
  rw [Real.sq_sqrt (add_nonneg (mul_nonneg two_pos.le (hsNormSq_nn _ _)) (by positivity))]
  have := OpenObligations.Torus.Uniq.hsNormSq_sub_le hHI hDI0
  linarith

theorem closed_bdd_all (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) : ∀ n : ℕ, Bdd0 T u (2 + (n : ℝ) * (1 / 2)) := by
  intro n
  induction n with
  | zero => simpa using bdd0_base 2 ν T u₀ u hu
  | succ n ih =>
    have h := step0 2 ν T (1 / 2) (by norm_num) hν (by norm_num) (by norm_num) hT u₀ u hu (2 + (n : ℝ) * (1 / 2))
      (by have : (0 : ℝ) ≤ (n : ℝ) * (1 / 2) := by positivity
          linarith) (hall _) ih
    have e : 2 + (n : ℝ) * (1 / 2) + 1 / 2 = 2 + ((n + 1 : ℕ) : ℝ) * (1 / 2) := by push_cast; ring
    rwa [e] at h

theorem closed_all_orders (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) :
    ∀ r : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, InHs r (u t) ∧ hsNormSq r (u t) ≤ M ^ 2 := by
  intro r
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (r - 2))
  obtain ⟨M, hM0, hM⟩ := closed_bdd_all ν T hν hT u₀ hall u hu n
  have hr : r ≤ 2 + (n : ℝ) * (1 / 2) := by linarith
  refine ⟨M, hM0, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hM t ht
  exact ⟨OpenObligations.Torus.Smooth.inHs_mono hr h1, (hsNormSq_mono hr h1).trans h2⟩

#print axioms step0
#print axioms closed_bdd_all
#print axioms closed_all_orders

end E35P1

end S1

section S1b

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity

namespace E35P1b

lemma F_cont (ν T : ℝ) (u₀ : Field) (u : ℝ → Field) (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun τ => (lerayField (nonlin (u τ))) k a) (Icc 0 T) := by
  have h := duhamel_integrand_continuousOn 2 0 (by norm_num) T u hu.inHs hu.continuous 0 k
  have h2 := (continuousOn_pi.1 h) a
  refine h2.congr (fun τ _ => ?_)
  simp [heatMult]

theorem fixed_mode_deriv (ν T : ℝ) (hT : 0 ≤ T) (u₀ : Field) (u : ℝ → Field) (hu : MildSolution 2 ν T u₀ u)
    (k : Mode) (a : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u s k a)
      (-((ν * waveSq k : ℝ) : ℂ) * u t k a - (lerayField (nonlin (u t))) k a) (Icc 0 T) t := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ν * waveSq k := ⟨_, rfl⟩
  have hFc : ContinuousOn (fun τ => (lerayField (nonlin (u τ))) k a) (Icc 0 T) := F_cont ν T u₀ u hu k a
  let F' : ℝ → ℂ := Set.IccExtend hT (fun x : Icc (0 : ℝ) T => (lerayField (nonlin (u x))) k a)
  have hF'c : Continuous F' := continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 hFc)
  have hF'eq : ∀ τ ∈ Icc (0 : ℝ) T, F' τ = (lerayField (nonlin (u τ))) k a := by
    intro τ hτ
    simp only [F']
    rw [Set.IccExtend_of_mem hT _ hτ]
  let G : ℝ → ℂ := fun τ => ((Real.exp (c * τ) : ℝ) : ℂ) * F' τ
  have hGc : Continuous G := by
    have h1 : Continuous fun τ : ℝ => ((Real.exp (c * τ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact h1.mul hF'c
  let H : ℝ → ℂ := fun s => ∫ τ in (0 : ℝ)..s, G τ
  have hH : HasDerivAt H (G t) t := (hGc.integral_hasStrictDerivAt 0 t).hasDerivAt
  let ut : ℝ → ℂ := fun s => ((Real.exp (-(c * s)) : ℝ) : ℂ) * (u₀ k a - H s)
  have hE : HasDerivAt (fun s : ℝ => ((Real.exp (-(c * s)) : ℝ) : ℂ)) (((Real.exp (-(c * t)) * (-c) : ℝ)) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) t :=
      (((hasDerivAt_id t).const_mul c).neg).congr_deriv (by simp)
    exact (h1.exp).ofReal_comp
  have hut : HasDerivAt ut (((Real.exp (-(c * t)) * (-c) : ℝ) : ℂ) * (u₀ k a - H t) + ((Real.exp (-(c * t)) : ℝ) : ℂ) * (-(G t))) t :=
    hE.mul (hH.const_sub (u₀ k a))
  have hrep : ∀ s ∈ Icc (0 : ℝ) T, u s k a = ut s := by
    intro s hs
    have h := congrFun (hu.duhamel s hs k) a
    have hint := mild_duhamel_integrable 2 ν T (by norm_num) u₀ u hu s hs k
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) a) hint
    simp only [ContinuousLinearMap.proj_apply] at hcomm
    rw [Pi.sub_apply, ← hcomm] at h
    have hint_eq : ∫ τ in (0 : ℝ)..s, ((heatMult ν (s - τ) k : ℝ) : ℂ) * (lerayField (nonlin (u τ))) k a
        = ((Real.exp (-(c * s)) : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..s, G τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      have hτ' : τ ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le hs.1] at hτ
        exact ⟨hτ.1, hτ.2.trans hs.2⟩
      show ((heatMult ν (s - τ) k : ℝ) : ℂ) * (lerayField (nonlin (u τ))) k a =
        ((Real.exp (-(c * s)) : ℝ) : ℂ) * (((Real.exp (c * τ) : ℝ) : ℂ) * F' τ)
      rw [hF'eq τ hτ']
      have : heatMult ν (s - τ) k = Real.exp (-(c * s)) * Real.exp (c * τ) := by
        unfold heatMult
        rw [← Real.exp_add, hc]
        congr 1
        ring
      rw [this]
      push_cast
      ring
    have hs0 : heatMult ν s k = Real.exp (-(c * s)) := by
      unfold heatMult; rw [hc]
    rw [h, hint_eq, hs0]
    simp only [ut, H]
    ring
  have hcongr : HasDerivWithinAt (fun s => u s k a)
      (((Real.exp (-(c * t)) * (-c) : ℝ) : ℂ) * (u₀ k a - H t) + ((Real.exp (-(c * t)) : ℝ) : ℂ) * (-(G t))) (Icc 0 T) t :=
    (hut.hasDerivWithinAt (s := Icc 0 T)).congr (fun s hs => hrep s hs) (hrep t ht)
  have hval : ((Real.exp (-(c * t)) * (-c) : ℝ) : ℂ) * (u₀ k a - H t) + ((Real.exp (-(c * t)) : ℝ) : ℂ) * (-(G t))
      = -(c : ℂ) * u t k a - (lerayField (nonlin (u t))) k a := by
    have e1 : u t k a = ut t := hrep t ht
    have e2 : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
    have e3 : G t = ((Real.exp (c * t) : ℝ) : ℂ) * (lerayField (nonlin (u t))) k a := by
      simp only [G]; rw [hF'eq t ht]
    have e2' : ((Real.exp (-(c * t)) : ℝ) : ℂ) * ((Real.exp (c * t) : ℝ) : ℂ) = 1 := by exact_mod_cast e2
    rw [e1, e3]
    simp only [ut]
    push_cast at e2' ⊢
    linear_combination (-(lerayField (nonlin (u t))) k a) * e2'
  exact hcongr.congr_deriv (hval.trans (by rw [hc]))

#print axioms fixed_mode_deriv

end E35P1b

end S1b

section S1c

open scoped BigOperators Real
open OpenObligations.Torus

namespace E35P1c

lemma modeSq_pos (k : Mode) (hk : k ≠ 0) : 0 < modeSq k := by
  unfold modeSq
  by_contra h
  have h' := not_lt.1 h
  have h0 : ∑ i, ((k i : ℤ) : ℝ) ^ 2 = 0 := le_antisymm h' (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h0
  apply hk
  funext i
  have := h1 i (Finset.mem_univ i)
  simpa using this

theorem nonlin_zero_mode (u : Field) (hd : DivFree u) (a : Fin 3) : nonlin u 0 a = 0 := by
  unfold nonlin
  have h : ∀ j : Mode, (∑ i, u j i * (((0 : Mode) - j) i : ℂ)) = 0 := by
    intro j
    have e : ∑ i, u j i * (((0 : Mode) - j) i : ℂ) = -(∑ i, (j i : ℂ) * u j i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, Int.cast_neg]
      ring
    rw [e, hd j]
    simp
  simp only [h, zero_mul, tsum_zero, mul_zero]

noncomputable def phat (w : Field) (k : Mode) : ℂ :=
  if k = 0 then 0 else -(∑ i, (k i : ℂ) * nonlin w k i) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ))

theorem pressure_identity (w : Field) (hd : DivFree w) (k : Mode) (a : Fin 3) :
    nonlin w k a - (lerayField (nonlin w)) k a = -(2 * π * Complex.I) * (k a : ℂ) * phat w k := by
  by_cases hk : k = 0
  · subst hk
    simp [lerayField, leray, phat, nonlin_zero_mode w hd a]
  · have hq : ((modeSq k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modeSq_pos k hk).ne'
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    simp only [lerayField, leray, phat, if_neg hk]
    field_simp
    ring

theorem phat_plus_fails (w : Field) (k : Mode) (a : Fin 3) (hk : k ≠ 0) :
    nonlin w k a - (lerayField (nonlin w)) k a = -(2 * π * Complex.I) * (k a : ℂ) * (-(phat w k)) ↔
      (k a : ℂ) * (∑ i, (k i : ℂ) * nonlin w k i) = 0 := by
  have hq : ((modeSq k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modeSq_pos k hk).ne'
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [lerayField, leray, phat, if_neg hk]
  constructor
  · intro h
    field_simp at h
    linear_combination (1 / 2 : ℂ) * h
  · intro h
    field_simp
    linear_combination (2 : ℂ) * h

#print axioms nonlin_zero_mode
#print axioms pressure_identity
#print axioms phat_plus_fails

end E35P1c

end S1c

section S2

open scoped BigOperators Real
open Set OpenObligations.Torus OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace E35P2W

noncomputable section

lemma weight_add (a b : ℝ) (k : Mode) : weight a k * weight b k = weight (a + b) k := by
  have hpos : 0 < 1 + modeSq k := by linarith [modeSq_nn k]
  unfold weight
  rw [← Real.rpow_add hpos]
  congr 1; ring

theorem hs_to_wl1 (s m : ℝ) (hsm : 3 / 2 < s - m) (f : Mode → ℂ) (hf : InHsS s f) :
    Summable (fun k => weight m k * ‖f k‖) ∧
    (∑' k, weight m k * ‖f k‖) ^ 2 ≤ K0 (s - m) * hsNormSqS s f := by
  set g : Mode → ℂ := fun k => ((weight m k : ℝ) : ℂ) * f k with hg
  have hgn : ∀ k, ‖g k‖ = weight m k * ‖f k‖ := fun k => by
    simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nn m k)]
  have hgs : ∀ k, weight (s - m) k ^ 2 * ‖g k‖ ^ 2 = weight s k ^ 2 * ‖f k‖ ^ 2 := fun k => by
    have hw := weight_add (s - m) m k
    rw [sub_add_cancel] at hw
    rw [hgn, ← hw]; ring
  have hg' : InHsS (s - m) g := hf.congr (fun k => (hgs k).symm)
  have hnorm : hsNormSqS (s - m) g = hsNormSqS s f := by
    unfold hsNormSqS; exact tsum_congr hgs
  obtain ⟨h1, h2⟩ := l1_sq_bound (s - m) hsm g hg'
  have e2 : ∑' j, ‖g j‖ = ∑' k, weight m k * ‖f k‖ := tsum_congr hgn
  rw [e2, hnorm] at h2
  exact ⟨h1.congr hgn, h2⟩

lemma modeSq_le (j l : Mode) : modeSq (j + l) ≤ 2 * modeSq j + 2 * modeSq l := by
  unfold modeSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]; push_cast
  nlinarith [sq_nonneg (((j i : ℤ) : ℝ) - ((l i : ℤ) : ℝ))]

theorem weight_peetre (m : ℝ) (hm : 0 ≤ m) (j l : Mode) :
    weight m (j + l) ≤ 2 ^ (m / 2) * (weight m j * weight m l) := by
  have hj := modeSq_nn j
  have hl := modeSq_nn l
  have h : 1 + modeSq (j + l) ≤ 2 * ((1 + modeSq j) * (1 + modeSq l)) := by
    nlinarith [modeSq_le j l, mul_nonneg hj hl]
  have h0 : (0 : ℝ) ≤ 1 + modeSq (j + l) := by linarith [modeSq_nn (j + l)]
  unfold weight
  calc (1 + modeSq (j + l)) ^ (m / 2) ≤ (2 * ((1 + modeSq j) * (1 + modeSq l))) ^ (m / 2) :=
        Real.rpow_le_rpow h0 h (by linarith)
    _ = 2 ^ (m / 2) * ((1 + modeSq j) ^ (m / 2) * (1 + modeSq l) ^ (m / 2)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by linarith) (by linarith)]

def shearEquiv : (Mode × Mode) ≃ (Mode × Mode) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by simp
  right_inv q := by simp

theorem young_l1 (F G : Mode → ℝ) (hF0 : ∀ j, 0 ≤ F j) (hG0 : ∀ j, 0 ≤ G j)
    (hF : Summable F) (hG : Summable G) :
    (∀ k, Summable (fun j => F j * G (k - j))) ∧
    Summable (fun k => ∑' j, F j * G (k - j)) ∧
    ∑' k, ∑' j, F j * G (k - j) = (∑' j, F j) * (∑' j, G j) := by
  have hH : Summable (fun p : Mode × Mode => F p.1 * G p.2) :=
    Summable.mul_of_nonneg hF hG (fun j => hF0 j) (fun j => hG0 j)
  have hK : Summable (fun q : Mode × Mode => F q.2 * G (q.1 - q.2)) :=
    (shearEquiv.symm.summable_iff (f := fun p : Mode × Mode => F p.1 * G p.2)).2 hH
  have e1 : ∑' q : Mode × Mode, F q.2 * G (q.1 - q.2) = ∑' p : Mode × Mode, F p.1 * G p.2 :=
    shearEquiv.symm.tsum_eq (fun p : Mode × Mode => F p.1 * G p.2)
  refine ⟨fun k => hK.prod_factor k, hK.prod, ?_⟩
  have e2 := hK.tsum_prod
  have e3 := Summable.tsum_mul_tsum hF hG hH
  rw [← e1] at e3
  rw [e2] at e3
  exact e3.symm

lemma nform_pointwise (m : ℝ) (hm : 0 ≤ m) (b c : Field) (α : Fin 3) (k : Mode)
    (hY : Summable (fun j => (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖))) :
    weight m k * ‖Nform k α b c‖ ≤
      2 ^ (m / 2) * ∑' j, (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖) := by
  have hterm : ∀ j, weight m k * ‖(∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖ ≤
      2 ^ (m / 2) * ((weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖)) := by
    intro j
    have h1 := weight_peetre m hm j (k - j)
    have e : j + (k - j) = k := by abel
    rw [e] at h1
    have h2 := norm_dot_le b j (k - j)
    have h3 := weight_add m 1 (k - j)
    rw [norm_mul]
    have hA := Acomp_nn b j
    have hw1 := weight_nn m j
    have hw2 := weight_nn m (k - j)
    have hw3 := weight_nn 1 (k - j)
    have hn := norm_nonneg (c (k - j) α)
    have hp : (0 : ℝ) ≤ 2 ^ (m / 2) := by positivity
    calc weight m k * (‖∑ i, b j i * ((k - j) i : ℂ)‖ * ‖c (k - j) α‖)
        ≤ (2 ^ (m / 2) * (weight m j * weight m (k - j))) *
          ((Acomp b j * weight 1 (k - j)) * ‖c (k - j) α‖) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hn) (by positivity)
          exact mul_nonneg hp (mul_nonneg hw1 hw2)
      _ = 2 ^ (m / 2) * ((weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖)) := by
          rw [← h3]; ring
  have hsm : Summable (fun j => weight m k * ‖(∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nn m k) (norm_nonneg _)) hterm (hY.mul_left _)
  have hnorm : Summable (fun j => ‖(∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖) :=
    (summable_mul_left_iff (ne_of_gt (weight_pos m k))).1 hsm
  calc weight m k * ‖Nform k α b c‖
      = weight m k * ‖∑' j, (∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖ := rfl
    _ ≤ weight m k * ∑' j, ‖(∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (weight_nn m k)
    _ = ∑' j, weight m k * ‖(∑ i, b j i * ((k - j) i : ℂ)) * c (k - j) α‖ := (tsum_mul_left).symm
    _ ≤ ∑' j, 2 ^ (m / 2) * ((weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖)) :=
        hsm.tsum_le_tsum hterm (hY.mul_left _)
    _ = 2 ^ (m / 2) * ∑' j, (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖) :=
        tsum_mul_left

theorem wl1_nform (m : ℝ) (hm : 0 ≤ m) (b c : Field) (α : Fin 3)
    (hF : Summable (fun j => weight m j * Acomp b j)) (hG : Summable (fun l => weight (m + 1) l * ‖c l α‖)) :
    Summable (fun k => weight m k * ‖Nform k α b c‖) ∧
    ∑' k, weight m k * ‖Nform k α b c‖ ≤
      2 ^ (m / 2) * ((∑' j, weight m j * Acomp b j) * ∑' l, weight (m + 1) l * ‖c l α‖) := by
  obtain ⟨hpt, hsum, hval⟩ := young_l1 (fun j => weight m j * Acomp b j) (fun l => weight (m + 1) l * ‖c l α‖)
    (fun j => mul_nonneg (weight_nn m j) (Acomp_nn b j)) (fun l => mul_nonneg (weight_nn _ l) (norm_nonneg _)) hF hG
  have hb : ∀ k, weight m k * ‖Nform k α b c‖ ≤
      2 ^ (m / 2) * ∑' j, (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖) :=
    fun k => nform_pointwise m hm b c α k (hpt k)
  have hS : Summable (fun k => weight m k * ‖Nform k α b c‖) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nn m k) (norm_nonneg _)) hb (hsum.mul_left _)
  refine ⟨hS, ?_⟩
  calc ∑' k, weight m k * ‖Nform k α b c‖
      ≤ ∑' k, 2 ^ (m / 2) * ∑' j, (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖) :=
        hS.tsum_le_tsum hb (hsum.mul_left _)
    _ = 2 ^ (m / 2) * ∑' k, ∑' j, (weight m j * Acomp b j) * (weight (m + 1) (k - j) * ‖c (k - j) α‖) :=
        tsum_mul_left
    _ = 2 ^ (m / 2) * ((∑' j, weight m j * Acomp b j) * ∑' l, weight (m + 1) l * ‖c l α‖) := by
        rw [hval]

lemma acomp_summable (s m : ℝ) (hsm : 3 / 2 < s - m) (b : Field) (hb : InHs s b) :
    Summable (fun j => weight m j * Acomp b j) := by
  have h : ∀ i : Fin 3, Summable (fun j => weight m j * ‖b j i‖) := fun i =>
    (hs_to_wl1 s m hsm (fun k => b k i) (hb i)).1
  have e : (fun j => weight m j * Acomp b j) = fun j => ∑ i : Fin 3, weight m j * ‖b j i‖ := by
    funext j; unfold Acomp; rw [Finset.mul_sum]
  rw [e]
  exact summable_sum (fun i _ => h i)

theorem wl1_nonlin_hs (s m : ℝ) (hm : 0 ≤ m) (hs : m + 5 / 2 < s) (b c : Field)
    (hb : InHs s b) (hc : InHs s c) (α : Fin 3) :
    Summable (fun k => weight m k * ‖nonlin2 b c k α‖) ∧
    ∑' k, weight m k * ‖nonlin2 b c k α‖ ≤
      (2 * π) * 2 ^ (m / 2) * ((∑' j, weight m j * Acomp b j) * ∑' l, weight (m + 1) l * ‖c l α‖) := by
  have hF := acomp_summable s m (by linarith) b hb
  have hG := (hs_to_wl1 s (m + 1) (by linarith) (fun k => c k α) (hc α)).1
  obtain ⟨h1, h2⟩ := wl1_nform m hm b c α hF hG
  have hn : ∀ k, ‖nonlin2 b c k α‖ = (2 * π) * ‖Nform k α b c‖ := fun k => by
    show ‖(2 * π * Complex.I) * Nform k α b c‖ = _
    rw [norm_mul]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  have e : (fun k => weight m k * ‖nonlin2 b c k α‖) = fun k => (2 * π) * (weight m k * ‖Nform k α b c‖) := by
    funext k; rw [hn]; ring
  rw [e]
  refine ⟨h1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc 2 * π * ∑' k, weight m k * ‖Nform k α b c‖
      ≤ 2 * π * (2 ^ (m / 2) * ((∑' j, weight m j * Acomp b j) * ∑' l, weight (m + 1) l * ‖c l α‖)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

lemma weight_two (k : Mode) : weight 2 k = 1 + modeSq k := by
  unfold weight
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

lemma waveSq_nn (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq; have := modeSq_nn k; positivity

lemma weight_mul_waveSq (m : ℝ) (k : Mode) : weight m k * waveSq k ≤ 4 * π ^ 2 * weight (m + 2) k := by
  rw [← weight_add m 2 k, weight_two]
  have h := weight_nn m k
  have hq := modeSq_nn k
  unfold waveSq
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg π)) h]

theorem wl1_symbol (m : ℝ) (f : Mode → ℂ) (hf : Summable (fun k => weight (m + 2) k * ‖f k‖)) :
    Summable (fun k => weight m k * (waveSq k * ‖f k‖)) ∧
    ∑' k, weight m k * (waveSq k * ‖f k‖) ≤ 4 * π ^ 2 * ∑' k, weight (m + 2) k * ‖f k‖ := by
  have hle : ∀ k, weight m k * (waveSq k * ‖f k‖) ≤ 4 * π ^ 2 * (weight (m + 2) k * ‖f k‖) := fun k => by
    have := mul_le_mul_of_nonneg_right (weight_mul_waveSq m k) (norm_nonneg (f k))
    linarith [this]
  have h0 : ∀ k, 0 ≤ weight m k * (waveSq k * ‖f k‖) := fun k =>
    mul_nonneg (weight_nn m k) (mul_nonneg (waveSq_nn k) (norm_nonneg _))
  have hS := Summable.of_nonneg_of_le h0 hle (hf.mul_left _)
  refine ⟨hS, ?_⟩
  calc ∑' k, weight m k * (waveSq k * ‖f k‖) ≤ ∑' k, 4 * π ^ 2 * (weight (m + 2) k * ‖f k‖) :=
        hS.tsum_le_tsum hle (hf.mul_left _)
    _ = _ := tsum_mul_left

lemma modeSq_pos (k : Mode) (hk : k ≠ 0) : 0 < modeSq k := by
  rcases (modeSq_nn k).lt_or_eq with h | h
  · exact h
  · exfalso; apply hk; funext i
    have h' : ∑ j, ((k j : ℤ) : ℝ) ^ 2 = 0 := h.symm
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (((k j : ℤ) : ℝ)))).1 h' i (Finset.mem_univ i)
    have h3 : ((k i : ℤ) : ℝ) = 0 := by simpa using h2
    simpa using h3

lemma abs_mul_le_modeSq (k : Mode) (a i : Fin 3) :
    |((k a : ℤ) : ℝ)| * |((k i : ℤ) : ℝ)| ≤ modeSq k := by
  have hsq : ∀ j : Fin 3, ((k j : ℤ) : ℝ) ^ 2 ≤ modeSq k := fun j => by
    unfold modeSq
    exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have h1 := hsq a
  have h2 := hsq i
  nlinarith [sq_nonneg (|((k a : ℤ) : ℝ)| - |((k i : ℤ) : ℝ)|), sq_abs ((k a : ℤ) : ℝ), sq_abs ((k i : ℤ) : ℝ)]

lemma acomp_leray_le (k : Mode) (w : Vec) : ∑ a, ‖leray k w a‖ ≤ 4 * ∑ a, ‖w a‖ := by
  have hw : 0 ≤ ∑ a, ‖w a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
  by_cases hk : k = 0
  · subst hk
    simp [leray]
    exact hw
  · have hq := modeSq_pos k hk
    set S : ℂ := ∑ i, (k i : ℂ) * w i with hS
    have hSn : ‖S‖ ≤ ∑ i, |((k i : ℤ) : ℝ)| * ‖w i‖ := by
      calc ‖S‖ ≤ ∑ i, ‖(k i : ℂ) * w i‖ := norm_sum_le _ _
        _ = ∑ i, |((k i : ℤ) : ℝ)| * ‖w i‖ := Finset.sum_congr rfl fun i _ => by
              rw [norm_mul]; congr 1; simp
    have hterm : ∀ a, ‖leray k w a‖ ≤ ‖w a‖ + ∑ i, ‖w i‖ := by
      intro a
      have e : leray k w a = w a - (S / ((modeSq k : ℝ) : ℂ)) * (k a : ℂ) := by simp [leray, hk, hS]
      rw [e]
      have h1 : ‖(S / ((modeSq k : ℝ) : ℂ)) * (k a : ℂ)‖ = ‖S‖ / modeSq k * |((k a : ℤ) : ℝ)| := by
        rw [norm_mul, norm_div]
        simp [Complex.norm_real, abs_of_pos hq]
      have h2 : ‖S‖ / modeSq k * |((k a : ℤ) : ℝ)| ≤ ∑ i, ‖w i‖ := by
        calc ‖S‖ / modeSq k * |((k a : ℤ) : ℝ)|
            ≤ (∑ i, |((k i : ℤ) : ℝ)| * ‖w i‖) / modeSq k * |((k a : ℤ) : ℝ)| := by gcongr
          _ = ∑ i, (|((k a : ℤ) : ℝ)| * |((k i : ℤ) : ℝ)| / modeSq k) * ‖w i‖ := by
              rw [Finset.sum_div, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i, ‖w i‖ := Finset.sum_le_sum fun i _ => by
              have h3 : |((k a : ℤ) : ℝ)| * |((k i : ℤ) : ℝ)| / modeSq k ≤ 1 :=
                (div_le_one hq).2 (abs_mul_le_modeSq k a i)
              calc (|((k a : ℤ) : ℝ)| * |((k i : ℤ) : ℝ)| / modeSq k) * ‖w i‖ ≤ 1 * ‖w i‖ :=
                    mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
                _ = ‖w i‖ := one_mul _
      calc ‖w a - (S / ((modeSq k : ℝ) : ℂ)) * (k a : ℂ)‖
          ≤ ‖w a‖ + ‖(S / ((modeSq k : ℝ) : ℂ)) * (k a : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖w a‖ + ∑ i, ‖w i‖ := by rw [h1]; linarith
    calc ∑ a, ‖leray k w a‖ ≤ ∑ a, (‖w a‖ + ∑ i, ‖w i‖) := Finset.sum_le_sum fun a _ => hterm a
      _ = 4 * ∑ a, ‖w a‖ := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, Finset.card_univ]
          ring

theorem wl1_leray_nonlin (s m : ℝ) (hm : 0 ≤ m) (hs : m + 5 / 2 < s) (u : Field) (hu : InHs s u) :
    Summable (fun k => weight m k * Acomp (lerayField (nonlin u)) k) ∧
    ∑' k, weight m k * Acomp (lerayField (nonlin u)) k ≤
      4 * ∑ α : Fin 3, ((2 * π) * 2 ^ (m / 2) *
        ((∑' j, weight m j * Acomp u j) * ∑' l, weight (m + 1) l * ‖u l α‖)) := by
  have hα : ∀ α : Fin 3, Summable (fun k => weight m k * ‖nonlin u k α‖) ∧
      ∑' k, weight m k * ‖nonlin u k α‖ ≤
        (2 * π) * 2 ^ (m / 2) * ((∑' j, weight m j * Acomp u j) * ∑' l, weight (m + 1) l * ‖u l α‖) :=
    fun α => wl1_nonlin_hs s m hm hs u u hu hu α
  have hAn : ∀ k, Acomp (lerayField (nonlin u)) k ≤ 4 * ∑ α, ‖nonlin u k α‖ := fun k => by
    unfold Acomp; exact acomp_leray_le k (nonlin u k)
  have hsumA : Summable (fun k => weight m k * ∑ α, ‖nonlin u k α‖) := by
    have e : (fun k => weight m k * ∑ α, ‖nonlin u k α‖) = fun k => ∑ α, weight m k * ‖nonlin u k α‖ := by
      funext k; rw [Finset.mul_sum]
    rw [e]
    exact summable_sum (fun α _ => (hα α).1)
  have hle : ∀ k, weight m k * Acomp (lerayField (nonlin u)) k ≤ 4 * (weight m k * ∑ α, ‖nonlin u k α‖) :=
    fun k => by
      have := mul_le_mul_of_nonneg_left (hAn k) (weight_nn m k)
      linarith [this]
  have hS : Summable (fun k => weight m k * Acomp (lerayField (nonlin u)) k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nn m k) (Acomp_nn _ k)) hle (hsumA.mul_left 4)
  refine ⟨hS, ?_⟩
  have hsum' : ∀ α ∈ (Finset.univ : Finset (Fin 3)), Summable (fun k => weight m k * ‖nonlin u k α‖) :=
    fun α _ => (hα α).1
  calc ∑' k, weight m k * Acomp (lerayField (nonlin u)) k
      ≤ ∑' k, 4 * (weight m k * ∑ α, ‖nonlin u k α‖) := hS.tsum_le_tsum hle (hsumA.mul_left 4)
    _ = 4 * ∑' k, ∑ α, weight m k * ‖nonlin u k α‖ := by
        rw [tsum_mul_left]
        congr 1
        exact tsum_congr fun k => by rw [Finset.mul_sum]
    _ = 4 * ∑ α, ∑' k, weight m k * ‖nonlin u k α‖ := by
        rw [Summable.tsum_finsetSum hsum']
    _ ≤ 4 * ∑ α : Fin 3, ((2 * π) * 2 ^ (m / 2) *
        ((∑' j, weight m j * Acomp u j) * ∑' l, weight (m + 1) l * ‖u l α‖)) := by
        gcongr with α _
        exact (hα α).2

#print axioms weight_mul_waveSq
#print axioms wl1_symbol
#print axioms acomp_leray_le
#print axioms wl1_leray_nonlin

end

end E35P2W

end S2

section S2f

open scoped BigOperators Real
open Set OpenObligations.Torus

namespace E35P2Fam

noncomputable section

lemma hsNormSqS_fin (s : ℝ) (S : Finset Mode) (f : Mode → ℂ) (h : ∀ k ∉ S, f k = 0) :
    hsNormSqS s f = ∑ k ∈ S, weight s k ^ 2 * ‖f k‖ ^ 2 := by
  unfold hsNormSqS
  exact tsum_eq_sum (fun k hk => by simp [h k hk])

lemma inHsS_fin (s : ℝ) (S : Finset Mode) (f : Mode → ℂ) (h : ∀ k ∉ S, f k = 0) : InHsS s f := by
  unfold InHsS
  exact summable_of_ne_finset_zero (s := S) (fun k hk => by simp [h k hk])

def ShearLike (w : Field) : Prop := (∀ k a, a ≠ 0 → w k a = 0) ∧ (∀ k, k 0 ≠ 0 → w k 0 = 0)

def FinSupp (u : Field) : Prop := ∃ S : Finset Mode, ∀ k ∉ S, ∀ a, u k a = 0

lemma nonlin_shear_zero (w : Field) (h : ShearLike w) : nonlin w = 0 := by
  funext k a
  show (2 * π * Complex.I) * ∑' j : Mode, (∑ i, w j i * ((k - j) i : ℂ)) * w (k - j) a = 0
  have key : ∀ j : Mode, (∑ i, w j i * ((k - j) i : ℂ)) * w (k - j) a = 0 := by
    intro j
    have hs : ∑ i, w j i * ((k - j) i : ℂ) = w j 0 * (((k - j) 0 : ℤ) : ℂ) := by
      rw [Fin.sum_univ_three, h.1 j 1 (by decide), h.1 j 2 (by decide)]; simp
    rw [hs]
    by_cases h0 : (k - j) 0 = 0
    · rw [h0]; simp
    · have hz : w (k - j) 0 = 0 := h.2 _ h0
      by_cases ha : a = 0
      · subst ha; rw [hz]; simp
      · rw [h.1 _ a ha]; simp
  have h2 : (∑' j : Mode, (∑ i, w j i * ((k - j) i : ℂ)) * w (k - j) a) = ∑' j : Mode, (0 : ℂ) := tsum_congr key
  rw [h2, tsum_zero, mul_zero]

lemma heat_shear (ν t : ℝ) (w : Field) (h : ShearLike w) : ShearLike (heat ν t w) := by
  refine ⟨fun k a ha => ?_, fun k hk => ?_⟩
  · simp [heat, h.1 k a ha]
  · simp [heat, h.2 k hk]

lemma lerayField_zero : lerayField (0 : Field) = 0 := by
  funext k a
  by_cases hk : k = 0 <;> simp [lerayField, leray, hk]

theorem heat_mild (s ν T : ℝ) (u₀ : Field) (hsh : ShearLike u₀) (hfs : FinSupp u₀) :
    MildSolution s ν T u₀ (fun t => heat ν t u₀) where
  initial := by
    funext k a
    simp [heat, heatMult]
  inHs := fun t _ => by
    obtain ⟨S, hS⟩ := hfs
    intro i
    exact inHsS_fin s S _ (fun k hk => by simp [heat, hS k hk])
  continuous := by
    intro t _ ε hε
    obtain ⟨S, hS⟩ := hfs
    have hg : ∀ t', hsNormSq s (heat ν t' u₀ - heat ν t u₀) =
        ∑ i : Fin 3, ∑ k ∈ S, weight s k ^ 2 *
          ((heatMult ν t' k - heatMult ν t k) ^ 2 * ‖u₀ k i‖ ^ 2) := by
      intro t'
      unfold hsNormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsNormSqS_fin s S _ (fun k hk => by simp [heat, hS k hk i])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, heat]
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc : Continuous (fun t' => ∑ i : Fin 3, ∑ k ∈ S, weight s k ^ 2 *
          ((heatMult ν t' k - heatMult ν t k) ^ 2 * ‖u₀ k i‖ ^ 2)) := by
      unfold heatMult; fun_prop
    have h0 : (∑ i : Fin 3, ∑ k ∈ S, weight s k ^ 2 *
          ((heatMult ν t k - heatMult ν t k) ^ 2 * ‖u₀ k i‖ ^ 2)) = 0 := by simp
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc.continuousAt ε hε
    refine ⟨δ, hδ, fun t' _ ht' => ?_⟩
    have := hδ' (by simpa [Real.dist_eq] using ht')
    rw [h0, Real.dist_eq, sub_zero] at this
    show hsNormSq s (heat ν t' u₀ - heat ν t u₀) < ε
    rw [hg t']
    exact lt_of_le_of_lt (le_abs_self _) this
  duhamel := by
    intro t _ k
    have hl : ∀ τ, lerayField (nonlin (heat ν τ u₀)) = 0 := fun τ => by
      rw [nonlin_shear_zero _ (heat_shear ν τ u₀ hsh), lerayField_zero]
    simp [hl]
    funext a
    simp [heat]

def kp (n : ℕ) : Mode := fun i => if i = 1 then (n : ℤ) else 0
def km (n : ℕ) : Mode := fun i => if i = 1 then -(n : ℤ) else 0

def amp (n : ℕ) : ℂ := ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) * (-Complex.I)

def fam (n : ℕ) : Field := fun k a =>
  if a = 0 then (if k = kp n then amp n else if k = km n then -amp n else 0) else 0

lemma neg_kp (n : ℕ) : -kp n = km n := by
  funext i; by_cases h : i = 1 <;> simp [kp, km, h]
lemma neg_km (n : ℕ) : -km n = kp n := by
  funext i; by_cases h : i = 1 <;> simp [kp, km, h]
lemma kp0 (n : ℕ) : kp n 0 = 0 := by simp [kp]
lemma km0 (n : ℕ) : km n 0 = 0 := by simp [km]
lemma kp_ne_km (n : ℕ) (hn : 1 ≤ n) : kp n ≠ km n := by
  intro h
  have := congrFun h 1
  simp [kp, km] at this
  omega

lemma fam_shear (n : ℕ) : ShearLike (fam n) := by
  refine ⟨fun k a ha => by simp [fam, ha], fun k hk => ?_⟩
  have h1 : k ≠ kp n := fun h => hk (by rw [h]; exact kp0 n)
  have h2 : k ≠ km n := fun h => hk (by rw [h]; exact km0 n)
  simp [fam, h1, h2]

lemma fam_finsupp (n : ℕ) : FinSupp (fam n) := by
  refine ⟨{kp n, km n}, fun k hk a => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [fam, hk.1, hk.2]

lemma fam_divfree (n : ℕ) : DivFree (fam n) := by
  intro k
  rw [Fin.sum_univ_three, (fam_shear n).1 k 1 (by decide), (fam_shear n).1 k 2 (by decide)]
  by_cases h : k 0 = 0
  · simp [h]
  · rw [(fam_shear n).2 k h]; simp

lemma star_amp (n : ℕ) : star (amp n) = -amp n := by
  simp [amp, Complex.star_def]

lemma star_amp' (n : ℕ) : (starRingEnd ℂ) (amp n) = -amp n := star_amp n

lemma fam_real (n : ℕ) (hn : 1 ≤ n) : IsRealField (fam n) := by
  intro k i
  by_cases hi : i = 0
  · subst hi
    by_cases h1 : k = kp n
    · subst h1
      rw [neg_kp]
      simp [fam, (kp_ne_km n hn).symm, star_amp, star_amp']
    · by_cases h2 : k = km n
      · subst h2
        rw [neg_km]
        simp [fam, (kp_ne_km n hn).symm, star_amp, star_amp']
      · have h3 : -k ≠ kp n := fun h => h2 (by
          have e : k = -kp n := by rw [← h]; simp
          rw [e, neg_kp])
        have h4 : -k ≠ km n := fun h => h1 (by
          have e : k = -km n := by rw [← h]; simp
          rw [e, neg_km])
        simp [fam, h1, h2, h3, h4]
  · simp [fam, hi]

lemma fam_smooth (n : ℕ) : ∀ r, InHs r (fam n) := fun r i =>
  match fam_finsupp n with
  | ⟨S, hS⟩ => inHsS_fin r S _ (fun k hk => hS k hk i)

lemma weight_sq (s : ℝ) (k : Mode) : weight s k ^ 2 = (1 + modeSq k) ^ s := by
  have hpos : 0 ≤ 1 + modeSq k := by
    have : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; push_cast; ring

lemma modeSq_kp (n : ℕ) : modeSq (kp n) = (n : ℝ) ^ 2 := by
  unfold modeSq
  simp [Fin.sum_univ_three, kp]

lemma modeSq_km (n : ℕ) : modeSq (km n) = (n : ℝ) ^ 2 := by
  unfold modeSq
  simp [Fin.sum_univ_three, km]

lemma norm_amp (n : ℕ) (hn : 1 ≤ n) : ‖amp n‖ = 1 / (2 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold amp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp

theorem fam_hsNormSq (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    hsNormSq s (fam n) = (1 + (n : ℝ) ^ 2) ^ s / (2 * (n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold hsNormSq
  rw [Fin.sum_univ_three]
  have hz : ∀ i : Fin 3, i ≠ 0 → hsNormSqS s (fun k => fam n k i) = 0 := fun i hi => by
    unfold hsNormSqS
    simp [(fam_shear n).1 _ i hi]
  rw [hz 1 (by decide), hz 2 (by decide)]
  unfold hsNormSqS
  rw [tsum_eq_sum (s := {kp n, km n}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [fam, hk.1, hk.2])]
  rw [Finset.sum_pair (kp_ne_km n hn)]
  have h1 : fam n (kp n) 0 = amp n := by simp [fam]
  have h2 : fam n (km n) 0 = -amp n := by
    simp [fam, (kp_ne_km n hn).symm]
  simp only [h1, h2, weight_sq, modeSq_kp, modeSq_km, norm_neg, norm_amp n hn]
  field_simp <;> ring

theorem fam_hs1_le (n : ℕ) (hn : 1 ≤ n) : hsNormSq 1 (fam n) ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fam_hsNormSq 1 n hn, Real.rpow_one]
  rw [div_le_one (by positivity)]
  nlinarith

theorem fam_hs2_ge (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ 2 / 2 ≤ hsNormSq 2 (fam n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [fam_hsNormSq 2 n hn, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) ^ 2)]

theorem fam_mild (s ν T : ℝ) (n : ℕ) :
    MildSolution s ν T (fam n) (fun t => heat ν t (fam n)) :=
  heat_mild s ν T (fam n) (fam_shear n) (fam_finsupp n)

theorem fam_h1_all_time (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    hsNormSq 1 (heat ν t (fam n)) ≤ 1 :=
  ((OpenObligations.Torus.HeatCont.heat_contract 1 ν t hν ht (fam n) (fam_smooth n 1)).2).trans (fam_hs1_le n hn)

theorem no_H1_only_bound (G : ℝ → ℝ) (hG : Monotone G) :
    ∃ n : ℕ, 1 ≤ n ∧ G (hsNorm 1 (fam n)) < hsNorm 2 (fam n) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |G 1| + 2)
  have hn1 : (1 : ℝ) ≤ n := by linarith [abs_nonneg (G 1)]
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  refine ⟨n, hn1', ?_⟩
  have hR : hsNorm 1 (fam n) ≤ 1 := by
    unfold hsNorm
    calc Real.sqrt (hsNormSq 1 (fam n)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (fam_hs1_le n hn1')
      _ = 1 := Real.sqrt_one
  have hG1 : G (hsNorm 1 (fam n)) ≤ |G 1| := (hG hR).trans (le_abs_self _)
  have hB : (n : ℝ) / 2 ≤ hsNorm 2 (fam n) := by
    unfold hsNorm
    have h1 : ((n : ℝ) / 2) ^ 2 ≤ hsNormSq 2 (fam n) := by
      have := fam_hs2_ge n hn1'
      nlinarith [sq_nonneg (n : ℝ)]
    calc (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (hsNormSq 2 (fam n)) := Real.sqrt_le_sqrt h1
  linarith [abs_nonneg (G 1)]

#print axioms nonlin_shear_zero
#print axioms heat_mild
#print axioms fam_real
#print axioms fam_divfree
#print axioms fam_hsNormSq
#print axioms fam_hs1_le
#print axioms fam_hs2_ge
#print axioms fam_mild
#print axioms fam_h1_all_time
#print axioms no_H1_only_bound

end

end E35P2Fam

end S2f

section S2r

open scoped BigOperators Real
open OpenObligations.Torus

namespace E35P2Real

noncomputable section

lemma term_conj (u : Field) (hr : IsRealField u) (k j : Mode) (a : Fin 3) :
    (∑ i, u j i * (((-k - j) i : ℤ) : ℂ)) * u (-k - j) a =
      -(star ((∑ i, u (-j) i * (((k - -j) i : ℤ) : ℂ)) * u (k - -j) a)) := by
  have h1 : ∀ i, u j i = star (u (-j) i) := fun i => by
    have := hr (-j) i
    rwa [neg_neg] at this
  have hp : (-k - j) = -(k - -j) := by abel
  have h2 : u (-k - j) a = star (u (k - -j) a) := by
    have := hr (k - -j) a
    rw [← hp] at this
    exact this
  have hP : star (∑ i, u (-j) i * (((k - -j) i : ℤ) : ℂ)) =
      ∑ i, star (u (-j) i) * (((k - -j) i : ℤ) : ℂ) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul']
    simp
  rw [star_mul', hP]
  have h3 : (∑ i, u j i * (((-k - j) i : ℤ) : ℂ)) =
      -(∑ i, star (u (-j) i) * (((k - -j) i : ℤ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, hp]
    simp
    ring
  rw [h3, h2]
  ring

theorem nonlin_conj (u : Field) (hr : IsRealField u) (k : Mode) (a : Fin 3) :
    nonlin u (-k) a = star (nonlin u k a) := by
  unfold nonlin
  have e1 : ∑' j : Mode, (∑ i, u j i * (((-k - j) i : ℤ) : ℂ)) * u (-k - j) a =
      ∑' j : Mode, -(star ((∑ i, u (-j) i * (((k - -j) i : ℤ) : ℂ)) * u (k - -j) a)) :=
    tsum_congr (fun j => term_conj u hr k j a)
  have e2 : ∑' j : Mode, star ((∑ i, u (-j) i * (((k - -j) i : ℤ) : ℂ)) * u (k - -j) a) =
      star (∑' j : Mode, (∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * u (k - j) a) := by
    rw [Complex.star_def, Complex.conj_tsum]
    exact (Equiv.neg Mode).tsum_eq (fun j => (starRingEnd ℂ) ((∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * u (k - j) a))
  show (2 * π * Complex.I) * ∑' j : Mode, (∑ i, u j i * (((-k - j) i : ℤ) : ℂ)) * u (-k - j) a =
    star ((2 * π * Complex.I) * ∑' j : Mode, (∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * u (k - j) a)
  rw [e1, tsum_neg, e2, star_mul']
  have hs : star (2 * (π : ℂ) * Complex.I) = -(2 * π * Complex.I) := by
    simp [Complex.star_def]
  rw [hs]
  ring

lemma modeSq_neg (k : Mode) : modeSq (-k) = modeSq k := by
  unfold modeSq
  simp

def phat (w : Field) (k : Mode) : ℂ :=
  if k = 0 then 0 else -(∑ i, (k i : ℂ) * nonlin w k i) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ))

theorem phat_conj (w : Field) (hr : IsRealField w) (k : Mode) : phat w (-k) = star (phat w k) := by
  by_cases hk : k = 0
  · subst hk; simp [phat]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    have hN : ∀ i, nonlin w (-k) i = (starRingEnd ℂ) (nonlin w k i) := fun i => nonlin_conj w hr k i
    set A : ℂ := ∑ i, (k i : ℂ) * (starRingEnd ℂ) (nonlin w k i) with hA
    set D : ℂ := 2 * π * Complex.I * ((modeSq k : ℝ) : ℂ) with hD
    have hsD : (starRingEnd ℂ) D = -D := by
      simp [hD]
      exact Or.inl (map_ofNat _ 2)
    have hL : (∑ i, (((-k) i : ℤ) : ℂ) * nonlin w (-k) i) = -A := by
      rw [hA, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hN i]
      simp
    have hR : (starRingEnd ℂ) (∑ i, (k i : ℂ) * nonlin w k i) = A := by
      rw [hA, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      simp
    unfold phat
    rw [if_neg hk', if_neg hk, modeSq_neg, hL, Complex.star_def, map_div₀, map_neg, hR, hsD]
    rw [neg_neg, neg_div_neg_eq]

#print axioms nonlin_conj
#print axioms phat_conj

end

end E35P2Real

end S2r

section S3

set_option maxHeartbeats 1600000

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Interval

namespace E35P3

theorem hasDerivWithinAt_tsum_Icc {ι : Type*} [Countable ι] (T : ℝ) (hT : 0 ≤ T)
    (g g' : ι → ℝ → ℂ) (b : ι → ℝ) (hb : Summable b)
    (hd : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (g j) (g' j t) (Icc 0 T) t)
    (hc : ∀ j, ContinuousOn (g' j) (Icc 0 T))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖g' j t‖ ≤ b j)
    (hs0 : Summable (fun j => g j 0)) :
    ∀ t ∈ Icc (0 : ℝ) T, Summable (fun j => g j t) ∧
      HasDerivWithinAt (fun s => ∑' j, g j s) (∑' j, g' j t) (Icc 0 T) t := by
  have hsumG : ∀ s ∈ Icc (0 : ℝ) T, Summable (fun j => g' j s) := fun s hs =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hbd j s hs) hb)
  have hcont : ∀ j, ContinuousOn (g j) (Icc 0 T) := fun j x hx => (hd j x hx).continuousWithinAt
  have hftc : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..t, g' j s = g j t - g j 0 := by
    intro j t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hcont j).mono hsub) ?_
      (((hc j).mono hsub).intervalIntegrable_of_Icc ht.1)
    intro x hx
    have hxT : x ∈ Ioo (0 : ℝ) T := ⟨hx.1, hx.2.trans_le ht.2⟩
    exact (hd j x ⟨hx.1.le, hxT.2.le⟩).hasDerivAt (Icc_mem_nhds hxT.1 hxT.2)
  have hint_norm : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖g j t - g j 0‖ ≤ b j * t := by
    intro j t ht
    rw [← hftc j t ht]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := b j) (f := g' j)
      (fun x hx => by
        rw [uIoc_of_le ht.1] at hx
        exact hbd j x ⟨hx.1.le, hx.2.trans ht.2⟩)
    simpa [abs_of_nonneg ht.1] using this
  have hsum_t : ∀ t ∈ Icc (0 : ℝ) T, Summable (fun j => g j t) := by
    intro t ht
    have h1 : Summable (fun j => g j t - g j 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hint_norm j t ht) (hb.mul_right t))
    exact (hs0.add h1).congr (fun j => by ring)
  have hG : ContinuousOn (fun s => ∑' j, g' j s) (Icc 0 T) :=
    continuousOn_tsum hc hb (fun j x hx => hbd j x hx)
  have hFt : ∀ t ∈ Icc (0 : ℝ) T, (∑' j, g j t) - ∑' j, g j 0 = ∫ s in (0 : ℝ)..t, ∑' j, g' j s := by
    intro t ht
    have hmeas : ∀ j, AEStronglyMeasurable (g' j) (volume.restrict (Ι (0 : ℝ) t)) := by
      intro j
      rw [uIoc_of_le ht.1]
      exact ((hc j).mono (fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩)).aestronglyMeasurable measurableSet_Ioc
    have hHS := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t)
      (F := g') (f := fun s => ∑' j, g' j s) (fun j _ => b j) hmeas
      (fun j => Filter.Eventually.of_forall (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hbd j s ⟨hs.1.le, hs.2.trans ht.2⟩))
      (Filter.Eventually.of_forall (fun _ _ => hb))
      (continuous_const.intervalIntegrable 0 t)
      (Filter.Eventually.of_forall (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact (hsumG s ⟨hs.1.le, hs.2.trans ht.2⟩).hasSum))
    have e : (fun j => ∫ s in (0 : ℝ)..t, g' j s) = fun j => g j t - g j 0 := funext (fun j => hftc j t ht)
    rw [e] at hHS
    exact ((hsum_t t ht).hasSum.sub hs0.hasSum).unique hHS
  intro t ht
  refine ⟨hsum_t t ht, ?_⟩
  let G' : ℝ → ℂ := Set.IccExtend hT (fun x : Icc (0 : ℝ) T => ∑' j, g' j x)
  have hG'c : Continuous G' := continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 hG)
  have hG'eq : ∀ s ∈ Icc (0 : ℝ) T, G' s = ∑' j, g' j s := by
    intro s hs
    simp only [G']
    rw [Set.IccExtend_of_mem hT _ hs]
  have hrep : ∀ s ∈ Icc (0 : ℝ) T, (∑' j, g j s) = (∑' j, g j 0) + ∫ τ in (0 : ℝ)..s, G' τ := by
    intro s hs
    have h1 := hFt s hs
    have h2 : ∫ τ in (0 : ℝ)..s, G' τ = ∫ τ in (0 : ℝ)..s, ∑' j, g' j τ := by
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      rw [uIcc_of_le hs.1] at hτ
      exact hG'eq τ ⟨hτ.1, hτ.2.trans hs.2⟩
    rw [h2, ← h1]
    ring
  have hderiv : HasDerivAt (fun s => (∑' j, g j 0) + ∫ τ in (0 : ℝ)..s, G' τ) (G' t) t :=
    ((hG'c.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have := (hderiv.hasDerivWithinAt (s := Icc 0 T)).congr (fun s hs => hrep s hs) (hrep t ht)
  rwa [hG'eq t ht] at this

#print axioms hasDerivWithinAt_tsum_Icc

end E35P3

end S3

section S4

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set OpenObligations.Torus OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace E35P3N

noncomputable section

def PW (T : ℝ) (f : ℝ → Field) : Prop :=
  ∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Mode, weight q j * Acomp (f t) j ≤ C

lemma single_le_acomp (f : Field) (j : Mode) (a : Fin 3) : ‖f j a‖ ≤ Acomp f j := by
  unfold Acomp
  exact Finset.single_le_sum (f := fun i => ‖f j i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ a)

lemma pw_of_nonneg (T : ℝ) (f : ℝ → Field)
    (h : ∀ q : ℝ, 0 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Mode, weight q j * Acomp (f t) j ≤ C) :
    PW T f := by
  intro q
  obtain ⟨C, hC0, hC⟩ := h (max q 0) (le_max_right _ _)
  refine ⟨C, hC0, fun t ht j => ?_⟩
  have h1 : weight q j ≤ weight (max q 0) j := weight_mono (le_max_left _ _) j
  exact (mul_le_mul_of_nonneg_right h1 (Acomp_nn _ _)).trans (hC t ht j)

lemma pw_of_hs (T : ℝ) (f : ℝ → Field)
    (h : ∀ r : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, InHs r (f t) ∧ hsNormSq r (f t) ≤ M ^ 2) : PW T f := by
  intro q
  obtain ⟨M, hM0, hM⟩ := h q
  refine ⟨3 * M, by positivity, fun t ht j => ?_⟩
  obtain ⟨hin, hn⟩ := hM t ht
  have hcomp : ∀ i : Fin 3, weight q j * ‖f t j i‖ ≤ M := by
    intro i
    have h1 : weight q j ^ 2 * ‖f t j i‖ ^ 2 ≤ hsNormSqS q (fun k => f t k i) :=
      (hin i).le_tsum j (fun k _ => by positivity)
    have h2 : hsNormSqS q (fun k => f t k i) ≤ hsNormSq q (f t) := hsNormSqS_le q (f t) i
    have h3 : (weight q j * ‖f t j i‖) ^ 2 ≤ M ^ 2 := by rw [mul_pow]; linarith
    have hx : 0 ≤ weight q j * ‖f t j i‖ := mul_nonneg (weight_nn q j) (norm_nonneg _)
    by_contra hlt
    have hlt' : M < weight q j * ‖f t j i‖ := not_le.mp hlt
    nlinarith
  unfold Acomp
  rw [Finset.mul_sum, Fin.sum_univ_three]
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  linarith

lemma summable_weight_neg (r : ℝ) (hr : 3 < r) : Summable (fun k : Mode => weight (-r) k) :=
  (OpenObligations.Torus.K2.summable_weight_inv (r / 2) (by linarith)).congr
    (fun k => by unfold weight; congr 1; ring)

lemma wmul_le (p r : ℝ) (f : Field) (j : Mode) (C : ℝ) (h : weight p j * Acomp f j ≤ C) :
    weight r j * Acomp f j ≤ C * weight (r - p) j := by
  have e : weight r j = weight (r - p) j * weight p j := by
    rw [E35P2W.weight_add, sub_add_cancel]
  calc weight r j * Acomp f j = weight (r - p) j * (weight p j * Acomp f j) := by rw [e]; ring
    _ ≤ weight (r - p) j * C := mul_le_mul_of_nonneg_left h (weight_nn _ _)
    _ = C * weight (r - p) j := mul_comm _ _

lemma uw_of_pw (T : ℝ) (f : ℝ → Field) (h : PW T f) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, Summable (fun j => weight m j * Acomp (f t) j) ∧
      ∑' j, weight m j * Acomp (f t) j ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h (m + 4)
  have hs := summable_weight_neg 4 (by norm_num)
  refine ⟨C * ∑' j, weight (-4) j, mul_nonneg hC0 (tsum_nonneg fun j => weight_nn _ j), fun t ht => ?_⟩
  have hb : ∀ j, weight m j * Acomp (f t) j ≤ C * weight (-4) j := by
    intro j
    have := wmul_le (m + 4) m (f t) j C (hC t ht j)
    have e : m - (m + 4) = -4 := by ring
    rwa [e] at this
  have hnn : ∀ j, 0 ≤ weight m j * Acomp (f t) j := fun j => mul_nonneg (weight_nn m j) (Acomp_nn _ _)
  have hsm : Summable (fun j => weight m j * Acomp (f t) j) :=
    Summable.of_nonneg_of_le hnn hb (hs.mul_left C)
  refine ⟨hsm, ?_⟩
  calc ∑' j, weight m j * Acomp (f t) j ≤ ∑' j, C * weight (-4) j := hsm.tsum_le_tsum hb (hs.mul_left C)
    _ = C * ∑' j, weight (-4) j := tsum_mul_left

lemma pair_term_le (f g : Field) (k j : Mode) (α : Fin 3) :
    ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ ≤ Acomp f j * (weight 1 (k - j) * Acomp g (k - j)) := by
  have h1 := OpenObligations.Torus.NC.norm_dot_le f j (k - j)
  have h2 : ‖g (k - j) α‖ ≤ Acomp g (k - j) := single_le_acomp g (k - j) α
  rw [norm_mul]
  calc ‖∑ i, f j i * ((k - j) i : ℂ)‖ * ‖g (k - j) α‖ ≤ (Acomp f j * weight 1 (k - j)) * Acomp g (k - j) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Acomp_nn _ _) (weight_nn _ _))
    _ = Acomp f j * (weight 1 (k - j) * Acomp g (k - j)) := by ring

lemma dom_pair (T : ℝ) (f g : ℝ → Field) (hf : PW T f) (hg : PW T g) (k : Mode) (α : Fin 3) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Mode,
      ‖(∑ i, f t j i * ((k - j) i : ℂ)) * g t (k - j) α‖ ≤ B j := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf 5
  obtain ⟨Cg, hCg0, hCg⟩ := hg 5
  have h5 := summable_weight_neg 5 (by norm_num)
  have h4 := summable_weight_neg 4 (by norm_num)
  have hy := (E35P2W.young_l1 (fun j => weight (-5) j) (fun j => weight (-4) j)
    (fun j => weight_nn _ j) (fun j => weight_nn _ j) h5 h4).1 k
  refine ⟨fun j => (Cf * Cg) * (weight (-5) j * weight (-4) (k - j)), hy.mul_left _, fun t ht j => ?_⟩
  have hA : Acomp (f t) j ≤ Cf * weight (-5) j := by
    have := wmul_le 5 0 (f t) j Cf (hCf t ht j)
    rwa [weight_zero, one_mul, zero_sub] at this
  have hB : weight 1 (k - j) * Acomp (g t) (k - j) ≤ Cg * weight (-4) (k - j) := by
    have := wmul_le 5 1 (g t) (k - j) Cg (hCg t ht (k - j))
    have e : (1 : ℝ) - 5 = -4 := by norm_num
    rwa [e] at this
  refine (pair_term_le (f t) (g t) k j α).trans ?_
  calc Acomp (f t) j * (weight 1 (k - j) * Acomp (g t) (k - j))
      ≤ (Cf * weight (-5) j) * (Cg * weight (-4) (k - j)) :=
        mul_le_mul hA hB (mul_nonneg (weight_nn _ _) (Acomp_nn _ _)) (mul_nonneg hCf0 (weight_nn _ _))
    _ = (Cf * Cg) * (weight (-5) j * weight (-4) (k - j)) := by ring

theorem nform_deriv (T : ℝ) (hT : 0 ≤ T) (b c db dc : ℝ → Field)
    (hb : ∀ j a, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => b s j a) (db t j a) (Icc 0 T) t)
    (hc : ∀ j a, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => c s j a) (dc t j a) (Icc 0 T) t)
    (hdb : ∀ j a, ContinuousOn (fun t => db t j a) (Icc 0 T))
    (hdc : ∀ j a, ContinuousOn (fun t => dc t j a) (Icc 0 T))
    (pb : PW T b) (pdb : PW T db) (pc : PW T c) (pdc : PW T dc) (k : Mode) (α : Fin 3) :
    ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Nform k α (b s) (c s))
        (Nform k α (db t) (c t) + Nform k α (b t) (dc t)) (Icc 0 T) t := by
  intro t0 ht0
  obtain ⟨B1, hB1, hB1b⟩ := dom_pair T db c pdb pc k α
  obtain ⟨B2, hB2, hB2b⟩ := dom_pair T b dc pb pdc k α
  obtain ⟨B3, hB3, hB3b⟩ := dom_pair T b c pb pc k α
  let g : Mode → ℝ → ℂ := fun j s => (∑ i, b s j i * ((k - j) i : ℂ)) * c s (k - j) α
  let g' : Mode → ℝ → ℂ := fun j s =>
    (∑ i, db s j i * ((k - j) i : ℂ)) * c s (k - j) α + (∑ i, b s j i * ((k - j) i : ℂ)) * dc s (k - j) α
  have hgd : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (g j) (g' j t) (Icc 0 T) t := by
    intro j t ht
    have h1 : HasDerivWithinAt (fun s => ∑ i, b s j i * ((k - j) i : ℂ))
        (∑ i, db t j i * ((k - j) i : ℂ)) (Icc 0 T) t := by
      simp only [Fin.sum_univ_three]
      exact (((hb j 0 t ht).mul_const _).add ((hb j 1 t ht).mul_const _)).add ((hb j 2 t ht).mul_const _)
    exact h1.mul (hc (k - j) α t ht)
  have hbc : ∀ j a, ContinuousOn (fun s => b s j a) (Icc 0 T) := fun j a t ht => (hb j a t ht).continuousWithinAt
  have hcc : ∀ j a, ContinuousOn (fun s => c s j a) (Icc 0 T) := fun j a t ht => (hc j a t ht).continuousWithinAt
  have hsumc : ∀ (F : ℝ → Field), (∀ j a, ContinuousOn (fun s => F s j a) (Icc 0 T)) →
      ∀ j, ContinuousOn (fun s => ∑ i, F s j i * ((k - j) i : ℂ)) (Icc 0 T) := by
    intro F hF j
    simp only [Fin.sum_univ_three]
    exact (((hF j 0).mul continuousOn_const).add ((hF j 1).mul continuousOn_const)).add ((hF j 2).mul continuousOn_const)
  have hg'c : ∀ j, ContinuousOn (g' j) (Icc 0 T) := fun j =>
    ((hsumc db hdb j).mul (hcc (k - j) α)).add ((hsumc b hbc j).mul (hdc (k - j) α))
  have hg'b : ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖g' j t‖ ≤ B1 j + B2 j := by
    intro j t ht
    exact (norm_add_le _ _).trans (add_le_add (hB1b t ht j) (hB2b t ht j))
  have hs0 : Summable (fun j => g j 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => hB3b 0 ⟨le_rfl, hT⟩ j) hB3)
  obtain ⟨_, hder⟩ := E35P3.hasDerivWithinAt_tsum_Icc T hT g g' (fun j => B1 j + B2 j) (hB1.add hB2)
    hgd hg'c hg'b hs0 t0 ht0
  have hs1 : Summable (fun j => (∑ i, db t0 j i * ((k - j) i : ℂ)) * c t0 (k - j) α) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hB1b t0 ht0 j) hB1)
  have hs2 : Summable (fun j => (∑ i, b t0 j i * ((k - j) i : ℂ)) * dc t0 (k - j) α) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hB2b t0 ht0 j) hB2)
  have e : ∑' j, g' j t0 = Nform k α (db t0) (c t0) + Nform k α (b t0) (dc t0) := by
    unfold Nform
    exact hs1.tsum_add hs2
  rw [e] at hder
  exact hder

def dU (ν : ℝ) (u : ℝ → Field) (t : ℝ) : Field := fun k a =>
  -((ν * waveSq k : ℝ) : ℂ) * u t k a - (lerayField (nonlin (u t))) k a

lemma acomp_sym (ν : ℝ) (hν : 0 ≤ ν) (f : Field) (j : Mode) :
    Acomp (fun k a => ((ν * waveSq k : ℝ) : ℂ) * f k a) j = ν * waveSq j * Acomp f j := by
  have h0 : 0 ≤ ν * waveSq j := mul_nonneg hν (E35P2W.waveSq_nn j)
  have e : ∀ i : Fin 3, ‖((ν * waveSq j : ℝ) : ℂ) * f j i‖ = ν * waveSq j * ‖f j i‖ := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  unfold Acomp
  show ∑ i : Fin 3, ‖((ν * waveSq j : ℝ) : ℂ) * f j i‖ = ν * waveSq j * ∑ i, ‖f j i‖
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => e i)

lemma pw_sym (T ν : ℝ) (hν : 0 ≤ ν) (f : ℝ → Field) (hf : PW T f) :
    PW T (fun t => fun k a => ((ν * waveSq k : ℝ) : ℂ) * f t k a) := by
  intro q
  obtain ⟨C, hC0, hC⟩ := hf (q + 2)
  refine ⟨ν * (4 * π ^ 2) * C, by positivity, fun t ht j => ?_⟩
  show weight q j * Acomp (fun k a => ((ν * waveSq k : ℝ) : ℂ) * f t k a) j ≤ _
  rw [acomp_sym ν hν (f t) j]
  have h1 := E35P2W.weight_mul_waveSq q j
  have h2 := hC t ht j
  have hA := Acomp_nn (f t) j
  calc weight q j * (ν * waveSq j * Acomp (f t) j) = ν * (weight q j * waveSq j) * Acomp (f t) j := by ring
    _ ≤ ν * (4 * π ^ 2 * weight (q + 2) j) * Acomp (f t) j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hν) hA
    _ = ν * (4 * π ^ 2) * (weight (q + 2) j * Acomp (f t) j) := by ring
    _ ≤ ν * (4 * π ^ 2) * C := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma nl2_alpha (T : ℝ) (b c : ℝ → Field) (hb : PW T b) (hc : PW T c) (m : ℝ) (hm : 0 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Mode, ∀ α : Fin 3,
      weight m j * ‖nonlin2 (b t) (c t) j α‖ ≤ K := by
  obtain ⟨C1, hC10, hC1⟩ := uw_of_pw T b hb m
  obtain ⟨C2, hC20, hC2⟩ := uw_of_pw T c hc (m + 1)
  refine ⟨(2 * π) * 2 ^ (m / 2) * (C1 * C2), by positivity, fun t ht j α => ?_⟩
  have hF := (hC1 t ht).1
  have hGle : ∀ l, weight (m + 1) l * ‖c t l α‖ ≤ weight (m + 1) l * Acomp (c t) l :=
    fun l => mul_le_mul_of_nonneg_left (single_le_acomp (c t) l α) (weight_nn _ l)
  have hG : Summable (fun l => weight (m + 1) l * ‖c t l α‖) :=
    Summable.of_nonneg_of_le (fun l => mul_nonneg (weight_nn _ l) (norm_nonneg _)) hGle (hC2 t ht).1
  obtain ⟨hS, hB⟩ := E35P2W.wl1_nform m hm (b t) (c t) α hF hG
  have h1 : weight m j * ‖Nform j α (b t) (c t)‖ ≤ ∑' k, weight m k * ‖Nform k α (b t) (c t)‖ :=
    hS.le_tsum j (fun k _ => mul_nonneg (weight_nn _ _) (norm_nonneg _))
  have h2 : ∑' l, weight (m + 1) l * ‖c t l α‖ ≤ C2 :=
    (hG.tsum_le_tsum hGle (hC2 t ht).1).trans (hC2 t ht).2
  have h3 : ∑' j, weight m j * Acomp (b t) j ≤ C1 := (hC1 t ht).2
  have hW1 : 0 ≤ ∑' j, weight m j * Acomp (b t) j := tsum_nonneg fun j => mul_nonneg (weight_nn _ _) (Acomp_nn _ _)
  have hW2 : 0 ≤ ∑' l, weight (m + 1) l * ‖c t l α‖ := tsum_nonneg fun l => mul_nonneg (weight_nn _ l) (norm_nonneg _)
  have h4 : (∑' j, weight m j * Acomp (b t) j) * ∑' l, weight (m + 1) l * ‖c t l α‖ ≤ C1 * C2 :=
    mul_le_mul h3 h2 hW2 hC10
  have hnl : ‖nonlin2 (b t) (c t) j α‖ = (2 * π) * ‖Nform j α (b t) (c t)‖ := by
    show ‖(2 * π * Complex.I) * Nform j α (b t) (c t)‖ = _
    rw [norm_mul, norm_two_pi_I]
  have hpi : 0 ≤ 2 * π := by positivity
  calc weight m j * ‖nonlin2 (b t) (c t) j α‖ = (2 * π) * (weight m j * ‖Nform j α (b t) (c t)‖) := by
        rw [hnl]; ring
    _ ≤ (2 * π) * (2 ^ (m / 2) * ((∑' j, weight m j * Acomp (b t) j) * ∑' l, weight (m + 1) l * ‖c t l α‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans hB) hpi
    _ ≤ (2 * π) * (2 ^ (m / 2) * (C1 * C2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hpi
    _ = (2 * π) * 2 ^ (m / 2) * (C1 * C2) := by ring

lemma pw_nl2 (T : ℝ) (b c : ℝ → Field) (hb : PW T b) (hc : PW T c) :
    PW T (fun t => nonlin2 (b t) (c t)) := by
  apply pw_of_nonneg
  intro m hm
  obtain ⟨K, hK0, hK⟩ := nl2_alpha T b c hb hc m hm
  refine ⟨3 * K, by positivity, fun t ht j => ?_⟩
  have a0 := hK t ht j 0
  have a1 := hK t ht j 1
  have a2 := hK t ht j 2
  show weight m j * Acomp (nonlin2 (b t) (c t)) j ≤ 3 * K
  unfold Acomp
  rw [Finset.mul_sum, Fin.sum_univ_three]
  linarith

lemma pw_pn2 (T : ℝ) (b c : ℝ → Field) (hb : PW T b) (hc : PW T c) :
    PW T (fun t => lerayField (nonlin2 (b t) (c t))) := by
  apply pw_of_nonneg
  intro m hm
  obtain ⟨K, hK0, hK⟩ := nl2_alpha T b c hb hc m hm
  refine ⟨12 * K, by positivity, fun t ht j => ?_⟩
  have hL : Acomp (lerayField (nonlin2 (b t) (c t))) j ≤ 4 * ∑ α, ‖nonlin2 (b t) (c t) j α‖ := by
    unfold Acomp
    exact E35P2W.acomp_leray_le j (nonlin2 (b t) (c t) j)
  have hsum3 : ∑ α : Fin 3, weight m j * ‖nonlin2 (b t) (c t) j α‖ ≤ 3 * K := by
    rw [Fin.sum_univ_three]
    have a0 := hK t ht j 0
    have a1 := hK t ht j 1
    have a2 := hK t ht j 2
    linarith
  calc weight m j * Acomp (lerayField (nonlin2 (b t) (c t))) j
      ≤ weight m j * (4 * ∑ α, ‖nonlin2 (b t) (c t) j α‖) := mul_le_mul_of_nonneg_left hL (weight_nn _ _)
    _ = 4 * ∑ α : Fin 3, weight m j * ‖nonlin2 (b t) (c t) j α‖ := by rw [mul_left_comm, Finset.mul_sum]
    _ ≤ 4 * (3 * K) := by linarith
    _ = 12 * K := by ring

lemma pw_dU (T ν : ℝ) (hν : 0 ≤ ν) (u : ℝ → Field) (hu : PW T u) : PW T (dU ν u) := by
  have h1 := pw_sym T ν hν u hu
  have h2 := pw_pn2 T u u hu hu
  intro q
  obtain ⟨C1, hC1, hC1b⟩ := h1 q
  obtain ⟨C2, hC2, hC2b⟩ := h2 q
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun t ht j => ?_⟩
  have hle : Acomp (dU ν u t) j ≤
      Acomp (fun k a => ((ν * waveSq k : ℝ) : ℂ) * u t k a) j + Acomp (lerayField (nonlin2 (u t) (u t))) j := by
    unfold Acomp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    show ‖-((ν * waveSq j : ℝ) : ℂ) * u t j i - (lerayField (nonlin (u t))) j i‖ ≤
      ‖((ν * waveSq j : ℝ) : ℂ) * u t j i‖ + ‖(lerayField (nonlin2 (u t) (u t))) j i‖
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [neg_mul, norm_neg]
    rfl
  have a1 := hC1b t ht j
  have a2 := hC2b t ht j
  calc weight q j * Acomp (dU ν u t) j ≤ weight q j * (Acomp (fun k a => ((ν * waveSq k : ℝ) : ℂ) * u t k a) j +
        Acomp (lerayField (nonlin2 (u t) (u t))) j) := mul_le_mul_of_nonneg_left hle (weight_nn _ _)
    _ = weight q j * Acomp (fun k a => ((ν * waveSq k : ℝ) : ℂ) * u t k a) j +
        weight q j * Acomp (lerayField (nonlin2 (u t) (u t))) j := mul_add _ _ _
    _ ≤ C1 + C2 := add_le_add a1 a2

theorem u_pw (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) : PW T u :=
  pw_of_hs T u (fun r => E35P1.closed_all_orders ν T hν hT u₀ hall u hu r)

theorem sup_wl1 (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) (m : ℝ) (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, Summable (fun k => weight m k * ‖u t k i‖) ∧
      ∑' k, weight m k * ‖u t k i‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := E35P1.closed_all_orders ν T hν hT u₀ hall u hu (m + 2)
  refine ⟨Real.sqrt (K0 2) * M, by positivity, fun t ht => ?_⟩
  obtain ⟨hin, hn⟩ := hM t ht
  have hw := E35P2W.hs_to_wl1 (m + 2) m (by linarith) (fun k => u t k i) (hin i)
  refine ⟨hw.1, ?_⟩
  have hq : hsNormSqS (m + 2) (fun k => u t k i) ≤ M ^ 2 := (hsNormSqS_le (m + 2) (u t) i).trans hn
  have hsq : (∑' k, weight m k * ‖u t k i‖) ^ 2 ≤ (Real.sqrt (K0 2) * M) ^ 2 := by
    calc (∑' k, weight m k * ‖u t k i‖) ^ 2 ≤ K0 (m + 2 - m) * hsNormSqS (m + 2) (fun k => u t k i) := hw.2
      _ ≤ K0 2 * M ^ 2 := by
          rw [show m + 2 - m = 2 by ring]
          exact mul_le_mul_of_nonneg_left hq (K0_nn 2)
      _ = (Real.sqrt (K0 2) * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (K0_nn 2)]
  have h0 : 0 ≤ Real.sqrt (K0 2) * M := by positivity
  by_contra hlt
  have hlt' : Real.sqrt (K0 2) * M < ∑' k, weight m k * ‖u t k i‖ := not_le.mp hlt
  nlinarith

lemma dU_cont (ν T : ℝ) (hT : 0 ≤ T) (u₀ : Field) (u : ℝ → Field) (hu : MildSolution 2 ν T u₀ u) (j : Mode) (a : Fin 3) :
    ContinuousOn (fun t => dU ν u t j a) (Icc 0 T) := by
  have h1 : ContinuousOn (fun s => u s j a) (Icc 0 T) :=
    fun t ht => (E35P1b.fixed_mode_deriv ν T hT u₀ u hu j a t ht).continuousWithinAt
  have h2 := E35P1b.F_cont ν T u₀ u hu j a
  show ContinuousOn (fun t => -((ν * waveSq j : ℝ) : ℂ) * u t j a - (lerayField (nonlin (u t))) j a) (Icc 0 T)
  exact (continuousOn_const.mul h1).sub h2

theorem nonlin_time_deriv (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) (k : Mode) (α : Fin 3) :
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => Nform k α (u s) (u s))
      (Nform k α (dU ν u t) (u t) + Nform k α (u t) (dU ν u t)) (Icc 0 T) t := by
  have pu := u_pw ν T hν hT u₀ hall u hu
  have pd := pw_dU T ν hν.le u pu
  exact nform_deriv T hT u u (dU ν u) (dU ν u)
    (fun j a t ht => E35P1b.fixed_mode_deriv ν T hT u₀ u hu j a t ht)
    (fun j a t ht => E35P1b.fixed_mode_deriv ν T hT u₀ u hu j a t ht)
    (dU_cont ν T hT u₀ u hu) (dU_cont ν T hT u₀ u hu) pu pd pu pd k α

#print axioms sup_wl1
#print axioms nform_deriv
#print axioms nonlin_time_deriv

end

end E35P3N

end S4

section S5

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace E35P3R

noncomputable section

open E35P3N (PW)

def Reg (T : ℝ) (ψ : ℝ → Field) : Prop :=
  PW T ψ ∧ ∀ j a, ContinuousOn (fun t => ψ t j a) (Icc 0 T)

def DerivOK (T : ℝ) (ψ ψ' : ℝ → Field) : Prop :=
  ∀ j a, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => ψ s j a) (ψ' t j a) (Icc 0 T) t

def DiffN (T : ℝ) : ℕ → (ℝ → Field) → Prop
  | 0, ψ => Reg T ψ
  | n + 1, ψ => Reg T ψ ∧ ∃ ψ' : ℝ → Field, DerivOK T ψ ψ' ∧ DiffN T n ψ'

theorem DiffN.reg (T : ℝ) (n : ℕ) {ψ : ℝ → Field} (h : DiffN T n ψ) : Reg T ψ := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem DiffN.mono (T : ℝ) (n : ℕ) : ∀ {ψ : ℝ → Field}, DiffN T (n + 1) ψ → DiffN T n ψ := by
  induction n with
  | zero => intro ψ h; exact h.1
  | succ n ih =>
    intro ψ h
    obtain ⟨hr, ψ', hd, h'⟩ := h
    exact ⟨hr, ψ', hd, ih h'⟩

lemma acomp_add_le (f g : Field) (j : Mode) : Acomp (f + g) j ≤ Acomp f j + Acomp g j := by
  unfold Acomp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

lemma reg_add (T : ℝ) {ψ φ : ℝ → Field} (hψ : Reg T ψ) (hφ : Reg T φ) : Reg T (fun t => ψ t + φ t) := by
  refine ⟨?_, fun j a => (hψ.2 j a).add (hφ.2 j a)⟩
  intro q
  obtain ⟨C1, hC1, h1⟩ := hψ.1 q
  obtain ⟨C2, hC2, h2⟩ := hφ.1 q
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun t ht j => ?_⟩
  calc weight q j * Acomp (ψ t + φ t) j ≤ weight q j * (Acomp (ψ t) j + Acomp (φ t) j) :=
        mul_le_mul_of_nonneg_left (acomp_add_le _ _ _) (weight_nn _ _)
    _ = weight q j * Acomp (ψ t) j + weight q j * Acomp (φ t) j := mul_add _ _ _
    _ ≤ C1 + C2 := add_le_add (h1 t ht j) (h2 t ht j)

theorem diffN_add (T : ℝ) (n : ℕ) : ∀ {ψ φ : ℝ → Field}, DiffN T n ψ → DiffN T n φ → DiffN T n (fun t => ψ t + φ t) := by
  induction n with
  | zero => intro ψ φ hψ hφ; exact reg_add T hψ hφ
  | succ n ih =>
    intro ψ φ hψ hφ
    obtain ⟨hrψ, ψ', hdψ, hψ'⟩ := hψ
    obtain ⟨hrφ, φ', hdφ, hφ'⟩ := hφ
    refine ⟨reg_add T hrψ hrφ, fun t => ψ' t + φ' t, ?_, ih hψ' hφ'⟩
    intro j a t ht
    exact (hdψ j a t ht).add (hdφ j a t ht)

def Mult (A : Mode → Fin 3 → Fin 3 → ℂ) (w : Field) : Field := fun k a => ∑ i, A k a i * w k i

lemma acomp_mult_le (A : Mode → Fin 3 → Fin 3 → ℂ) (C d : ℝ) (hA : ∀ k a i, ‖A k a i‖ ≤ C * weight d k)
    (w : Field) (k : Mode) : Acomp (Mult A w) k ≤ 3 * (C * weight d k * Acomp w k) := by
  have h1 : ∀ a, ‖Mult A w k a‖ ≤ C * weight d k * Acomp w k := by
    intro a
    calc ‖Mult A w k a‖ = ‖∑ i, A k a i * w k i‖ := rfl
      _ ≤ ∑ i, ‖A k a i * w k i‖ := norm_sum_le _ _
      _ ≤ ∑ i, C * weight d k * ‖w k i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA k a i) (norm_nonneg _)
      _ = C * weight d k * Acomp w k := by unfold Acomp; rw [Finset.mul_sum]
  calc Acomp (Mult A w) k = ∑ a, ‖Mult A w k a‖ := rfl
    _ ≤ ∑ a : Fin 3, C * weight d k * Acomp w k := Finset.sum_le_sum fun a _ => h1 a
    _ = 3 * (C * weight d k * Acomp w k) := by rw [Fin.sum_univ_three]; ring

lemma reg_mult (T : ℝ) (A : Mode → Fin 3 → Fin 3 → ℂ) (C d : ℝ) (hC : 0 ≤ C)
    (hA : ∀ k a i, ‖A k a i‖ ≤ C * weight d k) {ψ : ℝ → Field} (hψ : Reg T ψ) :
    Reg T (fun t => Mult A (ψ t)) := by
  refine ⟨?_, fun j a => ?_⟩
  · intro q
    obtain ⟨C', hC', h'⟩ := hψ.1 (q + d)
    refine ⟨3 * (C * C'), by positivity, fun t ht j => ?_⟩
    have h0 := acomp_mult_le A C d hA (ψ t) j
    have hw := E35P2W.weight_add q d j
    have hq := h' t ht j
    calc weight q j * Acomp (Mult A (ψ t)) j ≤ weight q j * (3 * (C * weight d j * Acomp (ψ t) j)) :=
          mul_le_mul_of_nonneg_left h0 (weight_nn _ _)
      _ = 3 * C * ((weight q j * weight d j) * Acomp (ψ t) j) := by ring
      _ = 3 * C * (weight (q + d) j * Acomp (ψ t) j) := by rw [hw]
      _ ≤ 3 * C * C' := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 3 * (C * C') := by ring
  · show ContinuousOn (fun t => ∑ i, A j a i * ψ t j i) (Icc 0 T)
    simp only [Fin.sum_univ_three]
    exact ((continuousOn_const.mul (hψ.2 j 0)).add (continuousOn_const.mul (hψ.2 j 1))).add
      (continuousOn_const.mul (hψ.2 j 2))

theorem diffN_mult (T : ℝ) (A : Mode → Fin 3 → Fin 3 → ℂ) (C d : ℝ) (hC : 0 ≤ C)
    (hA : ∀ k a i, ‖A k a i‖ ≤ C * weight d k) (n : ℕ) :
    ∀ {ψ : ℝ → Field}, DiffN T n ψ → DiffN T n (fun t => Mult A (ψ t)) := by
  induction n with
  | zero => intro ψ h; exact reg_mult T A C d hC hA h
  | succ n ih =>
    intro ψ h
    obtain ⟨hr, ψ', hd', h'⟩ := h
    refine ⟨reg_mult T A C d hC hA hr, fun t => Mult A (ψ' t), ?_, ih h'⟩
    intro j a t ht
    show HasDerivWithinAt (fun s => ∑ i, A j a i * ψ s j i) (∑ i, A j a i * ψ' t j i) (Icc 0 T) t
    simp only [Fin.sum_univ_three]
    exact (((hd' j 0 t ht).const_mul _).add ((hd' j 1 t ht).const_mul _)).add ((hd' j 2 t ht).const_mul _)

lemma nform_cont (T : ℝ) (b c : ℝ → Field) (hb : ∀ j a, ContinuousOn (fun s => b s j a) (Icc 0 T))
    (hc : ∀ j a, ContinuousOn (fun s => c s j a) (Icc 0 T)) (pb : PW T b) (pc : PW T c) (k : Mode) (α : Fin 3) :
    ContinuousOn (fun s => Nform k α (b s) (c s)) (Icc 0 T) := by
  obtain ⟨B, hB, hBb⟩ := E35P3N.dom_pair T b c pb pc k α
  have h1 : ∀ j : Mode, ContinuousOn (fun s => (∑ i, b s j i * ((k - j) i : ℂ)) * c s (k - j) α) (Icc 0 T) := by
    intro j
    simp only [Fin.sum_univ_three]
    exact ((((hb j 0).mul continuousOn_const).add ((hb j 1).mul continuousOn_const)).add
      ((hb j 2).mul continuousOn_const)).mul (hc (k - j) α)
  show ContinuousOn (fun s => ∑' j : Mode, (∑ i, b s j i * ((k - j) i : ℂ)) * c s (k - j) α) (Icc 0 T)
  exact continuousOn_tsum h1 hB (fun j x hx => hBb x hx j)

lemma reg_nl2 (T : ℝ) {ψ φ : ℝ → Field} (hψ : Reg T ψ) (hφ : Reg T φ) : Reg T (fun t => nonlin2 (ψ t) (φ t)) := by
  refine ⟨E35P3N.pw_nl2 T ψ φ hψ.1 hφ.1, fun j a => ?_⟩
  have := nform_cont T ψ φ hψ.2 hφ.2 hψ.1 hφ.1 j a
  exact continuousOn_const.mul this

theorem diffN_nl2 (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ {ψ φ : ℝ → Field}, DiffN T n ψ → DiffN T n φ → DiffN T n (fun t => nonlin2 (ψ t) (φ t)) := by
  induction n with
  | zero => intro ψ φ hψ hφ; exact reg_nl2 T hψ hφ
  | succ n ih =>
    intro ψ φ hψ hφ
    have hψn : DiffN T n ψ := DiffN.mono T n hψ
    have hφn : DiffN T n φ := DiffN.mono T n hφ
    obtain ⟨hrψ, ψ', hdψ, hψ'⟩ := hψ
    obtain ⟨hrφ, φ', hdφ, hφ'⟩ := hφ
    refine ⟨reg_nl2 T hrψ hrφ, fun t => nonlin2 (ψ' t) (φ t) + nonlin2 (ψ t) (φ' t), ?_,
      diffN_add T n (ih hψ' hφn) (ih hψn hφ')⟩
    intro j a t ht
    have h := E35P3N.nform_deriv T hT ψ φ ψ' φ' hdψ hdφ (DiffN.reg T n hψ').2 (DiffN.reg T n hφ').2
      hrψ.1 (DiffN.reg T n hψ').1 hrφ.1 (DiffN.reg T n hφ').1 j a t ht
    have h2 := h.const_mul (2 * π * Complex.I)
    exact h2.congr_deriv (by simp only [Pi.add_apply, nonlin2]; ring)

#print axioms diffN_add
#print axioms diffN_mult
#print axioms diffN_nl2

end

end E35P3R

end S5

section S6

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace E35P3S

noncomputable section

open E35P3R

def Asym (ν : ℝ) : Mode → Fin 3 → Fin 3 → ℂ := fun k a i => if a = i then -((ν * waveSq k : ℝ) : ℂ) else 0

def Aler : Mode → Fin 3 → Fin 3 → ℂ := fun k a i =>
  if k = 0 then 0 else (if a = i then 1 else 0) - (k i : ℂ) * (k a : ℂ) / ((modeSq k : ℝ) : ℂ)

def AlerN : Mode → Fin 3 → Fin 3 → ℂ := fun k a i => -(Aler k a i)

def Aphat : Mode → Fin 3 → Fin 3 → ℂ := fun k a i =>
  if a = 0 then (if k = 0 then 0 else -(k i : ℂ) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ))) else 0

def pfield (w : Field) : Field := fun k a => if a = 0 then E35P1c.phat w k else 0

lemma lerayField_eq_mult (w : Field) : lerayField w = Mult Aler w := by
  funext k a
  by_cases hk : k = 0
  · simp [lerayField, leray, Mult, Aler, hk]
  · simp only [lerayField, leray, Mult, Aler, if_neg hk, Fin.sum_univ_three]
    fin_cases a <;> simp <;> ring

lemma pfield_eq (w : Field) : pfield w = Mult Aphat (nonlin w) := by
  funext k a
  by_cases ha : a = 0
  · by_cases hk : k = 0
    · simp [pfield, E35P1c.phat, Mult, Aphat, ha, hk]
    · simp only [pfield, E35P1c.phat, Mult, Aphat, ha, if_true, if_neg hk, Fin.sum_univ_three]
      ring
  · simp [pfield, Mult, Aphat, ha]

lemma aler_bound (k : Mode) (a i : Fin 3) : ‖Aler k a i‖ ≤ 2 * weight 0 k := by
  rw [weight_zero, mul_one]
  unfold Aler
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    have hm := E35P2W.modeSq_pos k hk
    have h1 : ‖(if a = i then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have e1 : ‖((k i : ℤ) : ℂ)‖ = |((k i : ℤ) : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have e2 : ‖((k a : ℤ) : ℂ)‖ = |((k a : ℤ) : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(k i : ℂ) * (k a : ℂ) / ((modeSq k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le, e1, e2, div_le_one hm]
      have := E35P2W.abs_mul_le_modeSq k a i
      linarith [mul_comm |((k a : ℤ) : ℝ)| |((k i : ℤ) : ℝ)|]
    have := norm_sub_le (if a = i then (1 : ℂ) else 0) ((k i : ℂ) * (k a : ℂ) / ((modeSq k : ℝ) : ℂ))
    linarith

lemma aphat_bound (k : Mode) (a i : Fin 3) : ‖Aphat k a i‖ ≤ 1 * weight 0 k := by
  rw [weight_zero, mul_one]
  unfold Aphat
  by_cases ha : a = 0
  · rw [if_pos ha]
    by_cases hk : k = 0
    · rw [if_pos hk]; simp
    · rw [if_neg hk]
      have hm := E35P2W.modeSq_pos k hk
      have hsq : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k := by
        unfold modeSq
        exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have habs : |((k i : ℤ) : ℝ)| ≤ ((k i : ℤ) : ℝ) ^ 2 := by
        have h' : |k i| ≤ (k i) ^ 2 := by
          rw [Int.abs_eq_natAbs]; exact Int.natAbs_le_self_sq (k i)
        exact_mod_cast h'
      have e1 : ‖((k i : ℤ) : ℂ)‖ = |((k i : ℤ) : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have e3 : ‖(2 * π * Complex.I * ((modeSq k : ℝ) : ℂ))‖ = 2 * π * modeSq k := by
        rw [norm_mul, norm_two_pi_I, Complex.norm_real, Real.norm_of_nonneg hm.le]
      rw [norm_div, norm_neg, e1, e3, div_le_one (by positivity)]
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      nlinarith
  · rw [if_neg ha]; simp

lemma asym_bound (ν : ℝ) (hν : 0 ≤ ν) (k : Mode) (a i : Fin 3) :
    ‖Asym ν k a i‖ ≤ (4 * π ^ 2 * ν) * weight 2 k := by
  have h0 : 0 ≤ 4 * π ^ 2 * ν := by positivity
  unfold Asym
  split_ifs with h
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hν (E35P2W.waveSq_nn k)), E35P2W.weight_two]
    unfold waveSq
    have := modeSq_nn k
    nlinarith
  · rw [norm_zero]; exact mul_nonneg h0 (weight_nn 2 k)

lemma dU_eq (ν : ℝ) (u : ℝ → Field) (t : ℝ) :
    E35P3N.dU ν u t = fun k a => Mult (Asym ν) (u t) k a + Mult AlerN (nonlin2 (u t) (u t)) k a := by
  funext k a
  have h1 : Mult (Asym ν) (u t) k a = -((ν * waveSq k : ℝ) : ℂ) * u t k a := by
    simp only [Mult, Asym, Fin.sum_univ_three]
    fin_cases a <;> simp
  have h2 : Mult AlerN (nonlin2 (u t) (u t)) k a = -(lerayField (nonlin (u t))) k a := by
    rw [lerayField_eq_mult]
    show ∑ i, -(Aler k a i) * nonlin2 (u t) (u t) k i = -(∑ i, Aler k a i * nonlin (u t) k i)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => neg_mul _ _)
  show -((ν * waveSq k : ℝ) : ℂ) * u t k a - (lerayField (nonlin (u t))) k a = _
  rw [h1, h2]
  ring

theorem diffN_u (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) : ∀ n : ℕ, DiffN T n u := by
  have hreg : Reg T u := ⟨E35P3N.u_pw ν T hν hT u₀ hall u hu,
    fun j a t ht => (E35P1b.fixed_mode_deriv ν T hT u₀ u hu j a t ht).continuousWithinAt⟩
  have hd : DerivOK T u (E35P3N.dU ν u) := fun j a t ht => E35P1b.fixed_mode_deriv ν T hT u₀ u hu j a t ht
  have hfun : E35P3N.dU ν u = fun t => (fun k a => Mult (Asym ν) (u t) k a + Mult AlerN (nonlin2 (u t) (u t)) k a) :=
    funext (dU_eq ν u)
  intro n
  induction n with
  | zero => exact hreg
  | succ n ih =>
    refine ⟨hreg, E35P3N.dU ν u, hd, ?_⟩
    have h1 := diffN_mult T (Asym ν) (4 * π ^ 2 * ν) 2 (by positivity) (asym_bound ν hν.le) n ih
    have h2 := diffN_nl2 T hT n ih ih
    have h3 := diffN_mult T AlerN 2 0 (by norm_num) (fun k a i => by
      show ‖-(Aler k a i)‖ ≤ 2 * weight 0 k
      rw [norm_neg]; exact aler_bound k a i) n h2
    have h5 := diffN_add T n h1 h3
    rw [hfun]
    exact h5

theorem diffN_pressure (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) (n : ℕ) : DiffN T n (fun t => pfield (u t)) := by
  have hn := diffN_u ν T hν hT u₀ hall u hu n
  have h2 := diffN_nl2 T hT n hn hn
  have h3 := diffN_mult T Aphat 1 0 (by norm_num) aphat_bound n h2
  have hfun : (fun t => pfield (u t)) = fun t => Mult Aphat (nonlin2 (u t) (u t)) :=
    funext (fun t => pfield_eq (u t))
  rw [hfun]
  exact h3

lemma acomp_sub_le (f g : Field) (j : Mode) : Acomp (f - g) j ≤ Acomp f j + Acomp g j := by
  unfold Acomp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_sub_le _ _

theorem wl1_cont (T : ℝ) {ψ : ℝ → Field} (h : Reg T ψ) (m : ℝ) (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) T) :
    Tendsto (fun t => ∑' j, weight m j * Acomp (ψ t - ψ t0) j) (𝓝[Icc 0 T] t0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := h.1 (m + 4)
  have hs := E35P3N.summable_weight_neg 4 (by norm_num)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[Icc 0 T] t0)
    (f := fun t j => weight m j * Acomp (ψ t - ψ t0) j) (g := fun _ => (0 : ℝ))
    (bound := fun j => (C + C) * weight (-4) j) (hs.mul_left _) ?_ ?_
  · simpa using hlim
  · intro j
    have hA : Tendsto (fun t => Acomp (ψ t - ψ t0) j) (𝓝[Icc 0 T] t0) (𝓝 0) := by
      show Tendsto (fun t => ∑ i, ‖ψ t j i - ψ t0 j i‖) (𝓝[Icc 0 T] t0) (𝓝 0)
      have hi : ∀ i : Fin 3, Tendsto (fun t => ‖ψ t j i - ψ t0 j i‖) (𝓝[Icc 0 T] t0) (𝓝 0) := by
        intro i
        have h2 := ((h.2 j i t0 ht0).tendsto).sub_const (ψ t0 j i)
        simpa using h2.norm
      simpa using tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun i _ => hi i)
    simpa using hA.const_mul (weight m j)
  · filter_upwards [self_mem_nhdsWithin] with t ht j
    have b1 : weight m j * Acomp (ψ t) j ≤ C * weight (-4) j := by
      have := E35P3N.wmul_le (m + 4) m (ψ t) j C (hC t ht j)
      rwa [show m - (m + 4) = -4 by ring] at this
    have b2 : weight m j * Acomp (ψ t0) j ≤ C * weight (-4) j := by
      have := E35P3N.wmul_le (m + 4) m (ψ t0) j C (hC t0 ht0 j)
      rwa [show m - (m + 4) = -4 by ring] at this
    have h0 : 0 ≤ weight m j * Acomp (ψ t - ψ t0) j := mul_nonneg (weight_nn _ _) (Acomp_nn _ _)
    rw [Real.norm_of_nonneg h0]
    calc weight m j * Acomp (ψ t - ψ t0) j ≤ weight m j * (Acomp (ψ t) j + Acomp (ψ t0) j) :=
          mul_le_mul_of_nonneg_left (acomp_sub_le _ _ _) (weight_nn _ _)
      _ = weight m j * Acomp (ψ t) j + weight m j * Acomp (ψ t0) j := mul_add _ _ _
      _ ≤ (C + C) * weight (-4) j := by linarith

#print axioms lerayField_eq_mult
#print axioms pfield_eq
#print axioms diffN_u
#print axioms diffN_pressure
#print axioms wl1_cont

end

end E35P3S

end S6

section S7

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus

namespace E35P3W

noncomputable section

open E35P3R E35P3S

lemma phat_eq (w : Field) (k : Mode) : E35P1c.phat w k = E35P2Real.phat w k := rfl

theorem pfield_real (w : Field) (hr : IsRealField w) : IsRealField (pfield w) := by
  intro k i
  by_cases hi : i = 0
  · subst hi
    simp only [pfield, if_true]
    rw [phat_eq, phat_eq]
    exact E35P2Real.phat_conj w hr k
  · simp [pfield, hi]

theorem witness_fam_u (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (n N : ℕ) :
    DiffN T N (fun t => heat ν t (E35P2Fam.fam n)) :=
  diffN_u ν T hν hT (E35P2Fam.fam n) (E35P2Fam.fam_smooth n) (fun t => heat ν t (E35P2Fam.fam n))
    (E35P2Fam.fam_mild 2 ν T n) N

theorem witness_fam_pressure (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (n N : ℕ) :
    DiffN T N (fun t => pfield (heat ν t (E35P2Fam.fam n))) :=
  diffN_pressure ν T hν hT (E35P2Fam.fam n) (E35P2Fam.fam_smooth n) (fun t => heat ν t (E35P2Fam.fam n))
    (E35P2Fam.fam_mild 2 ν T n) N

theorem witness_fam_sup (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (n : ℕ) (m : ℝ) (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, Summable (fun k => weight m k * ‖heat ν t (E35P2Fam.fam n) k i‖) ∧
      ∑' k, weight m k * ‖heat ν t (E35P2Fam.fam n) k i‖ ≤ C :=
  E35P3N.sup_wl1 ν T hν hT (E35P2Fam.fam n) (E35P2Fam.fam_smooth n) (fun t => heat ν t (E35P2Fam.fam n))
    (E35P2Fam.fam_mild 2 ν T n) m i

#print axioms pfield_real
#print axioms witness_fam_u
#print axioms witness_fam_pressure
#print axioms witness_fam_sup

end

end E35P3W

end S7
