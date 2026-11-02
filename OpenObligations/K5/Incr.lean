import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K4s.K4s
import OpenObligations.Closed.K3

/-!
# The Duhamel increment estimate (S498, Stream A; the analytic core of K5c, the time-continuity leaf of local existence).

For a source `G` bounded in `H^(s-1)` by `B` on `[0,T]` (and with integrable Duhamel integrands) and `0 ≤ a ≤ b ≤ T`, `h = b - a`:
`D(b) - D(a) = P1 + P2` with
  `P1 = ∫_0^a (E(b-τ) - E(a-τ)) P G(τ) dτ`   (kernel difference; `(1+m)|E(x+h)-E(x)|² ≤ √(4π²νh) · Mb(x)` by `kern_sq`, then `∫_0^a (a-τ)^(-3/4) = 4 a^(1/4)`),
  `P2 = ∫_a^b E(b-τ) P G(τ) dτ = duhamelOf ν h (G(a+·))`   (the general √t bound of `Uniq.duhamel_general`).
Hence `‖D(b) - D(a)‖²_{H^s} ≤ 2 (Λ(h) B (T + 4 T^(1/4)))² + 2 (CD (h + √(h/ν)) B)²`, uniformly in `a`, and the right side tends to 0 with `h`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn minkowski_fin)
open OpenObligations.Torus.Uniq (duhamelOf)

namespace OpenObligations.Torus.Incr

/-- Generic Minkowski bound: a vector integral whose integrand has `H^s` norm at most `g τ` has `H^s` norm at most `∫ g`. -/
theorem integral_bound (s t : ℝ) (ht0 : 0 ≤ t) (F : ℝ → Mode → Vec) (g : ℝ → ℝ)
    (hg_int : IntervalIntegrable g volume 0 t) (hg0 : ∀ τ ∈ Ioo (0 : ℝ) t, 0 ≤ g τ)
    (hpoint : ∀ τ ∈ Ioo (0 : ℝ) t, InHs s (F τ) ∧ hsNormSq s (F τ) ≤ g τ ^ 2) :
    InHs s (fun k => ∫ τ in (0 : ℝ)..t, F τ k) ∧
      hsNormSq s (fun k => ∫ τ in (0 : ℝ)..t, F τ k) ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
  classical
  have hbound_all : ∀ Fk : Finset Mode,
      ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2 ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := by
    intro Fk
    let Fk' := Fk.filter (fun k => IntervalIntegrable (fun τ => F τ k) volume 0 t)
    have hmink := minkowski_fin (Fk' ×ˢ (Finset.univ : Finset (Fin 3))) (fun p => weight s p.1)
      (fun p τ => F τ p.1 p.2) t ht0
      (fun p hp => by
        have hvec := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) p.2
        have this : IntervalIntegrable (fun τ => L (F τ p.1)) volume 0 t :=
          ⟨L.integrable_comp hvec.1, L.integrable_comp hvec.2⟩
        simpa [L] using this)
      g hg_int
      (fun τ hτ => by
        have hFI := (hpoint τ hτ).1
        calc ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖F τ p.1 p.2‖ ^ 2
            = ∑ a : Fin 3, ∑ k ∈ Fk', weight s k ^ 2 * ‖F τ k a‖ ^ 2 := by
              rw [Finset.sum_product, Finset.sum_comm]
          _ ≤ ∑ a : Fin 3, ∑' k, weight s k ^ 2 * ‖F τ k a‖ ^ 2 :=
              Finset.sum_le_sum fun a _ => Summable.sum_le_tsum Fk' (fun k _ => by positivity) (hFI a)
          _ = hsNormSq s (F τ) := rfl
          _ ≤ g τ ^ 2 := (hpoint τ hτ).2)
      hg0
    calc ∑ k ∈ Fk, ∑ a : Fin 3, weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2
        = ∑ k ∈ Fk', ∑ a : Fin 3, weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hk' => ?_)
          have hni : ¬ IntervalIntegrable (fun τ => F τ k) volume 0 t := fun h =>
            hk' (Finset.mem_filter.mpr ⟨hk, h⟩)
          have hz : ∫ τ in (0 : ℝ)..t, F τ k = 0 := intervalIntegral.integral_undef hni
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hz]; simp
      _ = ∑ p ∈ Fk' ×ˢ (Finset.univ : Finset (Fin 3)), weight s p.1 ^ 2 * ‖∫ τ in (0 : ℝ)..t, F τ p.1 p.2‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ => ?_
          have hvec := (Finset.mem_filter.mp hk).2
          have hcomm := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).intervalIntegral_comp_comm hvec
          have : (∫ τ in (0 : ℝ)..t, F τ k) a = ∫ τ in (0 : ℝ)..t, F τ k a := by
            simpa using hcomm.symm
          rw [this]
      _ ≤ (∫ τ in (0 : ℝ)..t, g τ) ^ 2 := hmink
  have hD0 : ∀ k a, 0 ≤ weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2 := fun k a => by positivity
  have hsumm : ∀ a, Summable fun k => weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2 := fun a =>
    summable_of_sum_le (fun k => hD0 k a) (c := (∫ τ in (0 : ℝ)..t, g τ) ^ 2) fun Fk =>
      (Finset.sum_le_sum (fun k _ => Finset.single_le_sum
        (f := fun a => weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2) (fun a' _ => hD0 k a') (Finset.mem_univ a))).trans (hbound_all Fk)
  refine ⟨hsumm, ?_⟩
  have hrw : hsNormSq s (fun k => ∫ τ in (0 : ℝ)..t, F τ k) =
      ∑ a : Fin 3, ∑' k, weight s k ^ 2 * ‖(∫ τ in (0 : ℝ)..t, F τ k) a‖ ^ 2 := rfl
  rw [hrw, ← Summable.tsum_finsetSum (fun a _ => hsumm a)]
  exact Summable.tsum_le_of_sum_le (summable_sum fun a _ => hsumm a) hbound_all

lemma int_rpow_sub_gen (p : ℝ) (hp : p < 1) (hp0 : 0 ≤ p) (t : ℝ) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-p) = t ^ (1 - p) / (1 - p) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-p)) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith))]
  have e : -p + 1 = 1 - p := by ring
  rw [e, Real.zero_rpow (by linarith : (0 : ℝ) < 1 - p).ne']
  ring

lemma ii_rpow_sub_gen (p : ℝ) (hp : p < 1) (t : ℝ) :
    IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (-p)) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t) (r := -p) (by linarith))
  have := h.comp_sub_left t
  simpa using this.symm

lemma int34 (t : ℝ) (ht : 0 ≤ t) : ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(3 / 4 : ℝ)) = 4 * t ^ (1 / 4 : ℝ) := by
  rw [int_rpow_sub_gen (3 / 4) (by norm_num) (by norm_num) t ht]
  have e : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [e]; ring

lemma sq_one_sub_exp_le (y : ℝ) (hy : 0 ≤ y) : (Real.exp (-y) - 1) ^ 2 ≤ Real.sqrt y := by
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
  have hz0 : 0 ≤ 1 - Real.exp (-y) := by linarith
  have hz1 : 1 - Real.exp (-y) ≤ 1 := by linarith [Real.exp_pos (-y)]
  have hzy : 1 - Real.exp (-y) ≤ y := by linarith
  have e : (Real.exp (-y) - 1) ^ 2 = (1 - Real.exp (-y)) ^ 2 := by ring
  rw [e]
  rcases le_total y 1 with hy1 | hy1
  · have hs0 := Real.sqrt_nonneg y
    have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
    have hs1 : Real.sqrt y ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hy1
    have hys : y ≤ Real.sqrt y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hz1 hz0]
  · have h1s : 1 ≤ Real.sqrt y := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hy1
    nlinarith [mul_le_mul hz1 hz1 hz0 zero_le_one]

noncomputable def c1 : ℝ := ((3 / 2 : ℝ) / Real.exp 1) ^ (3 / 2 : ℝ) / (8 * π ^ 2) ^ (3 / 2 : ℝ)
noncomputable def Mb (ν x : ℝ) : ℝ := 2 ^ (3 / 2 : ℝ) * (1 + c1 * ((ν * x)⁻¹) ^ (3 / 2 : ℝ))
noncomputable def D1 (ν : ℝ) : ℝ := 2 ^ (3 / 2 : ℝ) * (1 + c1 * ν ^ (-(3 / 2 : ℝ)))
noncomputable def Lam (ν h : ℝ) : ℝ := Real.sqrt (Real.sqrt (4 * π ^ 2 * ν * h) * D1 ν)

lemma c1_nn : 0 ≤ c1 := by
  unfold c1
  exact div_nonneg (Real.rpow_nonneg (div_nonneg (by norm_num) (Real.exp_pos 1).le) _) (Real.rpow_nonneg (by positivity) _)

lemma D1_nn (ν : ℝ) (hν : 0 < ν) : 0 ≤ D1 ν := by
  unfold D1; have := c1_nn; have : 0 ≤ ν ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hν.le _
  positivity

lemma Lam_sq (ν h : ℝ) (hν : 0 < ν) (hh : 0 ≤ h) : Lam ν h ^ 2 = Real.sqrt (4 * π ^ 2 * ν * h) * D1 ν := by
  unfold Lam
  rw [Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (D1_nn ν hν))]

lemma kern_sq (ν x h m : ℝ) (hν : 0 < ν) (hx : 0 < x) (hh : 0 ≤ h) (hm : 0 ≤ m) :
    (1 + m) * (Real.exp (-(ν * (4 * π ^ 2 * m) * (x + h))) - Real.exp (-(ν * (4 * π ^ 2 * m) * x))) ^ 2 ≤
      Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν x := by
  set μ : ℝ := ν * (4 * π ^ 2 * m) with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have e1 : Real.exp (-(μ * (x + h))) - Real.exp (-(μ * x)) = Real.exp (-(μ * x)) * (Real.exp (-(μ * h)) - 1) := by
    have : Real.exp (-(μ * (x + h))) = Real.exp (-(μ * x)) * Real.exp (-(μ * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have e2 : (Real.exp (-(μ * x))) ^ 2 = Real.exp (-(8 * π ^ 2 * ν * x * m)) := by
    rw [sq, ← Real.exp_add]; congr 1; rw [hμ]; ring
  have hsq := sq_one_sub_exp_le (μ * h) (by positivity)
  have hsm : Real.sqrt (μ * h) = Real.sqrt (4 * π ^ 2 * ν * h) * Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [hμ]; ring
  have h32 : (1 + m) ^ (3 / 2 : ℝ) = (1 + m) * Real.sqrt (1 + m) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq1 : (1 + m) * Real.sqrt m ≤ (1 + m) ^ (3 / 2 : ℝ) := by
    rw [h32]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by linarith)
  have hmb := OpenObligations.Torus.K4s.mode_bound (3 / 2) ν x (by norm_num) hν hx m hm
  rw [e1, mul_pow, e2]
  calc (1 + m) * (Real.exp (-(8 * π ^ 2 * ν * x * m)) * (Real.exp (-(μ * h)) - 1) ^ 2)
      ≤ (1 + m) * (Real.exp (-(8 * π ^ 2 * ν * x * m)) * Real.sqrt (μ * h)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = Real.sqrt (4 * π ^ 2 * ν * h) * (((1 + m) * Real.sqrt m) * Real.exp (-(8 * π ^ 2 * ν * x * m))) := by
        rw [hsm]; ring
    _ ≤ Real.sqrt (4 * π ^ 2 * ν * h) * ((1 + m) ^ (3 / 2 : ℝ) * Real.exp (-(8 * π ^ 2 * ν * x * m))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
    _ ≤ Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν x := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        unfold Mb c1; exact hmb

lemma Mb_le (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) : Mb ν x ≤ D1 ν * (1 + x ^ (-(3 / 4 : ℝ))) ^ 2 := by
  have hY : (x ^ (-(3 / 4 : ℝ))) ^ 2 = x ^ (-(3 / 2 : ℝ)) := by
    rw [sq, ← Real.rpow_add hx]; norm_num
  have hinv : ((ν * x)⁻¹) ^ (3 / 2 : ℝ) = ν ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), Real.mul_rpow hν.le hx.le]
  have h2 : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hν' : 0 ≤ ν ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hν.le _
  have hY0 : 0 ≤ x ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hx.le _
  have key : ∀ P Q Y : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ Y → P * (1 + Q * Y ^ 2) ≤ P * (1 + Q) * (1 + Y) ^ 2 := by
    intro P Q Y hP hQ hY
    nlinarith [mul_nonneg hP hQ, mul_nonneg (mul_nonneg hP hQ) hY, mul_nonneg hP hY,
      mul_nonneg (mul_nonneg hP hQ) (sq_nonneg Y), mul_nonneg hP (sq_nonneg Y)]
  have e : Mb ν x = 2 ^ (3 / 2 : ℝ) * (1 + (c1 * ν ^ (-(3 / 2 : ℝ))) * (x ^ (-(3 / 4 : ℝ))) ^ 2) := by
    unfold Mb; rw [hinv, hY]; ring
  rw [e]; unfold D1
  exact key _ _ _ h2 (mul_nonneg c1_nn hν') hY0

noncomputable def diffKer (ν x h : ℝ) (G : Field) : Field := fun k a =>
  (((heatMult ν (x + h) k - heatMult ν x k : ℝ)) : ℂ) * (lerayField G) k a

theorem pointwise_diff (s ν : ℝ) (hν : 0 < ν) (G : Field) (B x h : ℝ) (hx : 0 < x) (hh : 0 ≤ h)
    (hG : InHs (s - 1) G) (hB : hsNormSq (s - 1) G ≤ B ^ 2) :
    InHs s (diffKer ν x h G) ∧
      hsNormSq s (diffKer ν x h G) ≤ (Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν x) * B ^ 2 := by
  obtain ⟨hL, hLn, -⟩ := OpenObligations.Torus.Closed.K3_leray_bounded_closed (s - 1) G hG
  have hL' : ∀ i, Summable fun k => weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2 := hL
  have hMb0 : 0 ≤ Mb ν x := by unfold Mb; have := c1_nn; positivity
  have hq0 : 0 ≤ Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν x := mul_nonneg (Real.sqrt_nonneg _) hMb0
  set q : ℝ := Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν x with hq
  have key : ∀ i k, weight s k ^ 2 * ‖diffKer ν x h G k i‖ ^ 2 ≤ q * (weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2) := by
    intro i k
    have hm := modeSq_nn k
    have hk : (1 + modeSq k) * (heatMult ν (x + h) k - heatMult ν x k) ^ 2 ≤ q := kern_sq ν x h (modeSq k) hν hx hh hm
    have hw : weight s k ^ 2 = weight (s - 1) k ^ 2 * (1 + modeSq k) := by
      rw [OpenObligations.Torus.K4s.weight_sq, OpenObligations.Torus.K4s.weight_sq]
      have := Real.rpow_add (show (0 : ℝ) < 1 + modeSq k by linarith) (s - 1) 1
      rw [Real.rpow_one, sub_add_cancel] at this
      exact this
    have hn : ‖diffKer ν x h G k i‖ = |heatMult ν (x + h) k - heatMult ν x k| * ‖(lerayField G) k i‖ := by
      show ‖(((heatMult ν (x + h) k - heatMult ν x k : ℝ)) : ℂ) * (lerayField G) k i‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hw, hn]
    calc weight (s - 1) k ^ 2 * (1 + modeSq k) * (|heatMult ν (x + h) k - heatMult ν x k| * ‖(lerayField G) k i‖) ^ 2
        = (weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2) * ((1 + modeSq k) * (heatMult ν (x + h) k - heatMult ν x k) ^ 2) := by
          rw [mul_pow, sq_abs]; ring
      _ ≤ (weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2) * q := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = q * (weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2) := by ring
  have hs : ∀ i, Summable fun k => weight s k ^ 2 * ‖diffKer ν x h G k i‖ ^ 2 := fun i =>
    Summable.of_nonneg_of_le (fun k => by positivity) (key i) ((hL' i).mul_left q)
  refine ⟨hs, ?_⟩
  unfold hsNormSq hsNormSqS
  calc ∑ i : Fin 3, ∑' k, weight s k ^ 2 * ‖diffKer ν x h G k i‖ ^ 2
      ≤ ∑ i : Fin 3, q * ∑' k, weight (s - 1) k ^ 2 * ‖(lerayField G) k i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← tsum_mul_left]
        exact (hs i).tsum_le_tsum (key i) ((hL' i).mul_left q)
    _ = q * hsNormSq (s - 1) (lerayField G) := by
        unfold hsNormSq hsNormSqS; rw [Finset.mul_sum]
    _ ≤ q * B ^ 2 := mul_le_mul_of_nonneg_left (hLn.trans hB) hq0

theorem duhamel_increment (s ν : ℝ) (hν : 0 < ν) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ (T B : ℝ) (G : ℝ → Field), 0 ≤ B →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ k, IntervalIntegrable
        (fun τ : ℝ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (G τ)) k a) : Vec)) volume 0 t) →
      (∀ τ ∈ Icc (0 : ℝ) T, InHs (s - 1) (G τ) ∧ hsNormSq (s - 1) (G τ) ≤ B ^ 2) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        hsNormSq s (duhamelOf ν b G - duhamelOf ν a G) ≤
          2 * (Lam ν (b - a) * B * (T + 4 * T ^ (1 / 4 : ℝ))) ^ 2 +
            2 * (CD * ((b - a) + Real.sqrt ((b - a) / ν)) * B) ^ 2 := by
  classical
  obtain ⟨CD, hCD, hD⟩ := OpenObligations.Torus.Uniq.duhamel_general s ν hν
  refine ⟨CD, hCD, fun T B G hB hint hG a b ha hab hbT => ?_⟩
  set h := b - a with hh
  have hh0 : 0 ≤ h := by linarith
  have haT : a ≤ T := hab.trans hbT
  have hb0 : 0 ≤ b := ha.trans hab
  have hab' : a + h = b := by rw [hh]; ring
  let F1 : ℝ → Mode → Vec := fun τ => diffKer ν (a - τ) h (G τ)
  let P1 : Field := fun k => ∫ τ in (0 : ℝ)..a, F1 τ k
  let G2 : ℝ → Field := fun y => G (a + y)
  let P2 : Field := duhamelOf ν h G2
  have hsplit : duhamelOf ν b G - duhamelOf ν a G = P1 + P2 := by
    funext k
    let Fb : ℝ → Vec := fun τ => (fun x => (heatMult ν (b - τ) k : ℂ) * (lerayField (G τ)) k x : Vec)
    let Fa : ℝ → Vec := fun τ => (fun x => (heatMult ν (a - τ) k : ℂ) * (lerayField (G τ)) k x : Vec)
    have ib : IntervalIntegrable Fb volume 0 b := hint b ⟨hb0, hbT⟩ k
    have ia : IntervalIntegrable Fa volume 0 a := hint a ⟨ha, haT⟩ k
    have iA : IntervalIntegrable Fb volume 0 a :=
      ib.mono_set (by rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb0]; exact Icc_subset_Icc le_rfl hab)
    have iB : IntervalIntegrable Fb volume a b :=
      ib.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb0]; exact Icc_subset_Icc ha le_rfl)
    have e1 : ∫ τ in (0 : ℝ)..b, Fb τ = (∫ τ in (0 : ℝ)..a, Fb τ) + ∫ τ in a..b, Fb τ :=
      (intervalIntegral.integral_add_adjacent_intervals iA iB).symm
    have e2 : ∫ τ in a..b, Fb τ = ∫ τ in (0 : ℝ)..h, Fb (a + τ) := by
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h) Fb a
      rw [add_zero, hab'] at this
      exact this.symm
    have e3 : (fun τ => Fb τ - Fa τ) = fun τ => F1 τ k := by
      funext τ; funext x
      simp only [Fb, Fa, F1, diffKer, Pi.sub_apply]
      have : b - τ = a - τ + h := by rw [hh]; ring
      rw [this]; push_cast; ring
    have hP1k : P1 k = ∫ τ in (0 : ℝ)..a, (Fb τ - Fa τ) := by
      show ∫ τ in (0 : ℝ)..a, F1 τ k = _
      exact (congrArg (fun f : ℝ → Vec => ∫ τ in (0 : ℝ)..a, f τ) e3).symm
    have hP2k : P2 k = ∫ τ in a..b, Fb τ := by
      rw [e2]
      show ∫ τ in (0 : ℝ)..h, ((fun x => (heatMult ν (h - τ) k : ℂ) * (lerayField (G (a + τ))) k x : Vec)) = _
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      funext x
      simp only [Fb]
      rw [show b - (a + τ) = h - τ by rw [hh]; ring]
    show (∫ τ in (0 : ℝ)..b, Fb τ) - (∫ τ in (0 : ℝ)..a, Fa τ) = P1 k + P2 k
    rw [hP1k, hP2k, e1, intervalIntegral.integral_sub iA ia]
    abel
  have hL0 : 0 ≤ Lam ν h := Real.sqrt_nonneg _
  have hP1 : InHs s P1 ∧ hsNormSq s P1 ≤ (Lam ν h * B * (a + 4 * a ^ (1 / 4 : ℝ))) ^ 2 := by
    let g : ℝ → ℝ := fun τ => Lam ν h * B * (1 + (a - τ) ^ (-(3 / 4 : ℝ)))
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 a := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun τ : ℝ => (a - τ) ^ (-(3 / 4 : ℝ))) volume 0 a := ii_rpow_sub_gen (3 / 4) (by norm_num) a
    have hg_int : IntervalIntegrable g volume 0 a := (h1.add h2).const_mul (Lam ν h * B)
    have hg0 : ∀ τ ∈ Ioo (0 : ℝ) a, 0 ≤ g τ := by
      intro τ hτ
      have := Real.rpow_nonneg (sub_pos.2 hτ.2).le (-(3 / 4 : ℝ))
      exact mul_nonneg (mul_nonneg hL0 hB) (by linarith)
    have hpoint : ∀ τ ∈ Ioo (0 : ℝ) a, InHs s (F1 τ) ∧ hsNormSq s (F1 τ) ≤ g τ ^ 2 := by
      intro τ hτ
      have hx : 0 < a - τ := sub_pos.2 hτ.2
      have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.le.trans haT⟩
      obtain ⟨hI, hN⟩ := pointwise_diff s ν hν (G τ) B (a - τ) h hx hh0 (hG τ hτT).1 (hG τ hτT).2
      refine ⟨hI, hN.trans ?_⟩
      have hMb := Mb_le ν (a - τ) hν hx
      calc (Real.sqrt (4 * π ^ 2 * ν * h) * Mb ν (a - τ)) * B ^ 2
          ≤ (Real.sqrt (4 * π ^ 2 * ν * h) * (D1 ν * (1 + (a - τ) ^ (-(3 / 4 : ℝ))) ^ 2)) * B ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMb (Real.sqrt_nonneg _)) (sq_nonneg B)
        _ = g τ ^ 2 := by
            simp only [g]; rw [mul_pow, mul_pow, Lam_sq ν h hν hh0]; ring
    obtain ⟨hI1, hI2⟩ := integral_bound s a ha F1 g hg_int hg0 hpoint
    have hgval : ∫ τ in (0 : ℝ)..a, g τ = Lam ν h * B * (a + 4 * a ^ (1 / 4 : ℝ)) := by
      simp only [g]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2, int34 a ha]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [hgval] at hI2
    exact ⟨hI1, hI2⟩
  have hP2 : InHs s P2 ∧ hsNormSq s P2 ≤ (CD * (h + Real.sqrt (h / ν)) * B) ^ 2 :=
    hD G2 h B hh0 hB (fun y hy => hG (a + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩) h ⟨hh0, le_rfl⟩
  have hsum := OpenObligations.Torus.Uniq.hsNormSq_add_le hP1.1 hP2.1
  rw [hsplit]
  have hmono : (a + 4 * a ^ (1 / 4 : ℝ)) ≤ (T + 4 * T ^ (1 / 4 : ℝ)) := by
    have := Real.rpow_le_rpow ha haT (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have hbase : Lam ν h * B * (a + 4 * a ^ (1 / 4 : ℝ)) ≤ Lam ν h * B * (T + 4 * T ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg hL0 hB)
  have hbase0 : 0 ≤ Lam ν h * B * (a + 4 * a ^ (1 / 4 : ℝ)) :=
    mul_nonneg (mul_nonneg hL0 hB) (by have := Real.rpow_nonneg ha (1 / 4 : ℝ); linarith)
  have hsq := pow_le_pow_left₀ hbase0 hbase 2
  linarith [hP1.2, hP2.2]

#print axioms integral_bound
#print axioms pointwise_diff
#print axioms duhamel_increment

end OpenObligations.Torus.Incr
