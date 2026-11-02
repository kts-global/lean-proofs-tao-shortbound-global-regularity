import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K5.Restart
import OpenObligations.K5.Incr
import OpenObligations.K5.K5c
import OpenObligations.K4s.K4s
import OpenObligations.Closed.K3

/-!
# Core's `K6_smoothing` (S500, Stream A).

`duhamel_gain`: a source bounded in `H^σ` by `B` on `[0,t]` gives a Duhamel integral in `H^(σ+(1+θ))` with norm at most `√C B (t + ν^(-p) t^(1-p)/(1-p))`, `p = (1+θ)/2 < 1`, so the time singularity `(t-τ)^(-p)` is integrable exactly because `θ < 1`.
`smooth_step`: if `u` is bounded in `H^σ` on every `[t0,T]` (`Bdd`), it is bounded in `H^(σ+θ)` on every `[t0,T]`: restart at `t1 = t0/2` (`mild_restart`), heat smoothing of `u t1` (K4) plus `duhamel_gain` for the nonlinearity at level `σ-1` (NC at level `σ > 3/2`), constants explicit.
`K6_smoothing`: induction from `Bdd s` (continuity on `[0,T]`) in steps of `θ = 1/2`, then monotonicity of the weights.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Uniq (duhamelOf)

namespace OpenObligations.Torus.Smooth

lemma weight_mono {r r' : ℝ} (h : r ≤ r') (k : Mode) : weight r k ≤ weight r' k := by
  unfold weight
  exact Real.rpow_le_rpow_of_exponent_le (by have := OpenObligations.Torus.K5.Closed.modeSq_nn k; linarith) (by linarith)

lemma inHs_mono {r r' : ℝ} (h : r ≤ r') {f : Field} (hf : InHs r' f) : InHs r f := by
  intro i
  have hf' : Summable fun k => weight r' k ^ 2 * ‖f k i‖ ^ 2 := hf i
  show Summable fun k => weight r k ^ 2 * ‖f k i‖ ^ 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hf'
  have hw0 : 0 ≤ weight r k := (OpenObligations.Torus.Uniq.wpos r k).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 (weight_mono h k) 2) (sq_nonneg _)

theorem duhamel_gain (σ θ ν : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ → Field) (t B : ℝ), 0 ≤ t → 0 ≤ B →
      (∀ τ ∈ Icc (0 : ℝ) t, InHs σ (G τ) ∧ hsNormSq σ (G τ) ≤ B ^ 2) →
      InHs (σ + (1 + θ)) (duhamelOf ν t G) ∧
        hsNormSq (σ + (1 + θ)) (duhamelOf ν t G) ≤
          (Real.sqrt C * B * (t + ν ^ (-((1 + θ) / 2)) * (t ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)))) ^ 2 := by
  obtain ⟨C, hC, h4⟩ := OpenObligations.Torus.K4s.K4_heat_smoothing_closed σ (1 + θ) ν (by linarith) hν
  refine ⟨C, hC, fun G t B ht hB hG => ?_⟩
  have hp1 : (1 + θ) / 2 < 1 := by linarith
  have hp0 : 0 ≤ (1 + θ) / 2 := by linarith
  have hc0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  let g : ℝ → ℝ := fun τ => Real.sqrt C * B * (1 + ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2)))
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun τ : ℝ => ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) volume 0 t :=
    (OpenObligations.Torus.Incr.ii_rpow_sub_gen ((1 + θ) / 2) hp1 t).const_mul _
  have hg_int : IntervalIntegrable g volume 0 t := (h1.add h2).const_mul (Real.sqrt C * B)
  have hg0 : ∀ τ ∈ Ioo (0 : ℝ) t, 0 ≤ g τ := by
    intro τ hτ
    have : 0 ≤ t - τ := by linarith [hτ.2]
    exact mul_nonneg (mul_nonneg hc0 hB)
      (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg this _)))
  have hpoint : ∀ τ ∈ Ioo (0 : ℝ) t, InHs (σ + (1 + θ)) (heat ν (t - τ) (lerayField (G τ))) ∧
      hsNormSq (σ + (1 + θ)) (heat ν (t - τ) (lerayField (G τ))) ≤ g τ ^ 2 := by
    intro τ hτ
    have hx : 0 < t - τ := sub_pos.2 hτ.2
    have hmem : τ ∈ Icc (0 : ℝ) t := ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hGI, hGB⟩ := hG τ hmem
    obtain ⟨hL, hLn, -⟩ := OpenObligations.Torus.Closed.K3_leray_bounded_closed σ (G τ) hGI
    obtain ⟨hI, hN⟩ := h4 (t - τ) hx _ hL
    refine ⟨hI, hN.trans ?_⟩
    have hy : 0 < (ν * (t - τ))⁻¹ := by positivity
    have hyp : ((ν * (t - τ))⁻¹) ^ ((1 + θ) / 2) = ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2)) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), Real.mul_rpow hν.le hx.le]
    have hy2 : ((ν * (t - τ))⁻¹) ^ (1 + θ) = (ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 := by
      rw [← hyp, sq, ← Real.rpow_add hy]; congr 1; linarith
    have hA0 : 0 ≤ ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2)) :=
      mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg hx.le _)
    have hK : hsNormSq σ (lerayField (G τ)) ≤ B ^ 2 := hLn.trans hGB
    have e : g τ ^ 2 = C * B ^ 2 * (1 + ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 := by
      simp only [g]; rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]
    rw [e, hy2]
    have h1' : 1 + (ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 ≤
        (1 + ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 := by nlinarith [hA0]
    calc C * (1 + (ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2) * hsNormSq σ (lerayField (G τ))
        ≤ C * (1 + (ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2) * B ^ 2 :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ C * (1 + ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hC.le) (sq_nonneg B)
      _ = C * B ^ 2 * (1 + ν ^ (-((1 + θ) / 2)) * (t - τ) ^ (-((1 + θ) / 2))) ^ 2 := by ring
  obtain ⟨hI1, hI2⟩ := OpenObligations.Torus.Incr.integral_bound (σ + (1 + θ)) t ht
    (fun τ => heat ν (t - τ) (lerayField (G τ))) g hg_int hg0 hpoint
  have hgval : ∫ τ in (0 : ℝ)..t, g τ =
      Real.sqrt C * B * (t + ν ^ (-((1 + θ) / 2)) * (t ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2))) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      OpenObligations.Torus.Incr.int_rpow_sub_gen ((1 + θ) / 2) hp1 hp0 t ht]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rw [hgval] at hI2
  exact ⟨hI1, hI2⟩

/-- `u` is bounded in `H^σ` on every `[t0, T]` with `t0 > 0`. -/
def Bdd (T : ℝ) (u : ℝ → Field) (σ : ℝ) : Prop :=
  ∀ t0 : ℝ, 0 < t0 → t0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t0 T, InHs σ (u t) ∧ hsNormSq σ (u t) ≤ M ^ 2

theorem bdd_base (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field) (hu : MildSolution s ν T u₀ u) : Bdd T u s := by
  intro t0 ht0 ht0T
  obtain ⟨M, hM0, hM⟩ := OpenObligations.Torus.Uniq.bounded_on_Icc s T u hu.inHs hu.continuous
  exact ⟨M, hM0, fun t ht => ⟨hu.inHs t ⟨ht0.le.trans ht.1, ht.2⟩, hM t ⟨ht0.le.trans ht.1, ht.2⟩⟩⟩

theorem smooth_step (s ν T θ : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u₀ : Field) (u : ℝ → Field) (hu : MildSolution s ν T u₀ u) (σ : ℝ) (hσ : s ≤ σ)
    (hB : Bdd T u σ) : Bdd T u (σ + θ) := by
  have hs1 : 1 ≤ s := by linarith
  have hσ' : 3 / 2 < σ := lt_of_lt_of_le hs hσ
  obtain ⟨CN, hCN, hN⟩ := NC.nonconservative_estimate σ hσ'
  obtain ⟨C4, hC4, h4⟩ := OpenObligations.Torus.K4s.K4_heat_smoothing_closed σ θ ν hθ0.le hν
  obtain ⟨CG, hCG, hG⟩ := duhamel_gain (σ - 1) θ ν hθ0 hθ1 hν
  intro t0 ht0 ht0T
  have ht1 : 0 < t0 / 2 := by positivity
  obtain ⟨M, hM0, hM⟩ := hB (t0 / 2) ht1 (by linarith)
  have hrest := Restart.mild_restart s ν T hs1 u₀ u hu (t0 / 2) ⟨ht1.le, by linarith⟩
  have hB'0 : 0 ≤ Real.sqrt CN * M ^ 2 := by positivity
  refine ⟨Real.sqrt (2 * (C4 * (1 + ((ν * (t0 / 2))⁻¹) ^ θ) * M ^ 2) +
      2 * (Real.sqrt CG * (Real.sqrt CN * M ^ 2) *
        (T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)))) ^ 2), Real.sqrt_nonneg _, fun t ht => ?_⟩
  have hx : t - t0 / 2 ∈ Icc (0 : ℝ) (T - t0 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hxt1 : t0 / 2 ≤ t - t0 / 2 := by linarith [ht.1]
  have hxpos : 0 < t - t0 / 2 := lt_of_lt_of_le ht1 hxt1
  have hdu0 : u (t0 / 2 + (t - t0 / 2)) = heat ν (t - t0 / 2) (u (t0 / 2)) -
      duhamelOf ν (t - t0 / 2) (K5c.Gf (fun τ => u (t0 / 2 + τ))) := by
    funext k
    exact hrest.duhamel (t - t0 / 2) hx k
  have e : t0 / 2 + (t - t0 / 2) = t := by ring
  rw [e] at hdu0
  have hu1 : InHs σ (u (t0 / 2)) ∧ hsNormSq σ (u (t0 / 2)) ≤ M ^ 2 := hM (t0 / 2) ⟨le_rfl, by linarith⟩
  have hGb : ∀ τ ∈ Icc (0 : ℝ) (t - t0 / 2), InHs (σ - 1) (K5c.Gf (fun τ => u (t0 / 2 + τ)) τ) ∧
      hsNormSq (σ - 1) (K5c.Gf (fun τ => u (t0 / 2 + τ)) τ) ≤ (Real.sqrt CN * M ^ 2) ^ 2 := by
    intro τ hτ
    have hm := hM (t0 / 2 + τ) ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    obtain ⟨h1, h2⟩ := hN (u (t0 / 2 + τ)) (u (t0 / 2 + τ)) hm.1 hm.1
    refine ⟨h1, h2.trans ?_⟩
    have hn := hsNormSq_nn σ (u (t0 / 2 + τ))
    have e2 : (Real.sqrt CN * M ^ 2) ^ 2 = CN * M ^ 2 * M ^ 2 := by rw [mul_pow, Real.sq_sqrt hCN.le]; ring
    rw [e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hCN.le) hm.2 hn (by positivity)
  obtain ⟨hDI0, hDn0⟩ := hG (K5c.Gf (fun τ => u (t0 / 2 + τ))) (t - t0 / 2) (Real.sqrt CN * M ^ 2)
    hx.1 hB'0 hGb
  have eσ : σ - 1 + (1 + θ) = σ + θ := by ring
  rw [eσ] at hDI0 hDn0
  have hxT : t - t0 / 2 ≤ T := by linarith [ht.2]
  have hmono : (t - t0 / 2) + ν ^ (-((1 + θ) / 2)) * ((t - t0 / 2) ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) ≤
      T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) := by
    have hd : 0 < 1 - (1 + θ) / 2 := by linarith
    have h1 : (t - t0 / 2) ^ (1 - (1 + θ) / 2) ≤ T ^ (1 - (1 + θ) / 2) := Real.rpow_le_rpow hx.1 hxT hd.le
    have h2 := div_le_div_of_nonneg_right h1 hd.le
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hν.le (-((1 + θ) / 2)))
    linarith
  have hS0 : 0 ≤ (t - t0 / 2) + ν ^ (-((1 + θ) / 2)) * ((t - t0 / 2) ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)) := by
    have hd : 0 < 1 - (1 + θ) / 2 := by linarith
    have := Real.rpow_nonneg hxpos.le (1 - (1 + θ) / 2)
    have := Real.rpow_nonneg hν.le (-((1 + θ) / 2))
    have := div_nonneg (Real.rpow_nonneg hxpos.le (1 - (1 + θ) / 2)) hd.le
    nlinarith [mul_nonneg (Real.rpow_nonneg hν.le (-((1 + θ) / 2))) (div_nonneg (Real.rpow_nonneg hxpos.le (1 - (1 + θ) / 2)) hd.le)]
  have hDn : hsNormSq (σ + θ) (duhamelOf ν (t - t0 / 2) (K5c.Gf (fun τ => u (t0 / 2 + τ)))) ≤
      (Real.sqrt CG * (Real.sqrt CN * M ^ 2) *
        (T + ν ^ (-((1 + θ) / 2)) * (T ^ (1 - (1 + θ) / 2) / (1 - (1 + θ) / 2)))) ^ 2 := by
    refine hDn0.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  obtain ⟨hHI, hHn⟩ := h4 (t - t0 / 2) hxpos (u (t0 / 2)) hu1.1
  have hinv : ((ν * (t - t0 / 2))⁻¹) ^ θ ≤ ((ν * (t0 / 2))⁻¹) ^ θ :=
    Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hxt1 hν.le)) hθ0.le
  have hHn' : hsNormSq (σ + θ) (heat ν (t - t0 / 2) (u (t0 / 2))) ≤ C4 * (1 + ((ν * (t0 / 2))⁻¹) ^ θ) * M ^ 2 := by
    refine hHn.trans ?_
    have hn0 := hsNormSq_nn σ (u (t0 / 2))
    calc C4 * (1 + ((ν * (t - t0 / 2))⁻¹) ^ θ) * hsNormSq σ (u (t0 / 2))
        ≤ C4 * (1 + ((ν * (t0 / 2))⁻¹) ^ θ) * hsNormSq σ (u (t0 / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC4.le) hn0
      _ ≤ C4 * (1 + ((ν * (t0 / 2))⁻¹) ^ θ) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hu1.2 (by positivity)
  rw [hdu0]
  refine ⟨inHs_sub hHI hDI0, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have := OpenObligations.Torus.Uniq.hsNormSq_sub_le hHI hDI0
  linarith

theorem bdd_all (s ν T : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (u : ℝ → Field)
    (hu : MildSolution s ν T u₀ u) : ∀ n : ℕ, Bdd T u (s + (n : ℝ) * (1 / 2)) := by
  intro n
  induction n with
  | zero => simpa using bdd_base s ν T u₀ u hu
  | succ n ih =>
    have h := smooth_step s ν T (1 / 2) hs hν (by norm_num) (by norm_num) u₀ u hu (s + (n : ℝ) * (1 / 2))
      (by have : (0 : ℝ) ≤ (n : ℝ) * (1 / 2) := by positivity
          linarith) ih
    have e : s + (n : ℝ) * (1 / 2) + 1 / 2 = s + ((n + 1 : ℕ) : ℝ) * (1 / 2) := by push_cast; ring
    rwa [e] at h

theorem K6_smoothing (s ν T : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) (u₀ : Field) (u : ℝ → Field)
    (hu : MildSolution s ν T u₀ u) : ∀ r : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, InHs r (u t) := by
  intro r t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (r - s))
  obtain ⟨M, -, hM⟩ := bdd_all s ν T hs hν u₀ u hu n t ht.1 ht.2
  refine inHs_mono ?_ (hM t ⟨le_rfl, ht.2⟩).1
  linarith

#print axioms duhamel_gain
#print axioms smooth_step
#print axioms K6_smoothing

end OpenObligations.Torus.Smooth
