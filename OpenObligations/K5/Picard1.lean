import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K5.HeatCont
import OpenObligations.K5.K5c

/-!
# The Picard map: ball invariance and contraction (S498, Stream A; toward Core's `K5_local_existence`).

`Phi ν u₀ v t = heat ν t u₀ - duhamelOf ν t (nonlin ∘ v)` (Core's Duhamel formula as a map on paths).
With `K = CD √CN` (`CD` from `Uniq.duhamel_general`, `CN` from the NC estimate) and the single smallness condition `K (T + √(T/ν)) R ≤ 1/4`:
* `hsNormSq s u₀ ≤ R²/4` and `v` in the ball of radius `R` (continuous into `H^s`, `hsNormSq s (v t) ≤ R²`) imply `hsNormSq s (Phi v t) ≤ R²`;
* two such paths with `hsNormSq s (v t - w t) ≤ Q` give `hsNormSq s (Phi v t - Phi w t) ≤ Q/4`.
Also `hsNorm_add_le`: the triangle inequality for `√(hsNormSq s ·)` (finite Cauchy-Schwarz, then the mode sum).
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Uniq (duhamelOf)

namespace OpenObligations.Torus.Picard

/-- The Picard map. -/
noncomputable def Phi (ν : ℝ) (u₀ : Field) (v : ℝ → Field) : ℝ → Field :=
  fun t => heat ν t u₀ - duhamelOf ν t (K5c.Gf v)

/-- A path in `H^s` on `[0,T]`, continuous in the form of Core's `MildSolution.continuous`. -/
def Cont (s T : ℝ) (v : ℝ → Field) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, InHs s (v t)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) T, |t' - t| < δ → hsNormSq s (v t' - v t) < ε

def Ball (s T R : ℝ) (v : ℝ → Field) : Prop :=
  Cont s T v ∧ ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (v t) ≤ R ^ 2

/-- Triangle inequality for the `H^s` norm. -/
theorem hsNorm_add_le (s : ℝ) {f g : Field} (hf : InHs s f) (hg : InHs s g) :
    Real.sqrt (hsNormSq s (f + g)) ≤ Real.sqrt (hsNormSq s f) + Real.sqrt (hsNormSq s g) := by
  have hf' : ∀ i, Summable fun k => weight s k ^ 2 * ‖f k i‖ ^ 2 := hf
  have hg' : ∀ i, Summable fun k => weight s k ^ 2 * ‖g k i‖ ^ 2 := hg
  have hh' : ∀ i, Summable fun k => weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 := OpenObligations.Torus.Uniq.inHs_add hf hg
  have eq : ∀ u : Field, (∀ i, Summable fun k => weight s k ^ 2 * ‖u k i‖ ^ 2) →
      hsNormSq s u = ∑' k, ∑ i : Fin 3, weight s k ^ 2 * ‖u k i‖ ^ 2 := fun u hu =>
    (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hu i)).symm
  have sf : Summable fun k => ∑ i : Fin 3, weight s k ^ 2 * ‖f k i‖ ^ 2 := summable_sum fun i _ => hf' i
  have sg : Summable fun k => ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2 := summable_sum fun i _ => hg' i
  have sh : Summable fun k => ∑ i : Fin 3, weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 := summable_sum fun i _ => hh' i
  have hfin : ∀ F : Finset Mode, ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 ≤
      (Real.sqrt (∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖f k i‖ ^ 2) +
        Real.sqrt (∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2)) ^ 2 := by
    intro F
    let I : Finset (Mode × Fin 3) := F ×ˢ (Finset.univ : Finset (Fin 3))
    let a : Mode × Fin 3 → ℝ := fun p => weight s p.1 * ‖f p.1 p.2‖
    let b : Mode × Fin 3 → ℝ := fun p => weight s p.1 * ‖g p.1 p.2‖
    have eA : ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖f k i‖ ^ 2 = ∑ p ∈ I, a p ^ 2 := by
      simp only [I, a, Finset.sum_product, mul_pow]
    have eB : ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2 = ∑ p ∈ I, b p ^ 2 := by
      simp only [I, b, Finset.sum_product, mul_pow]
    have hpt : ∀ p ∈ I, weight s p.1 ^ 2 * ‖(f + g) p.1 p.2‖ ^ 2 ≤ (a p + b p) ^ 2 := by
      intro p _
      have h1 : ‖(f + g) p.1 p.2‖ ≤ ‖f p.1 p.2‖ + ‖g p.1 p.2‖ := by
        simpa [Pi.add_apply] using norm_add_le (f p.1 p.2) (g p.1 p.2)
      have hw := OpenObligations.Torus.K5.Closed.weight_nn s p.1
      have h2 : weight s p.1 * ‖(f + g) p.1 p.2‖ ≤ a p + b p := by
        simp only [a, b]; nlinarith [mul_le_mul_of_nonneg_left h1 hw]
      have h0 : 0 ≤ weight s p.1 * ‖(f + g) p.1 p.2‖ := mul_nonneg hw (norm_nonneg _)
      calc weight s p.1 ^ 2 * ‖(f + g) p.1 p.2‖ ^ 2 = (weight s p.1 * ‖(f + g) p.1 p.2‖) ^ 2 := by ring
        _ ≤ (a p + b p) ^ 2 := pow_le_pow_left₀ h0 h2 2
    have hcs : ∑ p ∈ I, a p * b p ≤ Real.sqrt (∑ p ∈ I, a p ^ 2) * Real.sqrt (∑ p ∈ I, b p ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt I a b
    have eH : ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖(f + g) k i‖ ^ 2 = ∑ p ∈ I, weight s p.1 ^ 2 * ‖(f + g) p.1 p.2‖ ^ 2 := by
      simp only [I, Finset.sum_product]
    rw [eH, eA, eB]
    have hA0 : 0 ≤ ∑ p ∈ I, a p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hB0 : 0 ≤ ∑ p ∈ I, b p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    calc ∑ p ∈ I, weight s p.1 ^ 2 * ‖(f + g) p.1 p.2‖ ^ 2 ≤ ∑ p ∈ I, (a p + b p) ^ 2 := Finset.sum_le_sum hpt
      _ = ∑ p ∈ I, a p ^ 2 + 2 * ∑ p ∈ I, a p * b p + ∑ p ∈ I, b p ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (Real.sqrt (∑ p ∈ I, a p ^ 2) + Real.sqrt (∑ p ∈ I, b p ^ 2)) ^ 2 := by
          have e1 := Real.sq_sqrt hA0
          have e2 := Real.sq_sqrt hB0
          nlinarith [hcs]
  have hbound : hsNormSq s (f + g) ≤ (Real.sqrt (hsNormSq s f) + Real.sqrt (hsNormSq s g)) ^ 2 := by
    rw [eq _ hh']
    refine Summable.tsum_le_of_sum_le sh fun F => (hfin F).trans ?_
    have hF : ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖f k i‖ ^ 2 ≤ hsNormSq s f := by
      rw [eq _ hf']; exact Summable.sum_le_tsum F (fun k _ => Finset.sum_nonneg fun i _ => by positivity) sf
    have hG : ∑ k ∈ F, ∑ i : Fin 3, weight s k ^ 2 * ‖g k i‖ ^ 2 ≤ hsNormSq s g := by
      rw [eq _ hg']; exact Summable.sum_le_tsum F (fun k _ => Finset.sum_nonneg fun i _ => by positivity) sg
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG)) 2
  calc Real.sqrt (hsNormSq s (f + g)) ≤ Real.sqrt ((Real.sqrt (hsNormSq s f) + Real.sqrt (hsNormSq s g)) ^ 2) :=
        Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (hsNormSq s f) + Real.sqrt (hsNormSq s g) := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Linearity of the Duhamel integral in the source, under the integrability supplied by the fidelity theorem. -/
lemma duhamelOf_sub (s ν T : ℝ) (hs1 : 1 ≤ s) (v w : ℝ → Field) (hv : Cont s T v) (hw : Cont s T w)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    duhamelOf ν t (K5c.Gf v) - duhamelOf ν t (K5c.Gf w) =
      duhamelOf ν t (fun τ => K5c.Gf v τ - K5c.Gf w τ) := by
  funext k
  let Fv : ℝ → Vec := fun τ => (fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (K5c.Gf v τ)) k a : Vec)
  let Fw : ℝ → Vec := fun τ => (fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (K5c.Gf w τ)) k a : Vec)
  have iv : IntervalIntegrable Fv volume 0 t := K5c.Gf_integrable s ν T hs1 v hv.1 hv.2 t ht k
  have iw : IntervalIntegrable Fw volume 0 t := K5c.Gf_integrable s ν T hs1 w hw.1 hw.2 t ht k
  have e : ∀ τ, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (K5c.Gf v τ - K5c.Gf w τ)) k a : Vec)) = Fv τ - Fw τ := by
    intro τ; funext a
    simp [Fv, Fw, OpenObligations.Torus.Uniq.lerayField_sub, Pi.sub_apply, mul_sub]
  show (∫ τ in (0 : ℝ)..t, Fv τ) - (∫ τ in (0 : ℝ)..t, Fw τ) =
    ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (K5c.Gf v τ - K5c.Gf w τ)) k a : Vec))
  rw [← intervalIntegral.integral_sub iv iw]
  exact intervalIntegral.integral_congr (fun τ _ => (e τ).symm)

/-- The Picard map preserves the ball and contracts, under one smallness condition. -/
theorem picard_constants (s ν : ℝ) (hs : 3 / 2 < s) (hν : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T R : ℝ) (u₀ : Field) (v w : ℝ → Field), 0 ≤ T → 0 ≤ R → InHs s u₀ →
      hsNormSq s u₀ ≤ R ^ 2 / 4 → K * (T + Real.sqrt (T / ν)) * R ≤ 1 / 4 → Ball s T R v → Ball s T R w →
      (∀ t ∈ Icc (0 : ℝ) T, InHs s (Phi ν u₀ v t) ∧ hsNormSq s (Phi ν u₀ v t) ≤ R ^ 2) ∧
      (∀ Q : ℝ, 0 ≤ Q → (∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (v t - w t) ≤ Q) →
        ∀ t ∈ Icc (0 : ℝ) T, hsNormSq s (Phi ν u₀ v t - Phi ν u₀ w t) ≤ Q / 4) := by
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨CD, hCD, hD⟩ := OpenObligations.Torus.Uniq.duhamel_general s ν hν
  obtain ⟨CN, hCN, hN⟩ := NC.nonconservative_estimate s hs
  refine ⟨CD * Real.sqrt CN, by positivity, fun T R u₀ v w hT hR h0 hu0 hsmall hv hw => ?_⟩
  have hK0 : 0 ≤ CD * Real.sqrt CN := by positivity
  have hsm : ∀ t ∈ Icc (0 : ℝ) T, CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R ≤ 1 / 4 := by
    intro t ht
    have h1 : t + Real.sqrt (t / ν) ≤ T + Real.sqrt (T / ν) := by
      have : t / ν ≤ T / ν := div_le_div_of_nonneg_right ht.2 hν.le
      linarith [Real.sqrt_le_sqrt this, ht.2]
    calc CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R ≤ CD * Real.sqrt CN * (T + Real.sqrt (T / ν)) * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK0) hR
      _ ≤ 1 / 4 := hsmall
  have hGv : ∀ x : ℝ → Field, Ball s T R x → ∀ τ ∈ Icc (0 : ℝ) T,
      InHs (s - 1) (K5c.Gf x τ) ∧ hsNormSq (s - 1) (K5c.Gf x τ) ≤ (Real.sqrt CN * R ^ 2) ^ 2 := by
    intro x hx τ hτ
    obtain ⟨h1, h2⟩ := hN (x τ) (x τ) (hx.1.1 τ hτ) (hx.1.1 τ hτ)
    refine ⟨h1, h2.trans ?_⟩
    have hm := hx.2 τ hτ
    have hn := hsNormSq_nn s (x τ)
    have e : (Real.sqrt CN * R ^ 2) ^ 2 = CN * R ^ 2 * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hCN.le]; ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm hCN.le) hm hn (by positivity)
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hDI, hDn⟩ := hD (K5c.Gf v) T (Real.sqrt CN * R ^ 2) hT (by positivity) (hGv v hv) t ht
    obtain ⟨hHI, hHn⟩ := HeatCont.heat_contract s ν t hν ht.1 u₀ h0
    refine ⟨inHs_sub hHI hDI, ?_⟩
    have h2 := OpenObligations.Torus.Uniq.hsNormSq_sub_le hHI hDI
    have hx0 : 0 ≤ CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R := by
      have := Real.sqrt_nonneg (t / ν); have := ht.1; positivity
    have hx := hsm t ht
    have e : CD * (t + Real.sqrt (t / ν)) * (Real.sqrt CN * R ^ 2) = (CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R) * R := by ring
    rw [e] at hDn
    have h3 : ((CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R) * R) ^ 2 ≤ (R / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    show hsNormSq s (heat ν t u₀ - duhamelOf ν t (K5c.Gf v)) ≤ R ^ 2
    nlinarith [h2, hHn, hu0, hDn, h3]
  · intro Q hQ hvw t ht
    have hG' : ∀ τ ∈ Icc (0 : ℝ) T, InHs (s - 1) (K5c.Gf v τ - K5c.Gf w τ) ∧
        hsNormSq (s - 1) (K5c.Gf v τ - K5c.Gf w τ) ≤ (2 * Real.sqrt CN * R * Real.sqrt Q) ^ 2 := by
      intro τ hτ
      have hvI := hv.1.1 τ hτ
      have hwI := hw.1.1 τ hτ
      have hwdI := inHs_sub hvI hwI
      have hGeq : K5c.Gf v τ - K5c.Gf w τ = NC.nonlin2 (v τ - w τ) (v τ) + NC.nonlin2 (w τ) (v τ - w τ) :=
        OpenObligations.Torus.Uniq.nonlin_sub s hs1 (v τ) (w τ) hvI hwI
      obtain ⟨hA, hAn⟩ := hN (v τ - w τ) (v τ) hwdI hvI
      obtain ⟨hB, hBn⟩ := hN (w τ) (v τ - w τ) hwI hwdI
      rw [hGeq]
      refine ⟨OpenObligations.Torus.Uniq.inHs_add hA hB, (OpenObligations.Torus.Uniq.hsNormSq_add_le hA hB).trans ?_⟩
      have hq := hvw τ hτ
      have hm1 := hv.2 τ hτ
      have hm2 := hw.2 τ hτ
      have hn1 := hsNormSq_nn s (v τ - w τ)
      have hn2 := hsNormSq_nn s (v τ)
      have hn3 := hsNormSq_nn s (w τ)
      have c1 : CN * hsNormSq s (v τ - w τ) * hsNormSq s (v τ) ≤ CN * Q * R ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hCN.le) hm1 hn2 (by positivity)
      have c2 : CN * hsNormSq s (w τ) * hsNormSq s (v τ - w τ) ≤ CN * R ^ 2 * Q :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm2 hCN.le) hq hn1 (by positivity)
      have e : (2 * Real.sqrt CN * R * Real.sqrt Q) ^ 2 = 4 * CN * R ^ 2 * Q := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCN.le, Real.sq_sqrt hQ]; ring
      rw [e]; nlinarith [c1, c2]
    have hBnn : 0 ≤ 2 * Real.sqrt CN * R * Real.sqrt Q := by positivity
    obtain ⟨-, hbd⟩ := hD (fun τ => K5c.Gf v τ - K5c.Gf w τ) T (2 * Real.sqrt CN * R * Real.sqrt Q) hT hBnn hG' t ht
    have e1 : Phi ν u₀ v t - Phi ν u₀ w t = -(duhamelOf ν t (fun τ => K5c.Gf v τ - K5c.Gf w τ)) := by
      rw [← duhamelOf_sub s ν T hs1 v w hv.1 hw.1 t ht]
      show (heat ν t u₀ - duhamelOf ν t (K5c.Gf v)) - (heat ν t u₀ - duhamelOf ν t (K5c.Gf w)) = _
      abel
    rw [e1, OpenObligations.Torus.Uniq.hsNormSq_neg]
    refine hbd.trans ?_
    have e2 : (CD * (t + Real.sqrt (t / ν)) * (2 * Real.sqrt CN * R * Real.sqrt Q)) ^ 2 =
        (2 * (CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R)) ^ 2 * Q := by
      have : CD * (t + Real.sqrt (t / ν)) * (2 * Real.sqrt CN * R * Real.sqrt Q) =
          (2 * (CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R)) * Real.sqrt Q := by ring
      rw [this, mul_pow, Real.sq_sqrt hQ]
    rw [e2]
    have hx0 : 0 ≤ CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R := by
      have := Real.sqrt_nonneg (t / ν); have := ht.1; positivity
    have hx := hsm t ht
    have hsq : (2 * (CD * Real.sqrt CN * (t + Real.sqrt (t / ν)) * R)) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [hsq, hQ]

#print axioms hsNorm_add_le
#print axioms duhamelOf_sub
#print axioms picard_constants

end OpenObligations.Torus.Picard
