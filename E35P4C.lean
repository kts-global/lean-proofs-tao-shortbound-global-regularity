import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import E35P3Joint
import E35P4B

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real Laplacian ContDiff
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)
open E35P4B (Ex expk norm_expk continuous_expk fser SReg SDiffI ctil Lk Lk_apply Lk_norm sreg_mult sdiff_mono sdiff_sreg sreg_bound summable_term
  fser_hasFDerivAt fser_contDiffOn)

namespace E35P4C

noncomputable section

def RD (f : Mode → ℂ) : Prop := ∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Mode, weight q k * ‖f k‖ ≤ C

def Fs (f : Mode → ℂ) (x : Ex) : ℂ := ∑' k, f k * expk k x

def dsp (w : Ex) (f : Mode → ℂ) : Mode → ℂ := fun k => (2 * π * Complex.I * ∑ i, (k i : ℂ) * ((w i : ℝ) : ℂ)) * f k

lemma rd_iff (f : Mode → ℂ) : RD f ↔ SReg univ (fun _ => f) := by
  constructor
  · intro h q
    obtain ⟨C, hC0, hC⟩ := h q
    exact ⟨C, hC0, fun _ _ k => hC k⟩
  · intro h q
    obtain ⟨C, hC0, hC⟩ := h q
    exact ⟨C, hC0, fun k => hC 0 (mem_univ _) k⟩

lemma rd_dsp {f : Mode → ℂ} (hf : RD f) (w : Ex) : RD (dsp w f) := by
  have hy : ‖((w, (0 : ℝ)) : Ex × ℝ)‖ = ‖w‖ := by simp [Prod.norm_def]
  have h := sreg_mult univ (fun _ => f) ((rd_iff f).1 hf) (fun k => 2 * π * Complex.I * ∑ i, (k i : ℂ) * ((w i : ℝ) : ℂ))
    (6 * π * ‖w‖) 1 (by positivity) (fun k => by
      have h1 := Lk_norm k (w, (0 : ℝ))
      rw [Lk_apply, hy] at h1
      calc ‖2 * π * Complex.I * ∑ i, (k i : ℂ) * ((w i : ℝ) : ℂ)‖ ≤ 6 * π * weight 1 k * ‖w‖ := h1
        _ = 6 * π * ‖w‖ * weight 1 k := by ring)
  exact (rd_iff _).2 h

lemma rd_neg_summable {f : Mode → ℂ} (hf : RD f) : Summable (fun k => ‖f k‖) := by
  obtain ⟨C, _, hC⟩ := (rd_iff f |>.1 hf |> fun h => sreg_bound univ (fun _ => f) h 4)
  have hs := (E35P3N.summable_weight_neg 4 (by norm_num)).mul_left C
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hC 0 (mem_univ _) k) hs

lemma Fs_summable {f : Mode → ℂ} (hf : RD f) (x : Ex) : Summable (fun k => f k * expk k x) :=
  (summable_term univ (fun _ => f) ((rd_iff f).1 hf) 0 (mem_univ _) x).of_norm

lemma Fs_summable_norm {f : Mode → ℂ} (hf : RD f) (x : Ex) : Summable (fun k => ‖f k * expk k x‖) :=
  summable_term univ (fun _ => f) ((rd_iff f).1 hf) 0 (mem_univ _) x

lemma sreg_zero (I : Set ℝ) : SReg I (fun _ _ => 0) := fun q => ⟨0, le_rfl, fun _ _ k => by simp⟩

lemma sdiff_zero (I : Set ℝ) : ∀ n : ℕ, SDiffI I n (fun _ _ => (0 : ℂ)) := by
  intro n
  induction n with
  | zero => exact ⟨sreg_zero I, fun k => continuousOn_const⟩
  | succ n ih => exact ⟨sreg_zero I, fun _ _ => 0, fun k t ht => hasDerivAt_const t _, ih⟩

lemma sdiff_const {f : Mode → ℂ} (hf : RD f) : ∀ n : ℕ, SDiffI univ n (fun _ => f) := by
  intro n
  induction n with
  | zero => exact ⟨(rd_iff f).1 hf, fun k => continuousOn_const⟩
  | succ n ih => exact ⟨(rd_iff f).1 hf, fun _ _ => 0, fun k t ht => hasDerivAt_const t _, sdiff_zero univ n⟩

theorem Fs_hasFDerivAt {f : Mode → ℂ} (hf : RD f) (x : Ex) :
    ∃ L : Ex →L[ℝ] ℂ, HasFDerivAt (Fs f) L x ∧ ∀ w, L w = Fs (dsp w f) x := by
  have hc : SReg univ (fun (_ : ℝ) => f) := (rd_iff f).1 hf
  obtain ⟨L, hL, hLy⟩ := fser_hasFDerivAt univ isOpen_univ isPreconnected_univ (fun _ => f) (fun _ _ => 0)
    hc (sreg_zero univ) (fun k t _ => hasDerivAt_const t _) (x, (0 : ℝ)) (mem_univ _)
  have hcomp : HasFDerivAt (fun y : Ex => (y, (0 : ℝ))) ((ContinuousLinearMap.id ℝ Ex).prod (0 : Ex →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)
  have h2 := hL.comp x hcomp
  refine ⟨L.comp ((ContinuousLinearMap.id ℝ Ex).prod (0 : Ex →L[ℝ] ℝ)), h2, fun w => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.zero_apply]
  rw [hLy]
  unfold fser Fs
  refine tsum_congr (fun k => ?_)
  simp [ctil, dsp]

theorem Fs_fderiv {f : Mode → ℂ} (hf : RD f) (x w : Ex) : fderiv ℝ (Fs f) x w = Fs (dsp w f) x := by
  obtain ⟨L, hL, hLw⟩ := Fs_hasFDerivAt hf x
  rw [hL.fderiv, hLw]

theorem Fs_contDiff {f : Mode → ℂ} (hf : RD f) (n : ℕ) : ContDiff ℝ (n : WithTop ℕ∞) (Fs f) := by
  have h := fser_contDiffOn univ isOpen_univ isPreconnected_univ n (fun _ => f) (sdiff_const hf n)
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (fun y : Ex => fser (fun _ => f) (y, (0 : ℝ))) :=
    h.comp_contDiff (f := fun y : Ex => (y, (0 : ℝ))) (contDiff_id.prodMk contDiff_const) (fun y => ⟨mem_univ _, mem_univ _⟩)
  exact h2

theorem Fs_contDiff_top {f : Mode → ℂ} (hf : RD f) : ContDiff ℝ ∞ (Fs f) := by
  rw [contDiff_infty]
  exact fun n => Fs_contDiff hf n

theorem Fs_iter2 {f : Mode → ℂ} (hf : RD f) (x w w' : Ex) :
    iteratedFDeriv ℝ 2 (Fs f) x ![w, w'] = Fs (dsp w (dsp w' f)) x := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hC : ContDiff ℝ 2 (Fs f) := by exact_mod_cast Fs_contDiff hf 2
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (Fs f)) x :=
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hfun : (fun y => fderiv ℝ (Fs f) y w') = Fs (dsp w' f) := funext (fun y => Fs_fderiv hf y w')
  have h1 : fderiv ℝ (fun y => fderiv ℝ (Fs f) y w') x = (fderiv ℝ (fderiv ℝ (Fs f)) x).flip w' := by
    rw [fderiv_clm_apply hd1 (differentiableAt_const w')]
    simp
  have h2 : (fderiv ℝ (fderiv ℝ (Fs f)) x w) w' = fderiv ℝ (fun y => fderiv ℝ (Fs f) y w') x w := by
    rw [h1]
    rfl
  rw [h2, hfun, Fs_fderiv (rd_dsp hf w') x w]

def ev (i : Fin 3) : Ex := EuclideanSpace.single i (1 : ℝ)

lemma sum_ev (k : Mode) (i : Fin 3) : ∑ j, (k j : ℂ) * ((ev i j : ℝ) : ℂ) = (k i : ℂ) := by
  have h : ∀ j, ((ev i j : ℝ) : ℂ) = if j = i then 1 else 0 := by
    intro j
    simp only [ev, EuclideanSpace.single_apply]
    split_ifs <;> simp
  simp [h]

lemma lap_alg (k : Mode) (c : ℂ) :
    -((waveSq k : ℝ) : ℂ) * c = ∑ i : Fin 3, ((2 * π * Complex.I * (k i : ℂ)) * ((2 * π * Complex.I * (k i : ℂ)) * c)) := by
  simp only [waveSq, modeSq, Fin.sum_univ_three]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(4 * (π : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * c)) * hI

def lapc (f : Mode → ℂ) : Mode → ℂ := fun k => -((waveSq k : ℝ) : ℂ) * f k

lemma dsp_ev_ev (f : Mode → ℂ) (i : Fin 3) (k : Mode) :
    dsp (ev i) (dsp (ev i) f) k = (2 * π * Complex.I * (k i : ℂ)) * ((2 * π * Complex.I * (k i : ℂ)) * f k) := by
  simp only [dsp, sum_ev]

lemma lapc_eq (f : Mode → ℂ) (k : Mode) : lapc f k = ∑ i, dsp (ev i) (dsp (ev i) f) k := by
  simp only [lapc, dsp_ev_ev]
  exact lap_alg k (f k)

lemma rd_lapc {f : Mode → ℂ} (hf : RD f) : RD (lapc f) := by
  have h : ∀ i : Fin 3, RD (dsp (ev i) (dsp (ev i) f)) := fun i => rd_dsp (rd_dsp hf _) _
  intro q
  choose C hC0 hC using fun i : Fin 3 => h i q
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun k => ?_⟩
  rw [lapc_eq]
  calc weight q k * ‖∑ i, dsp (ev i) (dsp (ev i) f) k‖
      ≤ weight q k * ∑ i, ‖dsp (ev i) (dsp (ev i) f) k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nn _ _)
    _ = ∑ i, weight q k * ‖dsp (ev i) (dsp (ev i) f) k‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ i, C i := Finset.sum_le_sum (fun i _ => hC i k)

theorem Fs_laplacian {f : Mode → ℂ} (hf : RD f) (x : Ex) : Δ (Fs f) x = Fs (lapc f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (Fs f) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  have h : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (Fs f) x ![ev i, ev i] = Fs (dsp (ev i) (dsp (ev i) f)) x :=
    fun i => Fs_iter2 hf x _ _
  simp only [ev] at h ⊢
  simp only [h]
  unfold Fs
  rw [← Summable.tsum_finsetSum (fun i _ => Fs_summable (rd_dsp (rd_dsp hf _) _) x)]
  refine tsum_congr (fun k => ?_)
  rw [← Finset.sum_mul, lapc_eq]
  rfl

lemma expk_period (k : Mode) (x : Ex) (i : Fin 3) : expk k (x + ev i) = expk k x := by
  unfold expk
  have h1 : ∀ j, (k j : ℂ) * (((x + ev i) j : ℝ) : ℂ) = (k j : ℂ) * ((x j : ℝ) : ℂ) + (k j : ℂ) * ((ev i j : ℝ) : ℂ) := by
    intro j
    simp only [PiLp.add_apply]
    push_cast
    ring
  have hs : ∑ j, (k j : ℂ) * (((x + ev i) j : ℝ) : ℂ) = (∑ j, (k j : ℂ) * ((x j : ℝ) : ℂ)) + (k i : ℂ) := by
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, sum_ev]
  have h : (2 * π * Complex.I * ∑ j, (k j : ℂ) * (((x + ev i) j : ℝ) : ℂ)) =
      (2 * π * Complex.I * ∑ j, (k j : ℂ) * ((x j : ℝ) : ℂ)) + (k i : ℤ) * (2 * π * Complex.I) := by
    rw [hs]
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Fs_period (f : Mode → ℂ) (x : Ex) (i : Fin 3) : Fs f (x + ev i) = Fs f x := by
  unfold Fs
  exact tsum_congr (fun k => by rw [expk_period])

lemma conj_expk (k : Mode) (x : Ex) : (starRingEnd ℂ) (expk k x) = expk (-k) x := by
  unfold expk
  rw [← Complex.exp_conj]
  congr 1
  have hS : (starRingEnd ℂ) (∑ i, (k i : ℂ) * ((x i : ℝ) : ℂ)) = ∑ i, (k i : ℂ) * ((x i : ℝ) : ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul]
    simp
  have hS2 : ∑ i, (((-k) i : ℤ) : ℂ) * ((x i : ℝ) : ℂ) = -(∑ i, (k i : ℂ) * ((x i : ℝ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  rw [hS2, map_mul, hS]
  have h2 : (starRingEnd ℂ) (2 * (π : ℂ) * Complex.I) = -(2 * π * Complex.I) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [h2]
  ring

theorem Fs_real {f : Mode → ℂ} (hr : ∀ k, f (-k) = star (f k)) (x : Ex) : (starRingEnd ℂ) (Fs f x) = Fs f x := by
  unfold Fs
  rw [Complex.conj_tsum]
  have : (fun k => (starRingEnd ℂ) (f k * expk k x)) = fun k => f (-k) * expk (-k) x := by
    funext k
    rw [map_mul, conj_expk, hr k]
    rfl
  rw [this]
  exact (Equiv.neg Mode).tsum_eq (fun k => f k * expk k x)

theorem Fs_im_zero {f : Mode → ℂ} (hr : ∀ k, f (-k) = star (f k)) (x : Ex) : ((Fs f x).re : ℂ) = Fs f x := by
  have h := Fs_real hr x
  rw [Complex.conj_eq_iff_re] at h
  exact h

#print axioms rd_dsp
#print axioms Fs_hasFDerivAt
#print axioms Fs_contDiff_top
#print axioms Fs_iter2
#print axioms Fs_laplacian
#print axioms Fs_period
#print axioms Fs_real

end

end E35P4C
