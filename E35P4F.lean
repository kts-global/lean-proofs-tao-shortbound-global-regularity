import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import ClayStatement.Fefferman
import E35P3Joint
import E35P4A
import E35P4B
import E35P4C
import E35P4D
import E35P4E

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real Laplacian ContDiff
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P3R (DiffN Reg DerivOK)
open E35P4B (Ex expk)
open E35P4C (RD Fs dsp ev lapc rd_dsp rd_lapc Fs_summable Fs_summable_norm Fs_hasFDerivAt Fs_fderiv Fs_contDiff Fs_laplacian Fs_period Fs_real Fs_im_zero)
open E35P4D (RDF rd_comp advect_series)

namespace E35P4F

noncomputable section

theorem Fs_add {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (x : Ex) :
    Fs (fun k => f k + g k) x = Fs f x + Fs g x := by
  unfold Fs
  rw [← (Fs_summable hf x).tsum_add (Fs_summable hg x)]
  exact tsum_congr (fun k => by ring)

theorem Fs_sub {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (x : Ex) :
    Fs (fun k => f k - g k) x = Fs f x - Fs g x := by
  unfold Fs
  rw [← (Fs_summable hf x).tsum_sub (Fs_summable hg x)]
  exact tsum_congr (fun k => by ring)

theorem Fs_smul (c : ℂ) (f : Mode → ℂ) (x : Ex) : Fs (fun k => c * f k) x = c * Fs f x := by
  unfold Fs
  rw [← tsum_mul_left]
  exact tsum_congr (fun k => by ring)

theorem Fs_zero (x : Ex) : Fs (fun _ => (0 : ℂ)) x = 0 := by
  unfold Fs
  simp

lemma rdf_nonlin {w : Field} (hw : RDF w) : RDF (nonlin w) := by
  have hb : E35P3N.PW 0 (fun _ => w) := fun q => by
    obtain ⟨C, hC0, hC⟩ := hw q
    exact ⟨C, hC0, fun t _ j => hC j⟩
  have h := E35P3N.pw_nl2 0 (fun _ => w) (fun _ => w) hb hb
  intro q
  obtain ⟨C, hC0, hC⟩ := h q
  exact ⟨C, hC0, fun j => hC 0 ⟨le_rfl, le_rfl⟩ j⟩

lemma rdf_of_reg {T : ℝ} {ψ : ℝ → Field} (h : Reg T ψ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : RDF (ψ t) := by
  intro q
  obtain ⟨C, hC0, hC⟩ := h.1 q
  exact ⟨C, hC0, fun j => hC t ht j⟩

theorem reg_dU (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : Field) (hall : ∀ r, InHs r u₀) (u : ℝ → Field)
    (hu : MildSolution 2 ν T u₀ u) : Reg T (E35P3N.dU ν u) := by
  have ih := E35P3S.diffN_u ν T hν hT u₀ hall u hu 0
  have hfun : E35P3N.dU ν u = fun t => (fun k a => E35P3R.Mult (E35P3S.Asym ν) (u t) k a +
      E35P3R.Mult E35P3S.AlerN (OpenObligations.Torus.NC.nonlin2 (u t) (u t)) k a) := funext (E35P3S.dU_eq ν u)
  have h1 := E35P3R.diffN_mult T (E35P3S.Asym ν) (4 * π ^ 2 * ν) 2 (by positivity) (E35P3S.asym_bound ν hν.le) 0 ih
  have h2 := E35P3R.diffN_nl2 T hT 0 ih ih
  have h3 := E35P3R.diffN_mult T E35P3S.AlerN 2 0 (by norm_num) (fun k a i => by
      show ‖-(E35P3S.Aler k a i)‖ ≤ 2 * weight 0 k
      rw [norm_neg]; exact E35P3S.aler_bound k a i) 0 h2
  rw [hfun]
  exact E35P3R.diffN_add T 0 h1 h3

theorem hasDerivWithinAt_toLp {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ a, HasDerivWithinAt (fun r => g r a) (g' a) s t) :
    HasDerivWithinAt (fun r => (WithLp.toLp 2 (g r) : Ex)) (WithLp.toLp 2 g' : Ex) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  intro a
  have := (h a).hasFDerivWithinAt
  refine this.congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
  simp

theorem synth_apply (w : Field) (y : Ex) (a : Fin 3) : (synth w y) a = (Fs (fun k => w k a) y).re := rfl

theorem fderiv_synth_apply {w : Field} (hw : RDF w) (x w' : Ex) (a : Fin 3) :
    (fderiv ℝ (synth w) x w') a = (Fs (dsp w' (fun k => w k a)) x).re := by
  have hdiff : DifferentiableAt ℝ (synth w) x := by
    rw [differentiableAt_piLp]
    intro i
    have h1 : Differentiable ℝ (Fs (fun k => w k i)) := (Fs_contDiff (rd_comp hw i) 1).differentiable (by norm_num)
    exact Complex.reCLM.differentiableAt.comp x (h1 x)
  obtain ⟨L, hL, hLw⟩ := Fs_hasFDerivAt (rd_comp hw a) x
  have h1 : HasFDerivAt (fun y => (synth w y) a) (Complex.reCLM.comp L) x := Complex.reCLM.hasFDerivAt.comp x hL
  have h2' := HasFDerivAt.comp (𝕜 := ℝ) x (g := fun f : Ex => f a) (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (synth w x) a) hdiff.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (synth w y) a) ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) a).comp (fderiv ℝ (synth w) x)) x := h2'
  have h3 := h2.unique h1
  have h4 := congrArg (fun (A : Ex →L[ℝ] ℝ) => A w') h3
  simp only [ContinuousLinearMap.comp_apply] at h4
  rw [hLw] at h4
  exact h4

theorem contDiff_synth {w : Field} (hw : RDF w) (n : ℕ) : ContDiff ℝ (n : WithTop ℕ∞) (synth w) := by
  rw [contDiff_euclidean]
  intro i
  exact Complex.reCLM.contDiff.comp (Fs_contDiff (rd_comp hw i) n)

theorem laplacian_synth_apply {w : Field} (hw : RDF w) (x : Ex) (a : Fin 3) :
    (Δ (synth w) x) a = (Fs (lapc (fun k => w k a)) x).re := by
  have hC2 : ContDiffAt ℝ 2 (synth w) x := by
    have : ContDiff ℝ 2 (synth w) := by exact_mod_cast contDiff_synth hw 2
    exact this.contDiffAt
  have h1 := hC2.laplacian_CLM_comp_left (l := PiLp.proj 2 (fun _ : Fin 3 => ℝ) a)
  have hfun : ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) a) : Ex →L[ℝ] ℝ) ∘ (synth w) = (Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ (Fs (fun k => w k a)) := by
    funext y; rfl
  rw [hfun] at h1
  have hF2 : ContDiffAt ℝ 2 (Fs (fun k => w k a)) x := by
    have : ContDiff ℝ 2 (Fs (fun k => w k a)) := by exact_mod_cast Fs_contDiff (rd_comp hw a) 2
    exact this.contDiffAt
  have h2 := hF2.laplacian_CLM_comp_left (l := (Complex.reCLM : ℂ →L[ℝ] ℝ))
  rw [h2] at h1
  simp only [Function.comp_apply] at h1
  rw [Fs_laplacian (rd_comp hw a)] at h1
  exact h1.symm

theorem gradient_apply (g : Ex → ℝ) (x : Ex) (a : Fin 3) : (gradient g x) a = fderiv ℝ g x (ev a) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Ex) (x := ev a) (y := fderiv ℝ g x)
  have h2 : ∀ y : Ex, inner ℝ y (ev a) = y a := by
    intro y
    simp [ev, EuclideanSpace.inner_single_right]
  show ((InnerProductSpace.toDual ℝ Ex).symm (fderiv ℝ g x)) a = _
  rw [← h2, h]

theorem fderiv_re_series (f : Mode → ℂ) (hf : RD f) (x w' : Ex) :
    fderiv ℝ (fun y => (Fs f y).re) x w' = (Fs (dsp w' f) x).re := by
  obtain ⟨L, hL, hLw⟩ := Fs_hasFDerivAt hf x
  have h1 : HasFDerivAt (fun y => (Fs f y).re) (Complex.reCLM.comp L) x := Complex.reCLM.hasFDerivAt.comp x hL
  rw [h1.fderiv]
  simp [hLw]

theorem divergence_eq (f : Ex → Ex) (x : Ex) :
    NavierStokes.Comparator.divergence f x = ∑ i, (fderiv ℝ f x (ev i)) i := by
  simp only [NavierStokes.Comparator.divergence]
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ev, EuclideanSpace.inner_single_left]

theorem synth_period (w : Field) (x : Ex) (i : Fin 3) : synth w (x + EuclideanSpace.single i 1) = synth w x := by
  ext a
  show (Fs (fun k => w k a) (x + ev i)).re = (Fs (fun k => w k a) x).re
  rw [Fs_period]

theorem scalar_period (g : Mode → ℂ) (x : Ex) (i : Fin 3) :
    (Fs g (x + EuclideanSpace.single i 1)).re = (Fs g x).re := by
  have : Fs g (x + ev i) = Fs g x := Fs_period g x i
  exact congrArg Complex.re this

#print axioms hasDerivWithinAt_toLp
#print axioms fderiv_synth_apply
#print axioms laplacian_synth_apply
#print axioms gradient_apply
#print axioms divergence_eq
#print axioms reg_dU
#print axioms rdf_nonlin

end

end E35P4F
