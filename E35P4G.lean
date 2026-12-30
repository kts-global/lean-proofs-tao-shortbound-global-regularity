import E37P29_Preserve_v2
import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import ClayStatement.Fefferman
import TaoShortBound.Tao_S547_filled
import E35P3Joint
import E35P4A
import E35P4B
import E35P4C
import E35P4D
import E35P4E
import E35P4F

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators Real Laplacian ContDiff
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P4B (Ex expk)
open E35P4C (RD Fs dsp ev lapc rd_dsp rd_lapc Fs_im_zero)
open E35P4D (RDF rd_comp advect_series)
open E35P4F

namespace E35P4G

noncomputable section

def pres (u : ℝ → Field) : Ex → ℝ → ℝ := fun x t => (∑' k, E35P3S.pfield (u t) k 0 * expk k x).re

lemma vec_decomp (V : Ex) : V = ∑ i : Fin 3, V i • ev i := by
  ext j
  simp [ev, EuclideanSpace.single_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

lemma sum_dsp_div {w : Field} (hd : DivFree w) (k : Mode) : ∑ i : Fin 3, dsp (ev i) (fun k => w k i) k = 0 := by
  simp only [dsp, E35P4C.sum_ev]
  have : ∑ i : Fin 3, (2 * π * Complex.I * (k i : ℂ)) * w k i = (2 * π * Complex.I) * ∑ i : Fin 3, (k i : ℂ) * w k i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, hd k, mul_zero]

lemma rd_smul {f : Mode → ℂ} (c : ℂ) (hf : RD f) : RD (fun k => c * f k) := by
  intro q
  obtain ⟨C, hC0, hC⟩ := hf q
  refine ⟨‖c‖ * C, by positivity, fun k => ?_⟩
  calc weight q k * ‖c * f k‖ = ‖c‖ * (weight q k * ‖f k‖) := by rw [norm_mul]; ring
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)

lemma coeff_identity (ν : ℝ) (w : Field) (hd : DivFree w) (k : Mode) (a : Fin 3) :
    E35P3N.dU ν (fun _ => w) 0 k a + nonlin w k a =
      (ν : ℂ) * lapc (fun k => w k a) k - dsp (ev a) (fun k => E35P3S.pfield w k 0) k := by
  have h := E35P1c.pressure_identity w hd k a
  have hp : E35P3S.pfield w k 0 = E35P1c.phat w k := by simp [E35P3S.pfield]
  simp only [E35P3N.dU, lapc, dsp, E35P4C.sum_ev, hp]
  push_cast
  linear_combination h

theorem K12_parent (ν : ℝ) (hν : 0 < ν) (u₀ : Field) (hall : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (u : ℝ → Field) (hg : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν (synth u₀) (f := 0)
        (fun x t => synth (u t) x) p := by

  have hDiff : ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, E35P3R.DiffN T n u := fun T hT n => E35P3S.diffN_u ν T hν hT u₀ hall u (hg T hT) n
  have hRDF : ∀ t : ℝ, 0 ≤ t → RDF (u t) := fun t ht =>
    rdf_of_reg (hDiff t ht 0) ⟨ht, le_rfl⟩
  have hDF : ∀ t : ℝ, 0 ≤ t → DivFree (u t) := fun t ht =>
    Jacobs.Geometry.Preserve.divFree_preserved 2 ν t u₀ u (hg t ht) hd t ⟨ht, le_rfl⟩
  have hRe : ∀ t : ℝ, 0 ≤ t → IsRealField (u t) := fun t ht =>
    Jacobs.Geometry.Preserve.real_preserved 2 ν t u₀ u (by norm_num) hν (hg t ht) hr t ⟨ht, le_rfl⟩
  have hRDFp : ∀ t : ℝ, 0 ≤ t → RDF (E35P3S.pfield (u t)) := fun t ht =>
    rdf_of_reg (E35P3S.diffN_pressure ν t hν ht u₀ hall u (hg t ht) 0) ⟨ht, le_rfl⟩
  have hRDFd : ∀ t : ℝ, 0 ≤ t → RDF (E35P3N.dU ν u t) := fun t ht =>
    rdf_of_reg (reg_dU ν t hν ht u₀ hall u (hg t ht)) ⟨ht, le_rfl⟩
  refine ⟨pres u, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    intro x t ht
    have hw := hRDF t ht
    have hrw : ∀ i : Fin 3, ∀ k : Mode, (fun k => (u t) k i) (-k) = star ((fun k => (u t) k i) k) := fun i k => hRe t ht k i

    have hT : (0 : ℝ) ≤ t + 1 := by linarith
    have hder : ∀ a : Fin 3, HasDerivWithinAt (fun s => (Fs (fun k => u s k a) x).re)
        ((Fs (fun k => E35P3N.dU ν u t k a) x).re) (Ici 0) t := by
      intro a
      have h1 := E35P4E.series_time_deriv_Ici (t + 1) hT u (E35P3N.dU ν u) (hDiff (t + 1) hT 0)
        (reg_dU ν (t + 1) hν hT u₀ hall u (hg (t + 1) hT))
        (fun j b s hs => E35P1b.fixed_mode_deriv ν (t + 1) hT u₀ u (hg (t + 1) hT) j b s hs) a x t ht (by linarith)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1)
    have hD1 : derivWithin (fun s => synth (u s) x) (Ici 0) t =
        (WithLp.toLp 2 (fun a => (Fs (fun k => E35P3N.dU ν u t k a) x).re) : Ex) := by
      have := hasDerivWithinAt_toLp (g := fun s a => (Fs (fun k => u s k a) x).re) (s := Ici 0) (t := t) hder
      exact this.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht)
    ext a
    change (derivWithin (fun s => synth (u s) x) (Ici 0) t + fderiv ℝ (fun y => synth (u t) y) x (synth (u t) x)) a =
      (ν • Δ (fun y => synth (u t) y) x - gradient (fun y => pres u y t) x + (0 : Ex → ℝ → Ex) x t) a
    rw [hD1]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, PiLp.zero_apply, add_zero]

    have hadv : (fderiv ℝ (fun y => synth (u t) y) x (synth (u t) x)) a =
        (Fs (fun k => nonlin (u t) k a) x).re := by
      have hdec := vec_decomp (synth (u t) x)
      have h1 : fderiv ℝ (fun y => synth (u t) y) x (synth (u t) x) =
          ∑ i : Fin 3, (synth (u t) x) i • fderiv ℝ (fun y => synth (u t) y) x (ev i) := by
        conv_lhs => rw [hdec]
        rw [map_sum]
        simp only [map_smul]
      rw [h1]
      have h2 : ∀ (c : Fin 3 → ℝ) (y : Fin 3 → Ex), (∑ i, c i • y i) a = ∑ i, c i * (y i) a := by
        intro c y; simp
      rw [h2]
      have h3 : ∀ i : Fin 3, (fderiv ℝ (fun y => synth (u t) y) x (ev i)) a = (Fs (dsp (ev i) (fun k => (u t) k a)) x).re :=
        fun i => fderiv_synth_apply hw x (ev i) a
      simp only [h3, synth_apply]
      rw [← advect_series hw a x, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := Fs_im_zero (f := fun k => (u t) k i) (hrw i) x
      rw [show (Fs (fun k => (u t) k i) x * Fs (dsp (ev i) (fun k => (u t) k a)) x).re =
          (((Fs (fun k => (u t) k i) x).re : ℂ) * Fs (dsp (ev i) (fun k => (u t) k a)) x).re by rw [hi]]
      rw [Complex.re_ofReal_mul]
    rw [hadv, laplacian_synth_apply hw x a]
    have hgrad : (gradient (fun y => pres u y t) x) a = (Fs (dsp (ev a) (fun k => E35P3S.pfield (u t) k 0)) x).re := by
      rw [gradient_apply]
      exact fderiv_re_series (fun k => E35P3S.pfield (u t) k 0) (rd_comp (hRDFp t ht) 0) x (ev a)
    rw [hgrad]

    have hAB : Fs (fun k => E35P3N.dU ν u t k a) x + Fs (fun k => nonlin (u t) k a) x =
        (ν : ℂ) * Fs (lapc (fun k => (u t) k a)) x - Fs (dsp (ev a) (fun k => E35P3S.pfield (u t) k 0)) x := by
      have e1 := (E35P4F.Fs_add (rd_comp (hRDFd t ht) a) (rd_comp (rdf_nonlin hw) a) x).symm
      have e2 := E35P4F.Fs_sub (rd_smul (ν : ℂ) (rd_lapc (rd_comp hw a))) (rd_dsp (rd_comp (hRDFp t ht) 0) (ev a)) x
      rw [E35P4F.Fs_smul] at e2
      have e3 : Fs (fun k => E35P3N.dU ν u t k a + nonlin (u t) k a) x =
          Fs (fun k => (ν : ℂ) * lapc (fun k => (u t) k a) k - dsp (ev a) (fun k => E35P3S.pfield (u t) k 0) k) x := by
        unfold Fs
        refine tsum_congr (fun k => ?_)
        congr 1
        have := coeff_identity ν (u t) (hDF t ht) k a
        simpa [E35P3N.dU] using this
      rw [e1, e3, e2]
    have := congrArg Complex.re hAB
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at this
    linarith
  ·
    intro x t ht
    have hw := hRDF t ht
    change NavierStokes.Comparator.divergence (fun y => synth (u t) y) x = 0
    rw [divergence_eq]
    have h1 : ∀ i : Fin 3, (fderiv ℝ (synth (u t)) x (ev i)) i = (Fs (dsp (ev i) (fun k => (u t) k i)) x).re :=
      fun i => fderiv_synth_apply hw x (ev i) i
    simp only [h1]
    rw [← Complex.re_sum]
    have h2 := E35P4D.Fs_finsum Finset.univ (fun (i : Fin 3) (k : Mode) => dsp (ev i) (fun k => (u t) k i) k) x
      (fun i _ => E35P4C.Fs_summable (rd_dsp (rd_comp hw i) _) x)
    have h3 : ∑ i : Fin 3, Fs (dsp (ev i) (fun k => (u t) k i)) x = 0 := by
      unfold Fs
      rw [← h2]
      simp [sum_dsp_div (hDF t ht)]
    rw [h3]
    simp
  ·
    intro x
    show synth (u 0) x = synth u₀ x
    rw [(hg 0 le_rfl).initial]
  ·
    exact E35P4E.synth_contDiffOn u (fun T hT n => hDiff T hT.le n)
  ·
    exact E35P4E.re_contDiffOn_Ici (fun t => E35P3S.pfield (u t)) 0
      (fun T hT n => E35P3S.diffN_pressure ν T hν hT.le u₀ hall u (hg T hT.le) n)
  ·
    intro t ht x i
    exact synth_period (u t) x i
  ·
    intro t ht x i
    exact scalar_period (fun k => E35P3S.pfield (u t) k 0) x i

#print axioms K12_parent

end

end E35P4G
