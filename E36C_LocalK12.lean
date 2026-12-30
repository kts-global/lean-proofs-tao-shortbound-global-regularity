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
import E35P4G

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators Real Laplacian ContDiff
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P3R (DiffN Reg DerivOK)
open E35P4A (extF extF_nonneg DiffI RegI diffI_ext vw vw_sum)
open E35P4B (Ex expk norm_expk continuous_expk fser SReg SDiffI sreg_bound fser_contDiffOn)
open E35P4C (RD Fs dsp ev lapc rd_dsp rd_lapc Fs_im_zero)
open E35P4D (RDF rd_comp advect_series)
open E35P4F

namespace E36C

noncomputable section

def Life (Tstar : ENNReal) : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tstar}

theorem life_top : Life ⊤ = Ici (0 : ℝ) := by
  ext t
  simp [Life]

lemma exists_between (Tstar : ENNReal) {t : ℝ} (ht : 0 ≤ t) (h : ENNReal.ofReal t < Tstar) :
    ∃ T : ℝ, t < T ∧ ENNReal.ofReal T < Tstar := by
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hrpos : (0 : ℝ) < (r : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (lt_of_le_of_lt (_root_.zero_le : (0 : ENNReal) ≤ ENNReal.ofReal t) hr1))
  refine ⟨(r : ℝ), ?_, ?_⟩
  · have h' : ENNReal.ofReal t < ENNReal.ofReal (r : ℝ) := by rwa [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mp h'
  · rw [ENNReal.ofReal_coe_nnreal]; exact hr2

structure ClassicalOn (ν : ℝ) (S : Set ℝ) (u₀ : Ex → Ex) (v : Ex → ℝ → Ex) (p : Ex → ℝ → ℝ) : Prop where
  navier_stokes : ∀ x, ∀ t ∈ S,
    derivWithin (fun s => v x s) (Set.Ici 0) t + fderiv ℝ (fun y => v y t) x (v x t) =
      ν • Δ (fun y => v y t) x - gradient (fun y => p y t) x + (0 : Ex → ℝ → Ex) x t
  div_free : ∀ x, ∀ t ∈ S, NavierStokes.Comparator.divergence (fun y => v y t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (fun z : Ex × ℝ => v z.1 z.2) (Set.univ ×ˢ S)
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : Ex × ℝ => p z.1 z.2) (Set.univ ×ˢ S)
  velocity_periodic : ∀ t ∈ S, NavierStokes.Comparator.IsOnePeriodic (fun y => v y t)
  pressure_periodic : ∀ t ∈ S, NavierStokes.Comparator.IsOnePeriodic (fun y => p y t)

theorem fser_contDiffOn_life (Tstar : ENNReal) (ψ : ℝ → Field) (b : Fin 3)
    (hψ : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => ∑' k, ψ p.2 k b * expk k p.1) ((univ : Set Ex) ×ˢ Life Tstar) := by
  rw [contDiffOn_infty]
  intro n
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨x, t0⟩ ⟨_, ht0⟩
  obtain ⟨ht0', ht0''⟩ := ht0
  obtain ⟨T, hT1, hT2⟩ := exists_between Tstar ht0' ht0''
  have hTpos : 0 < T := lt_of_le_of_lt ht0' hT1
  set M : ℕ := n + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  refine ⟨(univ : Set Ex) ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, ?_⟩, ?_⟩
  · exact hT1
  · have hvw : ∀ r ≤ n, ∑ j ∈ Finset.Icc 1 M, vw M j * (-(j : ℝ)) ^ r = 1 := fun r hr => vw_sum M r (by omega)
    have hext := diffI_ext T hTpos M hM1 n (vw M) hvw ψ (hψ T hTpos hT2 n)
    have hsd := E35P4E.diffI_sdiff (Ioo (-T / M) T) b n _ hext
    have hC := fser_contDiffOn (Ioo (-T / M) T) isOpen_Ioo isPreconnected_Ioo n _ hsd
    have hsub : ((univ : Set Ex) ×ˢ Life Tstar) ∩ ((univ : Set Ex) ×ˢ Iio T) ⊆ (univ : Set Ex) ×ˢ Ioo (-T / M) T := by
      rintro ⟨y, s⟩ ⟨⟨_, hs0⟩, ⟨_, hsT⟩⟩
      refine ⟨mem_univ _, ?_, hsT⟩
      have hs0' : (0 : ℝ) ≤ s := hs0.1
      have : -T / M < 0 := by
        have : (0 : ℝ) < T / M := div_pos hTpos hMpos
        rw [neg_div]; linarith
      linarith
    refine (hC.mono hsub).congr (fun p hp => ?_)
    have hs0 : (0 : ℝ) ≤ p.2 := hp.1.2.1
    unfold fser
    refine tsum_congr (fun k => ?_)
    show _ = E35P4A.extF M (vw M) ψ p.2 k b * _
    rw [extF_nonneg hs0]

theorem re_contDiffOn_life (Tstar : ENNReal) (ψ : ℝ → Field) (b : Fin 3)
    (hψ : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => (∑' k, ψ p.2 k b * expk k p.1).re) ((univ : Set Ex) ×ˢ Life Tstar) :=
  Complex.reCLM.contDiff.comp_contDiffOn (fser_contDiffOn_life Tstar ψ b hψ)

theorem synth_contDiffOn_life (Tstar : ENNReal) (ψ : ℝ → Field)
    (hψ : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => synth (ψ p.2) p.1) ((univ : Set Ex) ×ˢ Life Tstar) := by
  rw [contDiffOn_euclidean]
  intro a
  exact re_contDiffOn_life Tstar ψ a hψ

theorem K12_life (ν : ℝ) (hν : 0 < ν) (u₀ : Field) (hall : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (Tstar : ENNReal) (hpos : 0 < Tstar) (u : ℝ → Field)
    (hg : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tstar → MildSolution 2 ν T u₀ u) :
    ∃ p : Ex → ℝ → ℝ, ClassicalOn ν (Life Tstar) (synth u₀) (fun x t => synth (u t) x) p := by
  have hDiff : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tstar → ∀ n : ℕ, E35P3R.DiffN T n u :=
    fun T hT hlt n => E35P3S.diffN_u ν T hν hT u₀ hall u (hg T hT hlt) n
  have hRDF : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → RDF (u t) := fun t ht ht2 =>
    rdf_of_reg (hDiff t ht ht2 0) ⟨ht, le_rfl⟩
  have hDF : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → DivFree (u t) := fun t ht ht2 =>
    OpenObligations.Torus.Tao.divFreePreserved_holds 2 ν t u₀ u (hg t ht ht2) hd t ⟨ht, le_rfl⟩
  have hRe : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → IsRealField (u t) := fun t ht ht2 =>
    OpenObligations.Torus.Tao.realPreserved_holds 2 ν t u₀ u (by norm_num) hν (hg t ht ht2) hr t ⟨ht, le_rfl⟩
  have hRDFp : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → RDF (E35P3S.pfield (u t)) := fun t ht ht2 =>
    rdf_of_reg (E35P3S.diffN_pressure ν t hν ht u₀ hall u (hg t ht ht2) 0) ⟨ht, le_rfl⟩
  have hRDFd : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → RDF (E35P3N.dU ν u t) := fun t ht ht2 =>
    rdf_of_reg (reg_dU ν t hν ht u₀ hall u (hg t ht ht2)) ⟨ht, le_rfl⟩
  refine ⟨E35P4G.pres u, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro x t ht
    obtain ⟨ht0, ht2⟩ := ht
    have hw := hRDF t ht0 ht2
    have hrw : ∀ i : Fin 3, ∀ k : Mode, (fun k => (u t) k i) (-k) = star ((fun k => (u t) k i) k) :=
      fun i k => hRe t ht0 ht2 k i
    obtain ⟨T, htT, hT2⟩ := exists_between Tstar ht0 ht2
    have hT : (0 : ℝ) ≤ T := ht0.trans htT.le

    have hder : ∀ a : Fin 3, HasDerivWithinAt (fun s => (Fs (fun k => u s k a) x).re)
        ((Fs (fun k => E35P3N.dU ν u t k a) x).re) (Ici 0) t := by
      intro a
      have h1 := E35P4E.series_time_deriv_Ici T hT u (E35P3N.dU ν u) (hDiff T hT hT2 0)
        (reg_dU ν T hν hT u₀ hall u (hg T hT hT2))
        (fun j b s hs => E35P1b.fixed_mode_deriv ν T hT u₀ u (hg T hT hT2) j b s hs) a x t ht0 htT
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1)
    have hD1 : derivWithin (fun s => synth (u s) x) (Ici 0) t =
        (WithLp.toLp 2 (fun a => (Fs (fun k => E35P3N.dU ν u t k a) x).re) : Ex) := by
      have := hasDerivWithinAt_toLp (g := fun s a => (Fs (fun k => u s k a) x).re) (s := Ici 0) (t := t) hder
      exact this.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht0)
    ext a
    change (derivWithin (fun s => synth (u s) x) (Ici 0) t + fderiv ℝ (fun y => synth (u t) y) x (synth (u t) x)) a =
      (ν • Δ (fun y => synth (u t) y) x - gradient (fun y => E35P4G.pres u y t) x + (0 : Ex → ℝ → Ex) x t) a
    rw [hD1]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]

    have hadv : (fderiv ℝ (fun y => synth (u t) y) x (synth (u t) x)) a =
        (Fs (fun k => nonlin (u t) k a) x).re := by
      have hdec := E35P4G.vec_decomp (synth (u t) x)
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
    have hgrad : (gradient (fun y => E35P4G.pres u y t) x) a = (Fs (dsp (ev a) (fun k => E35P3S.pfield (u t) k 0)) x).re := by
      rw [gradient_apply]
      exact fderiv_re_series (fun k => E35P3S.pfield (u t) k 0) (rd_comp (hRDFp t ht0 ht2) 0) x (ev a)
    rw [hgrad]

    have hAB : Fs (fun k => E35P3N.dU ν u t k a) x + Fs (fun k => nonlin (u t) k a) x =
        (ν : ℂ) * Fs (lapc (fun k => (u t) k a)) x - Fs (dsp (ev a) (fun k => E35P3S.pfield (u t) k 0)) x := by
      have e1 := (E35P4F.Fs_add (rd_comp (hRDFd t ht0 ht2) a) (rd_comp (rdf_nonlin hw) a) x).symm
      have e2 := E35P4F.Fs_sub (E35P4G.rd_smul (ν : ℂ) (rd_lapc (rd_comp hw a))) (rd_dsp (rd_comp (hRDFp t ht0 ht2) 0) (ev a)) x
      rw [E35P4F.Fs_smul] at e2
      have e3 : Fs (fun k => E35P3N.dU ν u t k a + nonlin (u t) k a) x =
          Fs (fun k => (ν : ℂ) * lapc (fun k => (u t) k a) k - dsp (ev a) (fun k => E35P3S.pfield (u t) k 0) k) x := by
        unfold Fs
        refine tsum_congr (fun k => ?_)
        congr 1
        have := E35P4G.coeff_identity ν (u t) (hDF t ht0 ht2) k a
        simpa [E35P3N.dU] using this
      rw [e1, e3, e2]
    have := congrArg Complex.re hAB
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at this
    linarith
  ·
    intro x t ht
    obtain ⟨ht0, ht2⟩ := ht
    have hw := hRDF t ht0 ht2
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
      simp [E35P4G.sum_dsp_div (hDF t ht0 ht2)]
    rw [h3]
    simp
  ·
    intro x
    have h0 : ENNReal.ofReal (0 : ℝ) < Tstar := by simpa using hpos
    show synth (u 0) x = synth u₀ x
    rw [(hg 0 le_rfl h0).initial]
  ·
    exact synth_contDiffOn_life Tstar u (fun T hT hlt n => hDiff T hT.le hlt n)
  ·
    exact re_contDiffOn_life Tstar (fun t => E35P3S.pfield (u t)) 0
      (fun T hT hlt n => E35P3S.diffN_pressure ν T hν hT.le u₀ hall u (hg T hT.le hlt) n)
  ·
    intro t ht x i
    exact synth_period (u t) x i
  ·
    intro t ht x i
    exact scalar_period (fun k => E35P3S.pfield (u t) k 0) x i

theorem K12_maximal (ν : ℝ) (hν : 0 < ν) (u₀ : Field) (hall : ∀ r, InHs r u₀) (hd : DivFree u₀)
    (hr : IsRealField u₀) (Tstar : ENNReal) (u : ℝ → Field) (hmax : IsMaximalMild 2 ν u₀ Tstar u) :
    ∃ p : Ex → ℝ → ℝ, ClassicalOn ν (Life Tstar) (synth u₀) (fun x t => synth (u t) x) p :=
  K12_life ν hν u₀ hall hd hr Tstar hmax.pos u (fun T hT hlt => hmax.mild T hT hlt)

#print axioms fser_contDiffOn_life
#print axioms synth_contDiffOn_life
#print axioms K12_life
#print axioms K12_maximal

end

end E36C
