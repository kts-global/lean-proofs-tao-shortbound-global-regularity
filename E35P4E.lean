import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import E35P3Joint
import E35P4A
import E35P4B
import E35P4C

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real ContDiff
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P3R (DiffN Reg DerivOK)
open E35P4A (extF extF_nonneg DiffI RegI diffI_ext vw vw_sum)
open E35P4B (Ex expk norm_expk continuous_expk fser SReg SDiffI sreg_bound fser_contDiffOn)

namespace E35P4E

noncomputable section

lemma sreg_of_regI (I : Set ℝ) (ψ : ℝ → Field) (b : Fin 3) (h : RegI I ψ) : SReg I (fun t k => ψ t k b) := by
  intro q
  obtain ⟨C, hC0, hC⟩ := h.1 q
  refine ⟨C, hC0, fun t ht k => ?_⟩
  exact (mul_le_mul_of_nonneg_left (E35P3N.single_le_acomp (ψ t) k b) (OpenObligations.Torus.K5.Closed.weight_nn _ _)).trans (hC t ht k)

theorem diffI_sdiff (I : Set ℝ) (b : Fin 3) : ∀ (n : ℕ) (ψ : ℝ → Field), DiffI I n ψ → SDiffI I n (fun t k => ψ t k b) := by
  intro n
  induction n with
  | zero =>
    intro ψ h
    exact ⟨sreg_of_regI I ψ b h, fun k => h.2 k b⟩
  | succ n ih =>
    intro ψ h
    obtain ⟨hr, ψ', hd, h'⟩ := h
    exact ⟨sreg_of_regI I ψ b hr, fun t k => ψ' t k b, fun k t ht => hd k b t ht, ih ψ' h'⟩

theorem fser_contDiffOn_Ici (ψ : ℝ → Field) (b : Fin 3) (hψ : ∀ T : ℝ, 0 < T → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => ∑' k, ψ p.2 k b * expk k p.1) ((univ : Set Ex) ×ˢ Ici (0 : ℝ)) := by
  rw [contDiffOn_infty]
  intro n
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨x, t0⟩ ⟨_, ht0⟩
  have ht0' : (0 : ℝ) ≤ t0 := ht0
  set T : ℝ := t0 + 1 with hT
  have hTpos : 0 < T := by rw [hT]; linarith
  set M : ℕ := n + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  refine ⟨(univ : Set Ex) ×ˢ Iio T, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, ?_⟩, ?_⟩
  · show t0 < T
    rw [hT]; linarith
  · have hvw : ∀ r ≤ n, ∑ j ∈ Finset.Icc 1 M, vw M j * (-(j : ℝ)) ^ r = 1 := fun r hr => vw_sum M r (by omega)
    have hext := diffI_ext T hTpos M hM1 n (vw M) hvw ψ (hψ T hTpos n)
    have hsd := diffI_sdiff (Ioo (-T / M) T) b n _ hext
    have hC := fser_contDiffOn (Ioo (-T / M) T) isOpen_Ioo isPreconnected_Ioo n _ hsd
    have hsub : ((univ : Set Ex) ×ˢ Ici (0 : ℝ)) ∩ ((univ : Set Ex) ×ˢ Iio T) ⊆ (univ : Set Ex) ×ˢ Ioo (-T / M) T := by
      rintro ⟨y, s⟩ ⟨⟨_, hs0⟩, ⟨_, hsT⟩⟩
      refine ⟨mem_univ _, ?_, hsT⟩
      have hs0' : (0 : ℝ) ≤ s := hs0
      have : -T / M < 0 := by
        have : (0 : ℝ) < T / M := div_pos hTpos hMpos
        rw [neg_div]; linarith
      linarith
    refine (hC.mono hsub).congr (fun p hp => ?_)
    have hs0 : (0 : ℝ) ≤ p.2 := hp.1.2
    unfold fser
    refine tsum_congr (fun k => ?_)
    show _ = extF M (vw M) ψ p.2 k b * _
    rw [extF_nonneg hs0]

theorem re_contDiffOn_Ici (ψ : ℝ → Field) (b : Fin 3) (hψ : ∀ T : ℝ, 0 < T → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => (∑' k, ψ p.2 k b * expk k p.1).re) ((univ : Set Ex) ×ˢ Ici (0 : ℝ)) :=
  Complex.reCLM.contDiff.comp_contDiffOn (fser_contDiffOn_Ici ψ b hψ)

theorem synth_contDiffOn (ψ : ℝ → Field) (hψ : ∀ T : ℝ, 0 < T → ∀ n : ℕ, DiffN T n ψ) :
    ContDiffOn ℝ ∞ (fun p : Ex × ℝ => synth (ψ p.2) p.1) ((univ : Set Ex) ×ˢ Ici (0 : ℝ)) := by
  rw [contDiffOn_euclidean]
  intro a
  exact re_contDiffOn_Ici ψ a hψ

lemma reg_coeff_bound (T : ℝ) (ψ : ℝ → Field) (h : Reg T ψ) (b : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ k : Mode, ‖ψ t k b‖ ≤ C * weight (-4) k := by
  have hs : SReg (Icc (0 : ℝ) T) (fun t k => ψ t k b) := by
    intro q
    obtain ⟨C, hC0, hC⟩ := h.1 q
    refine ⟨C, hC0, fun t ht k => ?_⟩
    exact (mul_le_mul_of_nonneg_left (E35P3N.single_le_acomp (ψ t) k b) (OpenObligations.Torus.K5.Closed.weight_nn _ _)).trans (hC t ht k)
  exact sreg_bound _ _ hs 4

theorem series_time_deriv (T : ℝ) (hT : 0 ≤ T) (ψ ψ' : ℝ → Field) (hψ : Reg T ψ) (hψ' : Reg T ψ') (hd : DerivOK T ψ ψ')
    (b : Fin 3) (x : Ex) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => ∑' k, ψ s k b * expk k x) (∑' k, ψ' t k b * expk k x) (Icc 0 T) t := by
  obtain ⟨C, hC0, hC⟩ := reg_coeff_bound T ψ hψ b
  obtain ⟨C', hC0', hC'⟩ := reg_coeff_bound T ψ' hψ' b
  have hsw := E35P3N.summable_weight_neg 4 (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hsum0 : Summable (fun k : Mode => ψ 0 k b * expk k x) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hsw.mul_left C))
    rw [norm_mul, norm_expk, mul_one]
    exact hC 0 h0 k
  have := E35P3.hasDerivWithinAt_tsum_Icc T hT (fun (k : Mode) (s : ℝ) => ψ s k b * expk k x)
    (fun (k : Mode) (s : ℝ) => ψ' s k b * expk k x) (fun k => C' * weight (-4) k) (hsw.mul_left C')
    (fun k s hs => ((hd k b s hs).mul_const (expk k x)))
    (fun k => (hψ'.2 k b).mul_const (expk k x))
    (fun k s hs => by
      rw [norm_mul, norm_expk, mul_one]
      exact hC' s hs k)
    hsum0 t ht
  exact this.2

theorem series_time_deriv_Ici (T : ℝ) (hT : 0 ≤ T) (ψ ψ' : ℝ → Field) (hψ : Reg T ψ) (hψ' : Reg T ψ') (hd : DerivOK T ψ ψ')
    (b : Fin 3) (x : Ex) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < T) :
    HasDerivWithinAt (fun s => ∑' k, ψ s k b * expk k x) (∑' k, ψ' t k b * expk k x) (Ici 0) t := by
  have h := series_time_deriv T hT ψ ψ' hψ hψ' hd b x t ⟨ht0, htT.le⟩
  refine h.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio T, isOpen_Iio, htT, fun s hs => ⟨hs.2, hs.1.le⟩⟩

#print axioms diffI_sdiff
#print axioms fser_contDiffOn_Ici
#print axioms synth_contDiffOn
#print axioms series_time_deriv
#print axioms series_time_deriv_Ici

end

end E35P4E
