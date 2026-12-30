import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import E35P3Joint

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P3R (DiffN Reg)

namespace E35P4A

noncomputable section

def vw (M j : ℕ) : ℝ := (Lagrange.basis (Finset.Icc 1 M) (fun i : ℕ => -(i : ℝ)) j).eval 1

theorem vw_sum (M r : ℕ) (hr : r < M) : ∑ j ∈ Finset.Icc 1 M, vw M j * (-(j : ℝ)) ^ r = 1 := by
  have hinj : Set.InjOn (fun i : ℕ => -(i : ℝ)) (↑(Finset.Icc 1 M) : Set ℕ) := by
    intro a _ b _ h
    simpa using h
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ r).degree < ((Finset.Icc 1 M).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have h := Lagrange.eq_interpolate hinj hdeg
  have h1 := congrArg (Polynomial.eval (1 : ℝ)) h
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow] at h1
  calc ∑ j ∈ Finset.Icc 1 M, vw M j * (-(j : ℝ)) ^ r
      = ∑ j ∈ Finset.Icc 1 M, (-(j : ℝ)) ^ r * (Lagrange.basis (Finset.Icc 1 M) (fun i : ℕ => -(i : ℝ)) j).eval 1 :=
        Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = 1 := h1.symm

def shiftW (a : ℕ → ℝ) : ℕ → ℝ := fun j => -(j : ℝ) * a j

lemma shiftW_cond (M n : ℕ) (a : ℕ → ℝ) (h : ∀ r ≤ n + 1, ∑ j ∈ Finset.Icc 1 M, a j * (-(j : ℝ)) ^ r = 1) :
    ∀ r ≤ n, ∑ j ∈ Finset.Icc 1 M, shiftW a j * (-(j : ℝ)) ^ r = 1 := by
  intro r hr
  have := h (r + 1) (by omega)
  rw [← this]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [shiftW, pow_succ]
  ring

def ext1 (M : ℕ) (a : ℕ → ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then φ t else ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * t)

lemma ext1_nonneg {M : ℕ} {a : ℕ → ℝ} {φ : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) : ext1 M a φ t = φ t := by
  simp [ext1, ht]

lemma ext1_neg {M : ℕ} {a : ℕ → ℝ} {φ : ℝ → ℂ} {t : ℝ} (ht : t < 0) :
    ext1 M a φ t = ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * t) := by
  simp [ext1, not_le.2 ht]

lemma nodes_mem (T : ℝ) (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (ht : t ∈ Ioo (-T / M) 0) {j : ℕ} (hj : j ∈ Finset.Icc 1 M) :
    0 < -(j : ℝ) * t ∧ -(j : ℝ) * t < T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
  have hjM : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.1 hj).2
  have h1 : -T < M * t := by
    have := ht.1
    rw [div_lt_iff₀ hMpos] at this
    linarith
  have h2 := ht.2
  constructor
  · nlinarith
  · nlinarith

lemma ext1_continuousOn (T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 1 ≤ M) (a : ℕ → ℝ)
    (ha0 : ∑ j ∈ Finset.Icc 1 M, a j = 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (ext1 M a φ) (Ioo (-T / M) T) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy t 0 with h | h | h
  ·
    have hev : ext1 M a φ =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * s) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact ext1_neg hs
    refine ContinuousAt.congr ?_ hev.symm
    refine tendsto_finsetSum _ (fun j hj => ContinuousAt.tendsto ?_)
    obtain ⟨hj0, hjT⟩ := nodes_mem T M hM ⟨ht.1, h⟩ hj
    have hc : ContinuousAt φ (-(j : ℝ) * t) :=
      (hφ.continuousAt (Icc_mem_nhds hj0 hjT))
    exact continuousAt_const.mul (hc.comp (by fun_prop : ContinuousAt (fun s : ℝ => -(j : ℝ) * s) t))
  · subst h
    rw [continuousAt_iff_continuous_left_right]
    have hφ0 : ContinuousWithinAt φ (Ici 0) 0 :=
      (hφ 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
    constructor
    · have hg : ContinuousWithinAt (fun s => ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * s)) (Iic 0) 0 := by
        refine tendsto_finsetSum _ (fun j hj => ContinuousWithinAt.tendsto ?_)
        refine continuousWithinAt_const.mul ?_
        have hmaps : MapsTo (fun s : ℝ => -(j : ℝ) * s) (Iic 0) (Ici 0) := by
          intro s hs
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          simp only [mem_Iic] at hs
          simp only [mem_Ici]
          nlinarith
        have h0 : (fun s : ℝ => -(j : ℝ) * s) 0 = 0 := by simp
        have hφ0' : ContinuousWithinAt φ (Ici 0) ((fun s : ℝ => -(j : ℝ) * s) 0) := by rw [h0]; exact hφ0
        exact hφ0'.comp (by fun_prop : ContinuousWithinAt (fun s : ℝ => -(j : ℝ) * s) (Iic 0) 0) hmaps
      refine hg.congr (fun s hs => ?_) ?_
      · rcases lt_or_eq_of_le (mem_Iic.1 hs) with hs' | hs'
        · exact ext1_neg hs'
        · subst hs'
          simp only [ext1_nonneg le_rfl, mul_zero, ← Finset.sum_mul]
          have : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ)) = 1 := by exact_mod_cast ha0
          rw [this, one_mul]
      · simp only [ext1_nonneg le_rfl, mul_zero, ← Finset.sum_mul]
        have : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ)) = 1 := by exact_mod_cast ha0
        rw [this, one_mul]
    · exact hφ0.congr (fun s hs => ext1_nonneg hs) (ext1_nonneg le_rfl)
  ·
    have hev : ext1 M a φ =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact ext1_nonneg hs.le
    refine ContinuousAt.congr ?_ hev.symm
    exact hφ.continuousAt (Icc_mem_nhds h ht.2)

lemma ext1_hasDerivAt (T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 1 ≤ M) (a : ℕ → ℝ)
    (ha0 : ∑ j ∈ Finset.Icc 1 M, a j * (-(j : ℝ)) ^ 0 = 1) (ha1 : ∑ j ∈ Finset.Icc 1 M, a j * (-(j : ℝ)) ^ 1 = 1)
    (φ φ' : ℝ → ℂ) (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t) :
    ∀ t ∈ Ioo (-T / M) T, HasDerivAt (ext1 M a φ) (ext1 M (shiftW a) φ' t) t := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  intro t ht
  rcases lt_trichotomy t 0 with h | h | h
  ·
    have hev : ext1 M a φ =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * s) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact ext1_neg hs
    have hder : HasDerivAt (fun s => ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * s))
        (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * ((-(j : ℝ)) • φ' (-(j : ℝ) * t))) t := by
      refine HasDerivAt.fun_sum (fun j hj => ?_)
      obtain ⟨hj0, hjT⟩ := nodes_mem T M hM ⟨ht.1, h⟩ hj
      have hφt : HasDerivAt φ (φ' (-(j : ℝ) * t)) (-(j : ℝ) * t) :=
        (hd _ ⟨hj0.le, hjT.le⟩).hasDerivAt (Icc_mem_nhds hj0 hjT)
      have hin : HasDerivAt (fun s : ℝ => -(j : ℝ) * s) (-(j : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(j : ℝ))
      exact (hφt.scomp t hin).const_mul (a j : ℂ)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [ext1_neg h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [shiftW, Complex.real_smul]
    push_cast
    ring
  · subst h
    have hright : HasDerivWithinAt (ext1 M a φ) (φ' 0) (Ici 0) 0 := by
      have h1 : HasDerivWithinAt φ (φ' 0) (Ici 0) 0 :=
        (hd 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
      exact h1.congr (fun s hs => ext1_nonneg hs) (ext1_nonneg le_rfl)
    have hleft : HasDerivWithinAt (ext1 M a φ) (φ' 0) (Iic 0) 0 := by
      have h1 : HasDerivWithinAt φ (φ' 0) (Ici 0) 0 :=
        (hd 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
      have hg : HasDerivWithinAt (fun s => ∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * φ (-(j : ℝ) * s))
          (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * ((-(j : ℝ)) • φ' 0)) (Iic 0) 0 := by
        refine HasDerivWithinAt.fun_sum (fun j hj => ?_)
        have hmaps : MapsTo (fun s : ℝ => -(j : ℝ) * s) (Iic 0) (Ici 0) := by
          intro s hs
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          simp only [mem_Iic] at hs
          simp only [mem_Ici]
          nlinarith
        have hin : HasDerivWithinAt (fun s : ℝ => -(j : ℝ) * s) (-(j : ℝ)) (Iic 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(j : ℝ))).hasDerivWithinAt (s := Iic 0)
        have h0 : (fun s : ℝ => -(j : ℝ) * s) 0 = 0 := by simp
        have hφ' : HasDerivWithinAt φ (φ' 0) (Ici 0) ((fun s : ℝ => -(j : ℝ) * s) 0) := by rw [h0]; exact h1
        exact (hφ'.scomp 0 hin hmaps).const_mul (a j : ℂ)
      have hval : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * ((-(j : ℝ)) • φ' 0)) = φ' 0 := by
        have h1' : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * (-(j : ℂ))) = 1 := by
          have := ha1
          simp only [pow_one] at this
          exact_mod_cast this
        calc (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * ((-(j : ℝ)) • φ' 0))
            = (∑ j ∈ Finset.Icc 1 M, (a j : ℂ) * (-(j : ℂ))) * φ' 0 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp only [Complex.real_smul]
              push_cast
              ring
          _ = φ' 0 := by rw [h1', one_mul]
      rw [hval] at hg
      refine hg.congr (fun s hs => ?_) ?_
      · rcases lt_or_eq_of_le (mem_Iic.1 hs) with hs' | hs'
        · exact ext1_neg hs'
        · subst hs'
          have : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ)) = 1 := by
            have := ha0
            simp only [pow_zero, mul_one] at this
            exact_mod_cast this
          simp only [ext1_nonneg le_rfl, mul_zero, ← Finset.sum_mul, this, one_mul]
      · have : (∑ j ∈ Finset.Icc 1 M, (a j : ℂ)) = 1 := by
          have := ha0
          simp only [pow_zero, mul_one] at this
          exact_mod_cast this
        simp only [ext1_nonneg le_rfl, mul_zero, ← Finset.sum_mul, this, one_mul]
    have hU := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
    simpa [ext1_nonneg le_rfl] using hU
  ·
    have hev : ext1 M a φ =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact ext1_nonneg hs.le
    have hφt : HasDerivAt φ (φ' t) t := (hd t ⟨h.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds h ht.2)
    rw [ext1_nonneg h.le]
    exact hφt.congr_of_eventuallyEq hev

def extF (M : ℕ) (a : ℕ → ℝ) (ψ : ℝ → Field) (t : ℝ) : Field := fun k b => ext1 M a (fun s => ψ s k b) t

lemma extF_nonneg {M : ℕ} {a : ℕ → ℝ} {ψ : ℝ → Field} {t : ℝ} (ht : 0 ≤ t) : extF M a ψ t = ψ t := by
  funext k b
  exact ext1_nonneg ht

def RegI (I : Set ℝ) (ψ : ℝ → Field) : Prop :=
  (∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ j : Mode, weight q j * Acomp (ψ t) j ≤ C) ∧
    ∀ j a, ContinuousOn (fun t => ψ t j a) I

def DiffI (I : Set ℝ) : ℕ → (ℝ → Field) → Prop
  | 0, ψ => RegI I ψ
  | n + 1, ψ => RegI I ψ ∧ ∃ ψ' : ℝ → Field, (∀ j a, ∀ t ∈ I, HasDerivAt (fun s => ψ s j a) (ψ' t j a) t) ∧ DiffI I n ψ'

lemma acomp_extF_le (M : ℕ) (a : ℕ → ℝ) (ψ : ℝ → Field) (t : ℝ) (ht : t < 0) (j : Mode) :
    Acomp (extF M a ψ t) j ≤ ∑ i ∈ Finset.Icc 1 M, |a i| * Acomp (ψ (-(i : ℝ) * t)) j := by
  unfold Acomp
  have h1 : ∀ b : Fin 3, ‖extF M a ψ t j b‖ ≤ ∑ i ∈ Finset.Icc 1 M, |a i| * ‖ψ (-(i : ℝ) * t) j b‖ := by
    intro b
    show ‖ext1 M a (fun s => ψ s j b) t‖ ≤ _
    rw [ext1_neg ht]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ∑ b : Fin 3, ‖extF M a ψ t j b‖ ≤ ∑ b : Fin 3, ∑ i ∈ Finset.Icc 1 M, |a i| * ‖ψ (-(i : ℝ) * t) j b‖ :=
        Finset.sum_le_sum (fun b _ => h1 b)
    _ = ∑ i ∈ Finset.Icc 1 M, |a i| * ∑ b : Fin 3, ‖ψ (-(i : ℝ) * t) j b‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]

lemma regI_ext (T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 1 ≤ M) (a : ℕ → ℝ)
    (ha0 : ∑ j ∈ Finset.Icc 1 M, a j = 1) (ψ : ℝ → Field) (hψ : Reg T ψ) : RegI (Ioo (-T / M) T) (extF M a ψ) := by
  refine ⟨fun q => ?_, fun j b => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hψ.1 q
    refine ⟨C * (1 + ∑ i ∈ Finset.Icc 1 M, |a i|), by positivity, fun t ht k => ?_⟩
    have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 M, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    rcases lt_or_ge t 0 with h | h
    · have h2 := acomp_extF_le M a ψ t h k
      have h3 : weight q k * Acomp (extF M a ψ t) k ≤ ∑ i ∈ Finset.Icc 1 M, |a i| * (weight q k * Acomp (ψ (-(i : ℝ) * t)) k) := by
        calc weight q k * Acomp (extF M a ψ t) k ≤ weight q k * ∑ i ∈ Finset.Icc 1 M, |a i| * Acomp (ψ (-(i : ℝ) * t)) k :=
              mul_le_mul_of_nonneg_left h2 (OpenObligations.Torus.K5.Closed.weight_nn _ _)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
      have h4 : ∑ i ∈ Finset.Icc 1 M, |a i| * (weight q k * Acomp (ψ (-(i : ℝ) * t)) k) ≤ ∑ i ∈ Finset.Icc 1 M, |a i| * C := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        obtain ⟨hi0, hiT⟩ := nodes_mem T M hM ⟨ht.1, h⟩ hi
        exact mul_le_mul_of_nonneg_left (hC _ ⟨hi0.le, hiT.le⟩ k) (abs_nonneg _)
      calc weight q k * Acomp (extF M a ψ t) k ≤ ∑ i ∈ Finset.Icc 1 M, |a i| * C := h3.trans h4
        _ = C * ∑ i ∈ Finset.Icc 1 M, |a i| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        _ ≤ C * (1 + ∑ i ∈ Finset.Icc 1 M, |a i|) := mul_le_mul_of_nonneg_left (by linarith) hC0
    · rw [extF_nonneg h]
      calc weight q k * Acomp (ψ t) k ≤ C := hC t ⟨h, ht.2.le⟩ k
        _ ≤ C * (1 + ∑ i ∈ Finset.Icc 1 M, |a i|) := by nlinarith
  · exact ext1_continuousOn T hT M hM a ha0 (fun s => ψ s j b) (hψ.2 j b)

theorem diffI_ext (T : ℝ) (hT : 0 < T) (M : ℕ) (hM : 1 ≤ M) :
    ∀ (n : ℕ) (a : ℕ → ℝ), (∀ r ≤ n, ∑ j ∈ Finset.Icc 1 M, a j * (-(j : ℝ)) ^ r = 1) →
      ∀ ψ : ℝ → Field, DiffN T n ψ → DiffI (Ioo (-T / M) T) n (extF M a ψ) := by
  intro n
  induction n with
  | zero =>
    intro a ha ψ hψ
    have h0 : ∑ j ∈ Finset.Icc 1 M, a j = 1 := by simpa using ha 0 le_rfl
    exact regI_ext T hT M hM a h0 ψ hψ
  | succ n ih =>
    intro a ha ψ hψ
    obtain ⟨hr, ψ', hd, h'⟩ := hψ
    have h0 : ∑ j ∈ Finset.Icc 1 M, a j = 1 := by simpa using ha 0 (Nat.zero_le _)
    refine ⟨regI_ext T hT M hM a h0 ψ hr, extF M (shiftW a) ψ', fun j b t ht => ?_,
      ih (shiftW a) (shiftW_cond M n a ha) ψ' h'⟩
    exact ext1_hasDerivAt T hT M hM a (ha 0 (Nat.zero_le _)) (ha 1 (by omega)) (fun s => ψ s j b) (fun s => ψ' s j b)
      (fun s hs => hd j b s hs) t ht

#print axioms vw_sum
#print axioms ext1_continuousOn
#print axioms ext1_hasDerivAt
#print axioms diffI_ext

end

end E35P4A
