import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.Uniq
import E35P3Joint
import E35P4A

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace E35P4B

noncomputable section

abbrev Ex := EuclideanSpace ℝ (Fin 3)

def expk (k : Mode) (x : Ex) : ℂ := Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))

lemma norm_expk (k : Mode) (x : Ex) : ‖expk k x‖ = 1 := by
  unfold expk
  have : (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) = ((2 * π * ∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma continuous_expk (k : Mode) : Continuous (fun x : Ex => expk k x) := by
  unfold expk
  have hx : ∀ i : Fin 3, Continuous (fun x : Ex => ((x i : ℝ) : ℂ)) := fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _ (fun i _ => continuous_const.mul (hx i))))

def fser (c : ℝ → Mode → ℂ) (p : Ex × ℝ) : ℂ := ∑' k, c p.2 k * expk k p.1

def SReg (I : Set ℝ) (c : ℝ → Mode → ℂ) : Prop :=
  ∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ k : Mode, weight q k * ‖c t k‖ ≤ C

def SDiffI (I : Set ℝ) : ℕ → (ℝ → Mode → ℂ) → Prop
  | 0, c => SReg I c ∧ ∀ k, ContinuousOn (fun t => c t k) I
  | n + 1, c => SReg I c ∧ ∃ c' : ℝ → Mode → ℂ, (∀ k, ∀ t ∈ I, HasDerivAt (fun s => c s k) (c' t k) t) ∧ SDiffI I n c'

lemma sdiff_sreg (I : Set ℝ) (n : ℕ) (c : ℝ → Mode → ℂ) (h : SDiffI I n c) : SReg I c := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

lemma sdiff_mono (I : Set ℝ) : ∀ (n : ℕ) (c : ℝ → Mode → ℂ), SDiffI I (n + 1) c → SDiffI I n c := by
  intro n
  induction n with
  | zero =>
    intro c h
    obtain ⟨h1, c', hd, _⟩ := h
    exact ⟨h1, fun k t ht => (hd k t ht).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro c h
    obtain ⟨h1, c', hd, h'⟩ := h
    exact ⟨h1, c', hd, ih c' h'⟩

lemma wneg_mul (q : ℝ) (k : Mode) : weight (-q) k * weight q k = 1 := by
  rw [E35P2W.weight_add, neg_add_cancel, weight_zero]

lemma sreg_bound (I : Set ℝ) (c : ℝ → Mode → ℂ) (hc : SReg I c) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ k : Mode, ‖c t k‖ ≤ C * weight (-q) k := by
  obtain ⟨C, hC0, hC⟩ := hc q
  refine ⟨C, hC0, fun t ht k => ?_⟩
  have h1 := hC t ht k
  have h2 := wneg_mul q k
  have h3 := weight_nn (-q) k
  calc ‖c t k‖ = weight (-q) k * (weight q k * ‖c t k‖) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ weight (-q) k * C := mul_le_mul_of_nonneg_left h1 h3
    _ = C * weight (-q) k := mul_comm _ _

lemma summable_term (I : Set ℝ) (c : ℝ → Mode → ℂ) (hc : SReg I c) (t : ℝ) (ht : t ∈ I) (x : Ex) :
    Summable (fun k => ‖c t k * expk k x‖) := by
  obtain ⟨C, _, hC⟩ := sreg_bound I c hc 4
  have hs := (E35P3N.summable_weight_neg 4 (by norm_num)).mul_left C
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hs
  rw [norm_mul, norm_expk, mul_one]
  exact hC t ht k

lemma sreg_mult (I : Set ℝ) (c : ℝ → Mode → ℂ) (hc : SReg I c) (A : Mode → ℂ) (C d : ℝ) (hC : 0 ≤ C)
    (hA : ∀ k, ‖A k‖ ≤ C * weight d k) : SReg I (fun t k => A k * c t k) := by
  intro q
  obtain ⟨C', hC', h'⟩ := hc (q + d)
  refine ⟨C * C', by positivity, fun t ht k => ?_⟩
  have hw := weight_nn q k
  calc weight q k * ‖A k * c t k‖ = weight q k * (‖A k‖ * ‖c t k‖) := by rw [norm_mul]
    _ ≤ weight q k * ((C * weight d k) * ‖c t k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)) hw
    _ = C * (weight (q + d) k * ‖c t k‖) := by rw [← E35P2W.weight_add]; ring
    _ ≤ C * C' := mul_le_mul_of_nonneg_left (h' t ht k) hC

lemma sdiff_mult (I : Set ℝ) (A : Mode → ℂ) (C d : ℝ) (hC : 0 ≤ C) (hA : ∀ k, ‖A k‖ ≤ C * weight d k) :
    ∀ (n : ℕ) (c : ℝ → Mode → ℂ), SDiffI I n c → SDiffI I n (fun t k => A k * c t k) := by
  intro n
  induction n with
  | zero =>
    intro c h
    exact ⟨sreg_mult I c h.1 A C d hC hA, fun k => continuousOn_const.mul (h.2 k)⟩
  | succ n ih =>
    intro c h
    obtain ⟨h1, c', hd, h'⟩ := h
    exact ⟨sreg_mult I c h1 A C d hC hA, fun t k => A k * c' t k, fun k t ht => (hd k t ht).const_mul (A k), ih c' h'⟩

lemma sreg_add (I : Set ℝ) (c d : ℝ → Mode → ℂ) (hc : SReg I c) (hd : SReg I d) : SReg I (fun t k => c t k + d t k) := by
  intro q
  obtain ⟨C1, hC1, h1⟩ := hc q
  obtain ⟨C2, hC2, h2⟩ := hd q
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun t ht k => ?_⟩
  have hw := weight_nn q k
  calc weight q k * ‖c t k + d t k‖ ≤ weight q k * (‖c t k‖ + ‖d t k‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = weight q k * ‖c t k‖ + weight q k * ‖d t k‖ := mul_add _ _ _
    _ ≤ C1 + C2 := add_le_add (h1 t ht k) (h2 t ht k)

lemma sdiff_add (I : Set ℝ) : ∀ (n : ℕ) (c d : ℝ → Mode → ℂ), SDiffI I n c → SDiffI I n d →
    SDiffI I n (fun t k => c t k + d t k) := by
  intro n
  induction n with
  | zero =>
    intro c d hc hd
    exact ⟨sreg_add I c d hc.1 hd.1, fun k => (hc.2 k).add (hd.2 k)⟩
  | succ n ih =>
    intro c d hc hd
    obtain ⟨h1, c', hdc, h'⟩ := hc
    obtain ⟨g1, d', hdd, g'⟩ := hd
    exact ⟨sreg_add I c d h1 g1, fun t k => c' t k + d' t k, fun k t ht => (hdc k t ht).add (hdd k t ht), ih c' d' h' g'⟩

def sndC : Ex × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ Ex ℝ)

def projC (i : Fin 3) : Ex × ℝ →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).comp (ContinuousLinearMap.fst ℝ Ex ℝ)

def Lk (k : Mode) : Ex × ℝ →L[ℝ] ℂ := (2 * π * Complex.I : ℂ) • ∑ i, (k i : ℂ) • projC i

lemma Lk_apply (k : Mode) (y : Ex × ℝ) : Lk k y = 2 * π * Complex.I * ∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ) := by
  simp [Lk, projC, ContinuousLinearMap.sum_apply]

def dterm (cv cd : ℂ) (k : Mode) (x : Ex) : Ex × ℝ →L[ℝ] ℂ := cv • (expk k x • Lk k) + expk k x • (cd • sndC)

lemma dterm_apply (cv cd : ℂ) (k : Mode) (x : Ex) (y : Ex × ℝ) :
    dterm cv cd k x y = cv * (expk k x * Lk k y) + expk k x * (cd * ((y.2 : ℝ) : ℂ)) := by
  simp [dterm, sndC]

lemma term_hasFDerivAt (c c' : ℝ → Mode → ℂ) (k : Mode) (t0 : ℝ)
    (hd : HasDerivAt (fun s => c s k) (c' t0 k) t0) (x : Ex) :
    HasFDerivAt (fun p : Ex × ℝ => c p.2 k * expk k p.1) (dterm (c t0 k) (c' t0 k) k x) (x, t0) := by
  have h1 : HasFDerivAt (fun p : Ex × ℝ => c p.2 k) ((c' t0 k) • sndC) (x, t0) := by
    have := hd.hasFDerivAt.comp (x, t0) (hasFDerivAt_snd (𝕜 := ℝ) (E := Ex) (F := ℝ) (p := (x, t0)))
    refine this.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp [sndC, mul_comm, Complex.real_smul]
  have h2 : HasFDerivAt (fun p : Ex × ℝ => expk k p.1) (expk k x • Lk k) (x, t0) := by
    have e : (fun p : Ex × ℝ => expk k p.1) = fun p => Complex.exp (Lk k p) := by
      funext p
      rw [Lk_apply]
      rfl
    have h3 := (Lk k).hasFDerivAt (x := (x, t0)) |>.cexp
    have e2 : Complex.exp (Lk k (x, t0)) = expk k x := by
      rw [Lk_apply]
      rfl
    rw [e2] at h3
    rw [e]
    exact h3
  exact h1.mul h2

lemma abs_le_weight_one (k : Mode) (i : Fin 3) : |((k i : ℤ) : ℝ)| ≤ weight 1 k := by
  have h1 : weight 1 k * weight 1 k = 1 + modeSq k := by
    rw [E35P2W.weight_add, show (1 : ℝ) + 1 = 2 by norm_num, E35P2W.weight_two]
  have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k := by
    unfold modeSq
    exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := weight_nn 1 k
  apply abs_le_of_sq_le_sq _ h3
  nlinarith

lemma Lk_norm (k : Mode) (y : Ex × ℝ) : ‖Lk k y‖ ≤ 6 * π * weight 1 k * ‖y‖ := by
  rw [Lk_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
  have hw := weight_nn 1 k
  have hy : ∀ i : Fin 3, ‖((k i : ℂ)) * ((y.1 i : ℝ) : ℂ)‖ ≤ weight 1 k * ‖y‖ := by
    intro i
    rw [norm_mul]
    have e1 : ‖((k i : ℤ) : ℂ)‖ = |((k i : ℤ) : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have e2 : ‖((y.1 i : ℝ) : ℂ)‖ ≤ ‖y‖ := by
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le y.1 i).trans (norm_fst_le y)
    rw [e1]
    exact mul_le_mul (abs_le_weight_one k i) e2 (norm_nonneg _) hw
  have hsum : ‖∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ)‖ ≤ 3 * (weight 1 k * ‖y‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(k i : ℂ) * ((y.1 i : ℝ) : ℂ)‖ ≤ ∑ _i : Fin 3, weight 1 k * ‖y‖ := Finset.sum_le_sum (fun i _ => hy i)
      _ = 3 * (weight 1 k * ‖y‖) := by simp
  have hpi := Real.pi_pos
  calc 2 * π * 1 * ‖∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ)‖ ≤ 2 * π * 1 * (3 * (weight 1 k * ‖y‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 6 * π * weight 1 k * ‖y‖ := by ring

lemma dterm_norm_le (cv cd : ℂ) (k : Mode) (x : Ex) : ‖dterm cv cd k x‖ ≤ ‖cv‖ * (6 * π * weight 1 k) + ‖cd‖ := by
  have hw := weight_nn 1 k
  have hpi := Real.pi_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [dterm_apply]
  have hy2 : ‖((y.2 : ℝ) : ℂ)‖ ≤ ‖y‖ := by rw [Complex.norm_real]; exact norm_snd_le y
  calc ‖cv * (expk k x * Lk k y) + expk k x * (cd * ((y.2 : ℝ) : ℂ))‖
      ≤ ‖cv * (expk k x * Lk k y)‖ + ‖expk k x * (cd * ((y.2 : ℝ) : ℂ))‖ := norm_add_le _ _
    _ = ‖cv‖ * ‖Lk k y‖ + ‖cd‖ * ‖((y.2 : ℝ) : ℂ)‖ := by
        simp only [norm_mul, norm_expk, one_mul]
    _ ≤ ‖cv‖ * (6 * π * weight 1 k * ‖y‖) + ‖cd‖ * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (Lk_norm k y) (norm_nonneg _)) (mul_le_mul_of_nonneg_left hy2 (norm_nonneg _))
    _ = (‖cv‖ * (6 * π * weight 1 k) + ‖cd‖) * ‖y‖ := by ring

def ctil (y : Ex × ℝ) (c c' : ℝ → Mode → ℂ) : ℝ → Mode → ℂ :=
  fun t k => (2 * π * Complex.I * ∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ)) * c t k + ((y.2 : ℝ) : ℂ) * c' t k

lemma ctil_sdiff (I : Set ℝ) (n : ℕ) (y : Ex × ℝ) (c c' : ℝ → Mode → ℂ) (hc : SDiffI I n c) (hc' : SDiffI I n c') :
    SDiffI I n (ctil y c c') := by
  have hA : ∀ k : Mode, ‖(2 * π * Complex.I * ∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ))‖ ≤ (6 * π * ‖y‖) * weight 1 k := by
    intro k
    have := Lk_norm k y
    rw [Lk_apply] at this
    nlinarith [this]
  have h1 := sdiff_mult I (fun k => 2 * π * Complex.I * ∑ i, (k i : ℂ) * ((y.1 i : ℝ) : ℂ)) (6 * π * ‖y‖) 1
    (by positivity) hA n c hc
  have hB : ∀ k : Mode, ‖(((y.2 : ℝ) : ℂ))‖ ≤ ‖y‖ * weight 0 k := by
    intro k
    rw [weight_zero, mul_one, Complex.norm_real]
    exact norm_snd_le y
  have h2 := sdiff_mult I (fun _ => ((y.2 : ℝ) : ℂ)) ‖y‖ 0 (norm_nonneg _) hB n c' hc'
  exact sdiff_add I n _ _ h1 h2

lemma tsum_apply_clm {ι : Type*} (f : ι → (Ex × ℝ →L[ℝ] ℂ)) (hf : Summable f) (y : Ex × ℝ) :
    (∑' i, f i) y = ∑' i, f i y := by
  have := ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ ℂ y) hf
  simpa using this

theorem fser_hasFDerivAt (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (c c' : ℝ → Mode → ℂ)
    (hc : SReg I c) (hc' : SReg I c') (hder : ∀ k, ∀ t ∈ I, HasDerivAt (fun s => c s k) (c' t k) t)
    (p : Ex × ℝ) (hp : p.2 ∈ I) :
    ∃ L : Ex × ℝ →L[ℝ] ℂ, HasFDerivAt (fser c) L p ∧ ∀ y, L y = fser (ctil y c c') p := by
  obtain ⟨C5, hC5, h5⟩ := sreg_bound I c hc 5
  obtain ⟨C4, hC4, h4⟩ := sreg_bound I c hc 4
  obtain ⟨D4, hD4, hd4⟩ := sreg_bound I c' hc' 4
  have hsw := E35P3N.summable_weight_neg 4 (by norm_num)
  set u : Mode → ℝ := fun k => (6 * π * C5 + D4) * weight (-4) k with hu
  have hus : Summable u := hsw.mul_left _
  have hpi := Real.pi_pos
  have hs : IsOpen ((univ : Set Ex) ×ˢ I) := isOpen_univ.prod hI
  have hsc : IsPreconnected ((univ : Set Ex) ×ˢ I) := isPreconnected_univ.prod hIc
  have hpS : p ∈ (univ : Set Ex) ×ˢ I := ⟨mem_univ _, hp⟩
  have hF : ∀ (k : Mode) (q : Ex × ℝ), q ∈ (univ : Set Ex) ×ˢ I →
      HasFDerivAt (fun r : Ex × ℝ => c r.2 k * expk k r.1) (dterm (c q.2 k) (c' q.2 k) k q.1) q := by
    intro k q hq
    have := term_hasFDerivAt c c' k q.2 (hder k q.2 hq.2) q.1
    simpa using this
  have hbound : ∀ (k : Mode) (q : Ex × ℝ), q ∈ (univ : Set Ex) ×ˢ I → ‖dterm (c q.2 k) (c' q.2 k) k q.1‖ ≤ u k := by
    intro k q hq
    refine (dterm_norm_le _ _ k q.1).trans ?_
    have e1 := h5 q.2 hq.2 k
    have e2 := hd4 q.2 hq.2 k
    have hw1 : weight 1 k = weight (-4) k * weight 5 k := by
      rw [E35P2W.weight_add]; norm_num
    have hwn := weight_nn (-4) k
    have hw5 := weight_nn 5 k
    have e3 : ‖c q.2 k‖ * weight 1 k ≤ C5 * weight (-4) k := by
      rw [hw1]
      calc ‖c q.2 k‖ * (weight (-4) k * weight 5 k) = weight (-4) k * (‖c q.2 k‖ * weight 5 k) := by ring
        _ ≤ weight (-4) k * C5 := by
            apply mul_le_mul_of_nonneg_left _ hwn
            have := h5 q.2 hq.2 k
            have h6 : ‖c q.2 k‖ ≤ C5 * weight (-5) k := this
            have h7 := wneg_mul 5 k
            calc ‖c q.2 k‖ * weight 5 k ≤ (C5 * weight (-5) k) * weight 5 k := mul_le_mul_of_nonneg_right h6 hw5
              _ = C5 := by rw [mul_assoc, h7, mul_one]
        _ = C5 * weight (-4) k := mul_comm _ _
    calc ‖c q.2 k‖ * (6 * π * weight 1 k) + ‖c' q.2 k‖ = 6 * π * (‖c q.2 k‖ * weight 1 k) + ‖c' q.2 k‖ := by ring
      _ ≤ 6 * π * (C5 * weight (-4) k) + D4 * weight (-4) k := by
          apply add_le_add (mul_le_mul_of_nonneg_left e3 (by positivity)) e2
      _ = u k := by simp only [hu]; ring
  have hsum0 : Summable (fun k : Mode => c p.2 k * expk k p.1) := (summable_term I c hc p.2 hp p.1).of_norm
  have hfd := hasFDerivAt_tsum_of_isPreconnected (f := fun (k : Mode) (r : Ex × ℝ) => c r.2 k * expk k r.1)
    (f' := fun (k : Mode) (r : Ex × ℝ) => dterm (c r.2 k) (c' r.2 k) k r.1) hus hs hsc hF hbound hpS hsum0 hpS
  have hsumL : Summable (fun k : Mode => dterm (c p.2 k) (c' p.2 k) k p.1) :=
    Summable.of_norm_bounded hus (fun k => hbound k p hpS)
  refine ⟨∑' k, dterm (c p.2 k) (c' p.2 k) k p.1, hfd, fun y => ?_⟩
  rw [tsum_apply_clm _ hsumL]
  unfold fser
  refine tsum_congr (fun k => ?_)
  rw [dterm_apply, Lk_apply]
  simp only [ctil]
  ring

theorem fser_contDiffOn (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) :
    ∀ (n : ℕ) (c : ℝ → Mode → ℂ), SDiffI I n c → ContDiffOn ℝ (n : WithTop ℕ∞) (fser c) ((univ : Set Ex) ×ˢ I) := by
  intro n
  induction n with
  | zero =>
    intro c hc
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨C, _, hC⟩ := sreg_bound I c hc.1 4
    have hs := (E35P3N.summable_weight_neg 4 (by norm_num)).mul_left C
    refine continuousOn_tsum (u := fun k => C * weight (-4) k) (fun k => ?_) hs (fun k q hq => ?_)
    · have h1 : ContinuousOn (fun q : Ex × ℝ => c q.2 k) ((univ : Set Ex) ×ˢ I) :=
        (hc.2 k).comp continuousOn_snd (fun q hq => hq.2)
      have h2 : ContinuousOn (fun q : Ex × ℝ => expk k q.1) ((univ : Set Ex) ×ˢ I) :=
        (continuous_expk k).comp_continuousOn continuousOn_fst
      exact h1.mul h2
    · rw [norm_mul, norm_expk, mul_one]
      exact hC q.2 hq.2 k
  | succ n ih =>
    intro c hc
    obtain ⟨hreg, c', hder, hc'⟩ := hc
    have hcn : SDiffI I n c := sdiff_mono I n c ⟨hreg, c', hder, hc'⟩
    have hs : IsOpen ((univ : Set Ex) ×ˢ I) := isOpen_univ.prod hI
    have hreg' : SReg I c' := sdiff_sreg I n c' hc'
    have hex : ∀ p ∈ (univ : Set Ex) ×ˢ I, ∃ L : Ex × ℝ →L[ℝ] ℂ, HasFDerivAt (fser c) L p ∧ ∀ y, L y = fser (ctil y c c') p :=
      fun p hp => fser_hasFDerivAt I hI hIc c c' hreg hreg' hder p hp.2
    have hfd : ∀ p ∈ (univ : Set Ex) ×ˢ I, ∀ y, fderiv ℝ (fser c) p y = fser (ctil y c c') p := by
      intro p hp y
      obtain ⟨L, hL, hLy⟩ := hex p hp
      rw [hL.fderiv]
      exact hLy y
    have key : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (fser c) ((univ : Set Ex) ×ˢ I) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun p hp => ?_, fun h => absurd h (by simp), ?_⟩
      · obtain ⟨L, hL, _⟩ := hex p hp
        exact hL.differentiableAt.differentiableWithinAt
      · rw [contDiffOn_clm_apply]
        intro y
        exact (ih (ctil y c c') (ctil_sdiff I n y c c' hcn hc')).congr (fun p hp => hfd p hp y)
    exact_mod_cast key

#print axioms fser_hasFDerivAt
#print axioms fser_contDiffOn

end

end E35P4B
