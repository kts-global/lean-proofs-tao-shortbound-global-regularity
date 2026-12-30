import E37P33_Planar_v2
import E37P30_Wiener_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic (dF sco)
open Jacobs.Geometry.Dissipation (Data)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Duration

open Jacobs.Geometry.Discrim

variable {s ν T : ℝ} {u₀ : Field} {u : ℝ → Field} {V w : Mode → ℂ} {S R : Finset Mode}

def tw (p : Mode → ℂ) (f : Field) : Field := fun k a => p k * f k a

structure Character (p : Mode → ℂ) : Prop where
  mul : ∀ j k, p j * p (k - j) = p k
  unit : ∀ k, ‖p k‖ = 1

lemma nonlin_tw {p : Mode → ℂ} (hp : Character p) (f : Field) : nonlin (tw p f) = tw p (nonlin f) := by
  funext k a
  have e : ∀ j : Mode, (∑ i, tw p f j i * (((k - j) i : ℤ) : ℂ)) * tw p f (k - j) a
      = p k * ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a) := fun j => by
    rw [← hp.mul j k]
    simp only [tw, Fin.sum_univ_three]; ring
  show 2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, tw p f j i * (((k - j) i : ℤ) : ℂ)) * tw p f (k - j) a
    = p k * (2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a)
  rw [tsum_congr e, tsum_mul_left]
  ring

lemma leray_tw (p : Mode → ℂ) (g : Field) : lerayField (tw p g) = tw p (lerayField g) := by
  funext k a
  show leray k (fun b => p k * g k b) a = p k * leray k (g k) a
  unfold leray
  by_cases hk : k = 0
  · simp [hk]
  · have e : ∑ i, ((k i : ℤ) : ℂ) * (p k * g k i) = p k * ∑ i, ((k i : ℤ) : ℂ) * g k i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hk, if_false]
    rw [e]; ring

lemma mild_tw {p : Mode → ℂ} (hp : Character p) (hu : MildSolution s ν T u₀ u) :
    MildSolution s ν T (tw p u₀) (fun t => tw p (u t)) := by
  refine ⟨by simp only [hu.initial], fun t ht a => ?_, fun t ht ε hε => ?_, fun t ht k => ?_⟩
  · have h := hu.inHs t ht a
    unfold InHsS at h ⊢
    refine h.congr fun k => ?_
    simp only [tw, norm_mul, hp.unit, one_mul]
  · obtain ⟨δ, hδ, h⟩ := hu.continuous t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have e : hsNormSq s (tw p (u t') - tw p (u t)) = hsNormSq s (u t' - u t) := by
      unfold hsNormSq hsNormSqS
      simp only [tw, Pi.sub_apply, ← mul_sub, norm_mul, hp.unit, one_mul]
    rw [e]; exact h t' ht' hd
  · have d := hu.duhamel t ht k
    have e : (fun τ : ℝ => (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (tw p (u τ))) k a : Vec))
        = fun τ => p k • (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (u τ)) k a : Vec) := by
      funext τ a
      rw [nonlin_tw hp, leray_tw]
      simp only [tw, Pi.smul_apply, smul_eq_mul]; ring
    show tw p (u t) k = (fun a => (heatMult ν t k : ℂ) * tw p u₀ k a)
      - ∫ τ in (0:ℝ)..t, (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (tw p (u τ))) k a : Vec)
    rw [e, intervalIntegral.integral_smul]
    funext a
    have da := congrFun d a
    simp only [Pi.sub_apply] at da
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tw, da]
    ring

lemma sol_planar (hs : 3 / 2 < s) (hν : 0 < ν) (hu : MildSolution s ν T u₀ u) (h0 : Planar u₀) :
    ∀ t ∈ Icc (0:ℝ) T, Planar (u t) := by
  intro t ht k hk
  have hm : (((k 2 : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hk
  set p : Mode → ℂ := fun j => Complex.exp (((π * ((j 2 : ℤ) : ℝ) / ((k 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) with hp
  have ch : Character p := by
    refine ⟨fun j l => ?_, fun j => Complex.norm_exp_ofReal_mul_I _⟩
    simp only [hp]
    rw [← Complex.exp_add]
    congr 1
    have : ((l - j) 2 : ℤ) = l 2 - j 2 := rfl
    rw [this]; push_cast; ring
  have pk : p k = -1 := by
    simp only [hp]
    rw [mul_div_assoc, div_self hm, mul_one]
    exact Complex.exp_pi_mul_I
  have same : tw p u₀ = u₀ := by
    funext j a
    by_cases hj : j 2 = 0
    · simp [tw, hp, hj]
    · simp [tw, h0 j hj]
  have m := mild_tw ch hu
  rw [same] at m
  have q := OpenObligations.Torus.Restart.K5_uniqueness s ν T hs hν u₀ u _ hu m t ht
  funext a
  have qa := congrFun (congrFun q k) a
  simp only [tw, pk, neg_one_mul] at qa
  exact self_eq_neg.mp qa

def pj (f : Field) : Field := fun k a => if a = 2 then 0 else f k a

def pjL : Vec →L[ℂ] Vec :=
  ContinuousLinearMap.pi fun a => if a = 2 then 0 else ContinuousLinearMap.proj a

lemma pjL_apply (v : Vec) (a : Fin 3) : pjL v a = if a = 2 then 0 else v a := by
  unfold pjL
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

lemma nonlin_planar {f : Field} (pl : Planar f) : Planar (nonlin f) := fun k hk => by
  funext a
  have z : ∀ j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a = 0 := fun j => by
    by_cases hj : j 2 = 0
    · have : (k - j) 2 ≠ 0 := by rw [Pi.sub_apply, hj, sub_zero]; exact hk
      rw [pl _ this]; simp
    · rw [pl j hj]; simp
  show 2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a = 0
  rw [tsum_congr z, tsum_zero, mul_zero]

lemma nonlin_pj {f : Field} (pl : Planar f) : nonlin (pj f) = pj (nonlin f) := by
  funext k a
  by_cases ha : a = 2
  · have z : ∀ j : Mode, (∑ i, pj f j i * (((k - j) i : ℤ) : ℂ)) * pj f (k - j) a = 0 := fun j => by
      have : pj f (k - j) a = 0 := by simp [pj, ha]
      rw [this, mul_zero]
    show 2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, pj f j i * (((k - j) i : ℤ) : ℂ)) * pj f (k - j) a
      = pj (nonlin f) k a
    rw [tsum_congr z, tsum_zero, mul_zero]
    simp [pj, ha]
  · have z : ∀ j : Mode, (∑ i, pj f j i * (((k - j) i : ℤ) : ℂ)) * pj f (k - j) a
        = (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a := fun j => by
      have e1 : pj f (k - j) a = f (k - j) a := by simp [pj, ha]
      rw [e1]
      have d : ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) - ∑ i, pj f j i * (((k - j) i : ℤ) : ℂ))
          = f j 2 * (((k - j) 2 : ℤ) : ℂ) := by
        simp [pj, Fin.sum_univ_three]
      have z2 : f j 2 * (((k - j) 2 : ℤ) : ℂ) * f (k - j) a = 0 := by
        by_cases h2 : (k - j) 2 = 0
        · rw [h2]; simp
        · rw [pl _ h2]; simp
      linear_combination (-(f (k - j) a)) * d - z2
    have r : pj (nonlin f) k a = nonlin f k a := by simp [pj, ha]
    rw [r]
    show 2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, pj f j i * (((k - j) i : ℤ) : ℂ)) * pj f (k - j) a
      = 2 * (π:ℂ) * Complex.I * ∑' j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a
    rw [tsum_congr z]

lemma leray_pj {g : Field} (pl : Planar g) : lerayField (pj g) = pj (lerayField g) := by
  funext k a
  show leray k (pj g k) a = if a = 2 then 0 else leray k (g k) a
  unfold leray
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, if_false]
    by_cases h2 : k 2 = 0
    · have e : ∑ i, ((k i : ℤ) : ℂ) * pj g k i = ∑ i, ((k i : ℤ) : ℂ) * g k i := by
        simp [pj, Fin.sum_univ_three, h2]
      rw [e]
      by_cases ha : a = 2
      · rw [ha]; simp [pj, h2]
      · simp [pj, ha]
    · have z : g k = 0 := pl k h2
      have z' : pj g k = 0 := by funext b; simp [pj, z]
      simp [z, z']

lemma hs_mono {f g : Field} (h : ∀ k a, ‖g k a‖ ≤ ‖f k a‖) (hf : InHs s f) :
    InHs s g ∧ hsNormSq s g ≤ hsNormSq s f := by
  have le : ∀ a k, weight s k ^ 2 * ‖g k a‖ ^ 2 ≤ weight s k ^ 2 * ‖f k a‖ ^ 2 := fun a k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h k a) 2) (sq_nonneg _)
  have sg : ∀ a, Summable fun k => weight s k ^ 2 * ‖g k a‖ ^ 2 := fun a =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le a) (hf a)
  refine ⟨sg, ?_⟩
  unfold hsNormSq hsNormSqS
  exact Finset.sum_le_sum fun a _ => (sg a).tsum_le_tsum (le a) (hf a)

lemma hs_sub {f g : Field} (hf : InHs s f) (hg : InHs s g) : InHs s (f - g) := fun a => by
  have sf : Summable fun k => weight s k ^ 2 * ‖f k a‖ ^ 2 := hf a
  have sg : Summable fun k => weight s k ^ 2 * ‖g k a‖ ^ 2 := hg a
  show Summable fun k => weight s k ^ 2 * ‖(f - g) k a‖ ^ 2
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_)
    ((sf.add sg).mul_left 2)
  have t : ‖(f - g) k a‖ ≤ ‖f k a‖ + ‖g k a‖ := norm_sub_le _ _
  have q : ‖(f - g) k a‖ ^ 2 ≤ 2 * (‖f k a‖ ^ 2 + ‖g k a‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖f k a‖ - ‖g k a‖)]
  nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg (weight s k))]

lemma mild_pj (hs : 1 ≤ s) (hu : MildSolution s ν T u₀ u) (pl : ∀ t ∈ Icc (0:ℝ) T, Planar (u t)) :
    MildSolution s ν T (pj u₀) (fun t => pj (u t)) := by
  have small : ∀ (f : Field) (k : Mode) (a : Fin 3), ‖pj f k a‖ ≤ ‖f k a‖ := fun f k a => by
    unfold pj; split_ifs <;> simp
  refine ⟨by simp only [hu.initial], fun t ht => (hs_mono (small _) (hu.inHs t ht)).1,
    fun t ht ε hε => ?_, fun t ht k => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hu.continuous t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hd => lt_of_le_of_lt ?_ (h t' ht' hd)⟩
    have e : pj (u t') - pj (u t) = pj (u t' - u t) := by
      funext k a; simp only [pj, Pi.sub_apply]; split_ifs <;> simp
    rw [e]
    exact (hs_mono (small _) (hs_sub (hu.inHs t' ht') (hu.inHs t ht))).2
  · have d := hu.duhamel t ht k
    have int := OpenObligations.Torus.Fidelity.mild_duhamel_integrable s ν T hs u₀ u hu t ht k
    have e : (∫ τ in (0:ℝ)..t, (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (pj (u τ))) k a : Vec))
        = ∫ τ in (0:ℝ)..t, pjL (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (u τ)) k a : Vec) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht.1] at hτ
      have pτ := pl τ ⟨hτ.1, hτ.2.trans ht.2⟩
      funext a
      rw [nonlin_pj pτ, leray_pj (nonlin_planar pτ), pjL_apply]
      simp only [pj]
      split_ifs <;> simp
    show pj (u t) k = (fun a => (heatMult ν t k : ℂ) * pj u₀ k a)
      - ∫ τ in (0:ℝ)..t, (fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (pj (u τ))) k a : Vec)
    rw [e, pjL.intervalIntegral_comp_comm int]
    funext a
    have da := congrFun d a
    simp only [Pi.sub_apply] at da
    simp only [Pi.sub_apply, pjL_apply, pj]
    split_ifs
    · simp
    · exact da

def hV (ν : ℝ) (V : Mode → ℂ) (t : ℝ) : Mode → ℂ := fun k => (heatMult ν t k : ℂ) * V k

lemma Shear.heat (h : Shear S R V w) (ν t : ℝ) : Shear S ∅ (hV ν V t) 0 where
  Voff k hk := by simp [hV, h.Voff k hk]
  woff _ _ := rfl
  Vline := h.Vline
  wplane _ hk := absurd hk (Finset.notMem_empty _)
  Sneg := h.Sneg
  Vreal k := by
    have e : waveSq (-k) = waveSq k := by
      unfold waveSq modeSq
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp
    simp only [hV, heatMult, e, h.Vreal, star_mul', Complex.star_def, Complex.conj_ofReal]
  wreal k := by simp
  Vmean := by simp [hV, h.Vmean]
  wmean := rfl

lemma Lop_zero_w (S : Finset Mode) (V : Mode → ℂ) : Lop S V 0 = 0 := by
  funext k; simp [Lop]

lemma shearD_zero : shearD 0 0 = 0 := by
  funext k a; simp [shearD]

lemma heat_shear_mild (h : Shear S R V w) (hν : 0 < ν) :
    MildSolution 2 ν T (shearD V 0) (fun t => shearD (hV ν V t) 0) := by
  have off : ∀ t, ∀ k ∉ S, shearD (hV ν V t) 0 k = 0 := fun t k hk => by
    funext a; simp [shearD, hV, h.Voff k hk]
  refine ⟨?_, fun t _ => (h.heat ν t).rapid.inHs 2, fun t ht ε hε => ?_, fun t ht k => ?_⟩
  · funext k a
    simp [shearD, hV, heatMult]
  · set F : ℝ → ℝ := fun t' => ∑ i : Fin 3, ∑ k ∈ S, weight 2 k ^ 2
      * ‖shearD (hV ν V t') 0 k i - shearD (hV ν V t) 0 k i‖ ^ 2 with hF
    have eF : ∀ t', hsNormSq 2 (shearD (hV ν V t') 0 - shearD (hV ν V t) 0) = F t' := fun t' => by
      unfold hsNormSq hsNormSqS
      refine Finset.sum_congr rfl fun i _ => ?_
      refine tsum_eq_sum fun k hk => ?_
      simp [off t' k hk, off t k hk]
    have cont : Continuous F := by
      have c : ∀ (k : Mode) (i : Fin 3), Continuous fun t' => shearD (hV ν V t') 0 k i := fun k i => by
        unfold shearD hV heatMult
        split_ifs <;> fun_prop
      refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ => ?_
      exact continuous_const.mul (((c k i).sub continuous_const).norm.pow 2)
    have F0 : F t = 0 := by simp [hF]
    obtain ⟨δ, hδ, q⟩ := Metric.continuous_iff.mp cont t ε hε
    refine ⟨δ, hδ, fun t' _ hd => ?_⟩
    have := q t' (by rwa [Real.dist_eq])
    rw [F0, Real.dist_eq, sub_zero] at this
    rw [eF]; exact lt_of_le_of_lt (le_abs_self _) this
  · have z : ∀ τ, lerayField (nonlin (shearD (hV ν V τ) 0)) = 0 := fun τ => by
      rw [PNL_shear (h.heat ν τ), Lop_zero_w, shearD_zero]
    have zi : (fun τ : ℝ => (fun a => (heatMult ν (t - τ) k : ℂ)
        * lerayField (nonlin (shearD (hV ν V τ) 0)) k a : Vec)) = fun _ => 0 := by
      funext τ a; rw [z]; simp
    show shearD (hV ν V t) 0 k = (fun a => (heatMult ν t k : ℂ) * shearD V 0 k a)
      - ∫ τ in (0:ℝ)..t, (fun a => (heatMult ν (t - τ) k : ℂ)
          * lerayField (nonlin (shearD (hV ν V τ) 0)) k a : Vec)
    rw [zi, intervalIntegral.integral_zero, sub_zero]
    funext a
    simp only [shearD, hV, Pi.zero_apply]
    split_ifs <;> simp

def shearA (S : Finset Mode) (V : Mode → ℂ) : ℝ := π * ∑ k ∈ S, |((k 0 : ℤ) : ℝ)| * ‖V k‖

lemma shearA_nn (S : Finset Mode) (V : Mode → ℂ) : 0 ≤ shearA S V :=
  mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))

lemma along (h : Shear S R V w) (hν : 0 < ν) (hu : MildSolution 2 ν T (shearD V w) u) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    Planar (u t) ∧ (∀ k, u t k 0 = 0) ∧ (∀ k, u t k 1 = hV ν V t k) := by
  have pl := sol_planar (by norm_num : (3:ℝ) / 2 < 2) hν hu h.planar
  have m := mild_pj (by norm_num) hu pl
  have e : pj (shearD V w) = shearD V 0 := by
    funext k a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl <;> simp [pj, shearD]
  rw [e] at m
  have q := OpenObligations.Torus.Restart.K5_uniqueness 2 ν T (by norm_num) hν _ _ _ m
    (heat_shear_mild h hν) t ht
  refine ⟨pl t ht, fun k => ?_, fun k => ?_⟩
  · have a := congrFun (congrFun q k) 0
    simpa [pj, shearD] using a
  · have a := congrFun (congrFun q k) 1
    simpa [pj, shearD] using a

lemma sup_strain (h : Shear S R V w) (hν : 0 < ν) {f : Field} {t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ k, f k 0 = 0) (h1 : ∀ k, f k 1 = hV ν V t k) :
    ∑' k, ‖sco f 0 1 k‖ ≤ shearA S V * Real.exp (-(4 * π ^ 2 * ν * t)) := by
  have e : ∀ k, ‖sco f 0 1 k‖ = π * |((k 0 : ℤ) : ℝ)| * (heatMult ν t k * ‖V k‖) := fun k => by
    rw [sco_eq, h0, mul_zero, add_zero, h1]
    unfold hV
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg Real.pi_pos.le]
    rw [Real.norm_of_nonneg (show 0 ≤ heatMult ν t k by unfold heatMult; positivity)]
    ring
  have out : ∀ k ∉ S, ‖sco f 0 1 k‖ = 0 := fun k hk => by rw [e, h.Voff k hk]; simp
  rw [tsum_eq_sum out]
  unfold shearA
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [e]
  by_cases hv : V k = 0
  · rw [hv]; simp
  have hk : k ≠ 0 := fun z => hv (by rw [z]; exact h.Vmean)
  have w4 : 4 * π ^ 2 ≤ waveSq k := by
    have one : (1:ℝ) ≤ modeSq k := by
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
        by_contra c; push_neg at c; exact hk (funext c)
      have a : (1:ℝ) ≤ (((k i : ℤ) : ℝ)) ^ 2 := by
        have : (1:ℤ) ≤ (k i) ^ 2 := by
          have := sq_pos_of_ne_zero hi
          omega
        exact_mod_cast this
      exact a.trans (Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
    unfold waveSq
    nlinarith [sq_nonneg π, Real.pi_pos]
  have hm : heatMult ν t k ≤ Real.exp (-(4 * π ^ 2 * ν * t)) := by
    unfold heatMult
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_left w4 (mul_nonneg hν.le ht)
    nlinarith
  have c : 0 ≤ π * |((k 0 : ℤ) : ℝ)| * ‖V k‖ :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left hm c
  calc π * |((k 0 : ℤ) : ℝ)| * (heatMult ν t k * ‖V k‖)
      = π * |((k 0 : ℤ) : ℝ)| * ‖V k‖ * heatMult ν t k := by ring
    _ ≤ π * |((k 0 : ℤ) : ℝ)| * ‖V k‖ * Real.exp (-(4 * π ^ 2 * ν * t)) := this
    _ = π * (|((k 0 : ℤ) : ℝ)| * ‖V k‖ * Real.exp (-(4 * π ^ 2 * ν * t))) := by ring

theorem shear_grad_bound (h : Shear S R V w) (hν : 0 < ν) (hu : MildSolution 2 ν T (shearD V w) u) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ gradSq (shearD V w) * Real.exp (shearA S V / (2 * π ^ 2 * ν)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set A := shearA S V with hA
  have A0 : 0 ≤ A := shearA_nn S V
  set c : ℝ := A / (2 * π ^ 2 * ν) with hc
  have c0 : 0 ≤ c := div_nonneg A0 (by positivity)
  set E : ℝ → ℝ := fun s => Real.exp (c * (Real.exp (-(4 * π ^ 2 * ν * s)) - 1)) with hE
  have dE : ∀ s, HasDerivAt E (E s * (-(2 * A * Real.exp (-(4 * π ^ 2 * ν * s))))) s := fun s => by
    have d1 := ((hasDerivAt_id' s).const_mul (4 * π ^ 2 * ν)).neg.exp
    have d2 := ((d1.sub_const 1).const_mul c).exp
    refine d2.congr_deriv ?_
    have : c * (4 * π ^ 2 * ν) = 2 * A := by
      have hπ : π ≠ 0 := Real.pi_pos.ne'
      have hn : ν ≠ 0 := hν.ne'
      rw [hc]; field_simp; ring
    simp only [hE, Pi.neg_apply]
    rw [← this]; ring
  have anti : AntitoneOn (fun s => gradSq (u s) * E s) (Icc 0 T) := by
    have int : interior (Icc (0:ℝ) T) = Ioo 0 T := interior_Icc
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => (2 * stretching (u s) - 2 * ν * lapSq (u s)) * E s
        + gradSq (u s) * (E s * (-(2 * A * Real.exp (-(4 * π ^ 2 * ν * s))))))
      (convex_Icc _ _)
      ((grad_cont hν hu h.data).mul (continuous_iff_continuousAt.2 fun s => (dE s).continuousAt).continuousOn)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [int] at hs ⊢
      have d1 := ((Jacobs.Geometry.Moments.balances hν hu h.data (Ioo_subset_Icc_self hs)).2.1).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      exact (d1.mul (dE s)).hasDerivWithinAt
    · rw [int] at hs
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨r, dv, re⟩ := sol_class hν hu h.data hs'
      obtain ⟨pl, h0, h1⟩ := along h hν hu hs'
      have od : OffDiag (u s) := fun i k => by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rw [sco_eq]
        rcases hi with rfl | rfl | rfl
        · rw [h0]; simp
        · rw [h1]
          unfold hV
          by_cases hv : V k = 0
          · rw [hv]; simp
          · rw [(h.Vmode hv).1]; simp
        · by_cases h2 : k 2 = 0
          · rw [h2]; simp
          · rw [pl k h2]; simp
      have st := (le_abs_self _).trans (stretching_le (r.inHs 3) dv re od)
      have su := sup_strain h hν hs'.1 h0 h1
      rw [← hA] at su
      have g0 := gradSq_nn (u s)
      have P := st.trans (mul_le_mul_of_nonneg_right su g0)
      have l0 : 0 ≤ ν * lapSq (u s) := mul_nonneg hν.le (lapSq_nn _)
      have e0 : 0 < E s := Real.exp_pos _
      have key : 2 * stretching (u s) - 2 * ν * lapSq (u s)
          - gradSq (u s) * (2 * A * Real.exp (-(4 * π ^ 2 * ν * s))) ≤ 0 := by nlinarith
      have := mul_nonpos_of_nonpos_of_nonneg key e0.le
      nlinarith
  have m := anti (left_mem_Icc.2 hT) ht ht.1
  simp only [hu.initial] at m
  have E1 : E 0 = 1 := by simp [hE]
  rw [E1, mul_one] at m
  have low : Real.exp (-c) ≤ E t := by
    simp only [hE]
    refine Real.exp_le_exp.2 ?_
    have p := Real.exp_pos (-(4 * π ^ 2 * ν * t))
    nlinarith [mul_nonneg c0 p.le]
  have g0 := gradSq_nn (u t)
  have q := (mul_le_mul_of_nonneg_left low g0).trans m
  have inv : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right q (Real.exp_pos c).le
  rwa [mul_assoc, inv, mul_one] at this

theorem shear_global (h : Shear S R V w) (hν : 0 < ν) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (shearD V w) u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ gradSq (shearD V w) * Real.exp (shearA S V / (2 * π ^ 2 * ν)) := by
  have D := h.data
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    (shearD V w) (D.smooth 2) D.div
  have sol : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (shearD V w) u := by
    intro T hT
    by_cases htop : Tstar = ⊤
    · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
    exfalso
    refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
      (gradSq (shearD V w) * Real.exp (shearA S V / (2 * π ^ 2 * ν))) fun t t0 tlt => ?_
    have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt)
    exact shear_grad_bound h hν hu ⟨t0, le_rfl⟩
  exact ⟨u, sol, fun t ht => shear_grad_bound h hν (sol t ht) ⟨ht, le_rfl⟩⟩

end Jacobs.Geometry.Duration

end
