import OpenObligations.Torus.Core
import OpenObligations.K5.Restart

set_option autoImplicit false

open scoped BigOperators Real
open Set MeasureTheory intervalIntegral OpenObligations.Torus

namespace Jacobs.Geometry.Preserve

noncomputable section

lemma dot_leray (k : Mode) (w : Vec) : ∑ i, (k i : ℂ) * leray k w i = 0 := by
  by_cases h : k = 0
  · subst h; simp
  have hm : (modeSq k : ℂ) = ∑ i, (k i : ℂ) * (k i : ℂ) := by
    unfold modeSq; push_cast; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hm0 : (modeSq k : ℂ) ≠ 0 := by
    have hpos : 0 < modeSq k := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
      unfold modeSq
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
    exact_mod_cast hpos.ne'
  have expand : ∑ i, (k i : ℂ) * leray k w i
      = (∑ i, (k i : ℂ) * w i)
        - (∑ i, (k i : ℂ) * w i) / (modeSq k : ℂ) * ∑ i, (k i : ℂ) * (k i : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [leray, if_neg h]
    ring
  rw [expand, ← hm, div_mul_cancel₀ _ hm0, sub_self]

theorem divFree_preserved : ∀ (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field),
    MildSolution s ν T u₀ u → DivFree u₀ → ∀ t ∈ Set.Icc 0 T, DivFree (u t) := by
  intro s ν T u₀ u hu hd t ht k
  let D : Vec →L[ℂ] ℂ := ∑ i : Fin 3, (k i : ℂ) • ContinuousLinearMap.proj (R := ℂ) i
  have hD : ∀ V : Vec, D V = ∑ i, (k i : ℂ) * V i := fun V => by simp [D]
  rw [← hD, hu.duhamel t ht k, map_sub]
  have h1 : D (fun a => (heatMult ν t k : ℂ) * u₀ k a) = 0 := by
    have : D (fun a => (heatMult ν t k : ℂ) * u₀ k a) = (heatMult ν t k : ℂ) * ∑ i, (k i : ℂ) * u₀ k i := by
      rw [hD, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, hd k, mul_zero]
  have h2 : D (∫ τ in (0:ℝ)..t, fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (u τ)) k a) = 0 := by
    set F : ℝ → Vec := fun τ a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (u τ)) k a with hF
    change D (∫ τ in (0:ℝ)..t, F τ) = 0
    have hz : ∀ τ, D (F τ) = 0 := by
      intro τ
      have : D (F τ) = (heatMult ν (t - τ) k : ℂ) * ∑ i, (k i : ℂ) * leray k (nonlin (u τ) k) i := by
        rw [hD, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by simp only [hF, lerayField]; ring)
      rw [this, dot_leray, mul_zero]
    by_cases hi : IntervalIntegrable F volume 0 t
    · rw [← D.intervalIntegral_comp_comm hi]
      simp [hz]
    · rw [intervalIntegral.integral_undef hi, map_zero]
  rw [h1, h2, sub_zero]

def mirror (f : Field) : Field := fun k a => star (f (-k) a)

lemma modeSq_neg' (k : Mode) : modeSq (-k) = modeSq k := by
  unfold modeSq; exact Finset.sum_congr rfl (fun i _ => by simp)

lemma weight_neg' (s : ℝ) (k : Mode) : weight s (-k) = weight s k := by
  unfold weight; rw [modeSq_neg']

lemma heatMult_neg' (ν t : ℝ) (k : Mode) : heatMult ν t (-k) = heatMult ν t k := by
  unfold heatMult waveSq; rw [modeSq_neg']

lemma nonlin_mirror (f : Field) : nonlin (mirror f) = mirror (nonlin f) := by
  funext k a
  have key : ∑' j : Mode, (∑ i, mirror f j i * (((k - j) i : ℤ) : ℂ)) * mirror f (k - j) a
      = -(∑' j : Mode, star ((∑ i, f j i * (((-k - j) i : ℤ) : ℂ)) * f (-k - j) a)) := by
    rw [← (Equiv.neg Mode).tsum_eq (fun j => (∑ i, mirror f j i * (((k - j) i : ℤ) : ℂ)) * mirror f (k - j) a),
      ← tsum_neg]
    refine tsum_congr (fun j => ?_)
    have e1 : -(k - -j) = -k - j := by abel
    have e2 : ∑ i, mirror f (-j) i * (((k - -j) i : ℤ) : ℂ)
        = -(∑ i, star (f j i) * (((-k - j) i : ℤ) : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [mirror, neg_neg, Pi.sub_apply, Pi.neg_apply]
      push_cast
      ring
    have e3 : star ((∑ i, f j i * (((-k - j) i : ℤ) : ℂ)) * f (-k - j) a)
        = (∑ i, star (f j i) * (((-k - j) i : ℤ) : ℂ)) * star (f (-k - j) a) := by
      rw [star_mul', star_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [star_mul']
      simp
    simp only [Equiv.neg_apply]
    rw [e2, e3]
    simp only [mirror, e1]
    ring
  show nonlin (mirror f) k a = star (nonlin f (-k) a)
  unfold nonlin
  rw [key, star_mul', tsum_star]
  have : star (2 * (π : ℂ) * Complex.I) = -(2 * (π : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [this]
  ring

lemma lerayField_mirror (f : Field) : lerayField (mirror f) = mirror (lerayField f) := by
  funext k a
  show leray k (mirror f k) a = star (leray (-k) (f (-k)) a)
  by_cases h : k = 0
  · subst h; simp [leray]
  have h' : -k ≠ 0 := neg_ne_zero.2 h
  simp only [leray, if_neg h, if_neg h', mirror, modeSq_neg', star_sub, star_mul', star_div₀, star_sum,
    Pi.neg_apply]
  simp [Complex.conj_ofReal, Finset.sum_neg_distrib, neg_div]

lemma hsNormSqS_mirror (s : ℝ) (f : Mode → ℂ) :
    hsNormSqS s (fun k => star (f (-k))) = hsNormSqS s f := by
  unfold hsNormSqS
  rw [← (Equiv.neg Mode).tsum_eq (fun k => weight s k ^ 2 * ‖f k‖ ^ 2)]
  refine tsum_congr (fun k => ?_)
  simp only [Equiv.neg_apply, weight_neg', norm_star]

lemma inHs_mirror {s : ℝ} {f : Field} (h : InHs s f) : InHs s (mirror f) := by
  intro i
  have h0 := ((Equiv.neg Mode).summable_iff).2 (h i)
  refine h0.congr (fun k => ?_)
  simp only [Function.comp, Equiv.neg_apply, weight_neg', mirror, norm_star]

lemma hsNormSq_mirror_sub (s : ℝ) (f g : Field) : hsNormSq s (mirror f - mirror g) = hsNormSq s (f - g) := by
  unfold hsNormSq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : (fun k => (mirror f - mirror g) k i) = fun k => star ((fun k => (f - g) k i) (-k)) := by
    funext k
    simp [mirror, star_sub]
  rw [e]
  exact hsNormSqS_mirror s (fun k => (f - g) k i)

theorem mild_mirror {s ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution s ν T u₀ u) :
    MildSolution s ν T (mirror u₀) (fun t => mirror (u t)) where
  initial := by rw [hu.initial]
  inHs := fun t ht => inHs_mirror (hu.inHs t ht)
  continuous := by
    intro t ht ε hε
    obtain ⟨δ, hδ, h⟩ := hu.continuous t ht ε hε
    exact ⟨δ, hδ, fun t' ht' hd => by rw [hsNormSq_mirror_sub]; exact h t' ht' hd⟩
  duhamel := by
    intro t ht k
    let L : Vec ≃L[ℝ] Vec := starL' ℝ
    have hL : ∀ V : Vec, L V = fun a => star (V a) := fun V => rfl
    have hint : (fun τ => fun a => (heatMult ν (t - τ) k : ℂ) * lerayField (nonlin (mirror (u τ))) k a)
        = fun τ => L (fun a => (heatMult ν (t - τ) (-k) : ℂ) * lerayField (nonlin (u τ)) (-k) a) := by
      funext τ a
      rw [hL, nonlin_mirror, lerayField_mirror, heatMult_neg']
      simp [mirror, star_mul', Complex.conj_ofReal]
    have hcomm : ∀ F : ℝ → Vec, (∫ τ in (0:ℝ)..t, L (F τ)) = L (∫ τ in (0:ℝ)..t, F τ) := by
      intro F
      unfold intervalIntegral
      rw [L.integral_comp_comm, L.integral_comp_comm, map_sub]
    have hlhs : mirror (u t) k = L (u t (-k)) := by
      funext a; rfl
    have hfirst : (fun a => (heatMult ν t k : ℂ) * mirror u₀ k a)
        = L (fun a => (heatMult ν t (-k) : ℂ) * u₀ (-k) a) := by
      funext a
      rw [hL, heatMult_neg']
      simp [mirror, star_mul', Complex.conj_ofReal]
    show mirror (u t) k = _
    rw [hlhs, hint, hcomm, hfirst, ← map_sub, ← hu.duhamel t ht (-k)]

theorem real_preserved : ∀ (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field), 3 / 2 < s → 0 < ν →
    MildSolution s ν T u₀ u → IsRealField u₀ → ∀ t ∈ Set.Icc 0 T, IsRealField (u t) := by
  intro s ν T u₀ u hs hν hu hr t ht k i
  have h0 : mirror u₀ = u₀ := by
    funext k a
    show star (u₀ (-k) a) = u₀ k a
    rw [hr k a, star_star]
  have hm := mild_mirror hu
  rw [h0] at hm
  have eq := OpenObligations.Torus.Restart.K5_uniqueness s ν T hs hν u₀ u (fun t => mirror (u t)) hu hm t ht
  have h1 : u t (-k) i = star (u t k i) := by
    have h2 := congrFun (congrFun eq k) i
    have h3 : u t k i = star (u t (-k) i) := h2
    rw [h3, star_star]
  exact h1

end

end Jacobs.Geometry.Preserve
