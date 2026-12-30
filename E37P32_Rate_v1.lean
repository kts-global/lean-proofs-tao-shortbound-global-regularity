import E37P32_Decay_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Discrim

def cub (a b c : Field) : ℂ := ∑' p : Mode × Mode, tri3 a b c p

def stretchD (f g : Field) : ℝ := ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) *
  (cub (vort g) f (vort f) + cub (vort f) g (vort f) + cub (vort f) f (vort g)))).re

def vel (ν : ℝ) (f : Field) : Field := fun k a =>
  -((ν * waveSq k : ℝ) : ℂ) * f k a - lerayField (nonlin f) k a

variable {C : ℝ} {f g h : Field}

lemma vort_bound (hf : DecF 4 C f) (k : Mode) (i : Fin 3) : ‖vort f k i‖ ≤ 2 * C * (bw k ^ 3)⁻¹ := by
  have key : ∀ p q : Fin 3, ‖Complex.I * (((k p : ℤ) : ℂ) * f k q - ((k q : ℤ) : ℂ) * f k p)‖ ≤ 2 * C * (bw k ^ 3)⁻¹ := by
    intro p q
    have one : ∀ p q : Fin 3, ‖((k p : ℤ) : ℂ) * f k q‖ ≤ C * (bw k ^ 3)⁻¹ := by
      intro p q
      rw [norm_mul]
      have h1 : ‖((k p : ℤ) : ℂ)‖ * ‖f k q‖ ≤ ‖f k q‖ * bw k ^ 1 := by
        rw [pow_one, mul_comm ‖f k q‖]
        exact mul_le_mul_of_nonneg_right (abs_coord_le k p) (norm_nonneg _)
      exact h1.trans (Dec.le_inv (N := 1) (hf q) k)
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add (one p q) (one q p)
    linarith
  fin_cases i
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

lemma coord_field_bound (hf : DecF 4 C f) (m : Mode) (i a : Fin 3) : ‖((m i : ℤ) : ℂ) * f m a‖ ≤ C := by
  have h1 : DecF 1 C f := fun j => (hf j).mono (by norm_num)
  have := ((h1 a).coord (N := 0) i).le0 m
  exact this

lemma term_bound (hf : DecF 4 C f) (hg : DecF 4 C g) (hh : DecF 4 C h) (p : Mode × Mode) :
    ‖tri3 (vort f) g (vort h) p‖ ≤ 36 * C ^ 3 * ((bw p.1 ^ 3)⁻¹ * (bw p.2 ^ 3)⁻¹) := by
  have C0 : 0 ≤ C := (hf 0).nn
  have i1 : 0 ≤ (bw p.1 ^ 3)⁻¹ := by have := bw_pos p.1; positivity
  have i2 : 0 ≤ (bw p.2 ^ 3)⁻¹ := by have := bw_pos p.2; positivity
  have inner : ∀ a : Fin 3, ‖(∑ i, vort f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * g (p.1 - p.2) a‖
      ≤ 6 * C ^ 2 * (bw p.2 ^ 3)⁻¹ := by
    intro a
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    have t : ∀ i : Fin 3, ‖vort f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ) * g (p.1 - p.2) a‖
        ≤ 2 * C * (bw p.2 ^ 3)⁻¹ * C := by
      intro i
      rw [mul_assoc, norm_mul]
      exact mul_le_mul (vort_bound hf p.2 i) (coord_field_bound hg (p.1 - p.2) i a) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) C0) i2)
    refine (Finset.sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring
  unfold tri3
  refine (norm_sum_le _ _).trans ?_
  have t : ∀ a : Fin 3, ‖star (vort h p.1 a) * ((∑ i, vort f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * g (p.1 - p.2) a)‖
      ≤ (2 * C * (bw p.1 ^ 3)⁻¹) * (6 * C ^ 2 * (bw p.2 ^ 3)⁻¹) := by
    intro a
    rw [norm_mul, norm_star]
    exact mul_le_mul (vort_bound hh p.1 a) (inner a) (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) C0) i1)
  refine (Finset.sum_le_sum fun a _ => t a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

lemma summ_major (C : ℝ) : Summable fun p : Mode × Mode => 36 * C ^ 3 * ((bw p.1 ^ 3)⁻¹ * (bw p.2 ^ 3)⁻¹) := by
  have n : (0 : Mode → ℝ) ≤ fun k => (bw k ^ 3)⁻¹ := fun k => by
    have := bw_pos k; show (0:ℝ) ≤ (bw k ^ 3)⁻¹; positivity
  exact (summable_bw.mul_of_nonneg summable_bw n n).mul_left _

lemma summ_tri (hf : DecF 4 C f) (hg : DecF 4 C g) (hh : DecF 4 C h) : Summable (tri3 (vort f) g (vort h)) :=
  Summable.of_norm_bounded (summ_major C) fun p => term_bound hf hg hh p

variable {u v : ℝ → Field} {s : ℝ}

lemma hasDeriv_vort {w : Field} (hd : ∀ k a, HasDerivAt (fun r => u r k a) (w k a) s) (k : Mode) (i : Fin 3) :
    HasDerivAt (fun r => vort (u r) k i) (vort w k i) s := by
  have key : ∀ p q : Fin 3, HasDerivAt (fun r => Complex.I * (((k p : ℤ) : ℂ) * u r k q - ((k q : ℤ) : ℂ) * u r k p))
      (Complex.I * (((k p : ℤ) : ℂ) * w k q - ((k q : ℤ) : ℂ) * w k p)) s := fun p q =>
    (((hd k q).const_mul _).sub ((hd k p).const_mul _)).const_mul _
  fin_cases i
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

lemma hasDeriv_tri3 {w : Field} (hd : ∀ k a, HasDerivAt (fun r => u r k a) (w k a) s) (p : Mode × Mode) :
    HasDerivAt (fun r => tri3 (vort (u r)) (u r) (vort (u r)) p)
      (tri3 (vort w) (u s) (vort (u s)) p + tri3 (vort (u s)) w (vort (u s)) p
        + tri3 (vort (u s)) (u s) (vort w) p) s := by
  have one : ∀ a : Fin 3, HasDerivAt
      (fun r => star (vort (u r) p.1 a) * ((∑ i, vort (u r) p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * u r (p.1 - p.2) a))
      (star (vort w p.1 a) * ((∑ i, vort (u s) p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * u s (p.1 - p.2) a)
        + star (vort (u s) p.1 a) * ((∑ i, vort w p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * u s (p.1 - p.2) a
          + (∑ i, vort (u s) p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * w (p.1 - p.2) a)) s := by
    intro a
    exact ((hasDeriv_vort hd p.1 a).star).mul
      ((HasDerivAt.fun_sum fun i _ => (hasDeriv_vort hd p.2 i).mul_const _).mul (hd (p.1 - p.2) a))
  have all := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => one a
  unfold tri3
  refine all.congr_deriv ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem stretching_hasDerivAt_gen {lo hi : ℝ} (hs : s ∈ Ioo lo hi)
    (hd : ∀ r ∈ Ioo lo hi, ∀ k a, HasDerivAt (fun r => u r k a) (v r k a) r)
    (hu : ∀ r ∈ Ioo lo hi, DecF 4 C (u r)) (hv : ∀ r ∈ Ioo lo hi, DecF 4 C (v r)) :
    HasDerivAt (fun r => stretching (u r)) (stretchD (u s) (v s)) s := by
  have key := hasDerivAt_tsum_of_isPreconnected
    (u := fun p : Mode × Mode => 3 * (36 * C ^ 3 * ((bw p.1 ^ 3)⁻¹ * (bw p.2 ^ 3)⁻¹)))
    (g := fun p r => tri3 (vort (u r)) (u r) (vort (u r)) p)
    (g' := fun p r => tri3 (vort (v r)) (u r) (vort (u r)) p + tri3 (vort (u r)) (v r) (vort (u r)) p
      + tri3 (vort (u r)) (u r) (vort (v r)) p)
    (t := Ioo lo hi) (y₀ := s) (y := s)
    ((summ_major C).mul_left 3) isOpen_Ioo isPreconnected_Ioo
    (fun p r hr => hasDeriv_tri3 (hd r hr) p)
    (fun p r hr => by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      have a := term_bound (hv r hr) (hu r hr) (hu r hr) p
      have b := term_bound (hu r hr) (hv r hr) (hu r hr) p
      have c := term_bound (hu r hr) (hu r hr) (hv r hr) p
      linarith)
    hs (summ_tri (hu s hs) (hu s hs) (hu s hs)) hs
  have s1 := summ_tri (hv s hs) (hu s hs) (hu s hs)
  have s2 := summ_tri (hu s hs) (hv s hs) (hu s hs)
  have s3 := summ_tri (hu s hs) (hu s hs) (hv s hs)
  have e : (∑' p : Mode × Mode, (tri3 (vort (v s)) (u s) (vort (u s)) p + tri3 (vort (u s)) (v s) (vort (u s)) p
        + tri3 (vort (u s)) (u s) (vort (v s)) p))
      = cub (vort (v s)) (u s) (vort (u s)) + cub (vort (u s)) (v s) (vort (u s))
        + cub (vort (u s)) (u s) (vort (v s)) := by
    unfold cub
    rw [(s1.add s2).tsum_add s3, s1.tsum_add s2]
  have k2 := ((key.congr_deriv e).const_mul (((4 * π ^ 2 : ℝ)) : ℂ)).const_mul (2 * π * Complex.I)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s k2

lemma stretchD_self (f : Field) : stretchD f f = 3 * stretching f := by
  have e : (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) *
        (cub (vort f) f (vort f) + cub (vort f) f (vort f) + cub (vort f) f (vort f)))
      = ((3:ℝ) : ℂ) * ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * cub (vort f) f (vort f))) := by
    push_cast; ring
  unfold stretchD
  rw [e, Complex.re_ofReal_mul]
  rfl

lemma nonlin_dec {N : ℕ} (hf : DecF (N+4) C f) :
    DecF N (2 * π * (3 * (4 ^ N * (C * C) * (2 * Zs)))) (nonlin f) := by
  intro a k
  have h3 : DecF (N+3) C f := fun j => (hf j).mono (by omega)
  have hc : ∀ i : Fin 3, Dec (N+3) C (fun m => ((m i : ℤ) : ℂ) * f m a) := fun i => (hf a).coord (N := N+3) i
  have e : nonlin f k a = (2 * π * Complex.I) *
      ∑ i, conv (fun j => f j i) (fun m => ((m i : ℤ) : ℂ) * f m a) k := by
    unfold nonlin conv
    congr 1
    rw [← Summable.tsum_finsetSum fun i _ =>
      (summ_conv ((h3 i).mono (N := 3) (by omega)) ((hc i).mono (N := 3) (by omega)) k).of_norm]
    refine tsum_congr fun j => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have n2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_ofNat]
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  show bw k ^ N * ‖nonlin f k a‖ ≤ _
  rw [e, norm_mul, n2]
  have each : ∀ i : Fin 3, bw k ^ N * ‖conv (fun j => f j i) (fun m => ((m i : ℤ) : ℂ) * f m a) k‖
      ≤ 4 ^ N * (C * C) * (2 * Zs) := fun i => Dec.conv (h3 i) (hc i) k
  calc bw k ^ N * (2 * π * ‖∑ i, conv (fun j => f j i) (fun m => ((m i : ℤ) : ℂ) * f m a) k‖)
      = 2 * π * (bw k ^ N * ‖∑ i, conv (fun j => f j i) (fun m => ((m i : ℤ) : ℂ) * f m a) k‖) := by ring
    _ ≤ 2 * π * (bw k ^ N * ∑ i, ‖conv (fun j => f j i) (fun m => ((m i : ℤ) : ℂ) * f m a) k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p) (by positivity)
    _ ≤ 2 * π * (3 * (4 ^ N * (C * C) * (2 * Zs))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; norm_num

lemma modeSq_pos {k : Mode} (hk : k ≠ 0) : 0 < modeSq k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    exact hk (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have h1 : (0:ℝ) < ((k i : ℤ) : ℝ) ^ 2 := by
    have : ((k i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  exact h1.trans_le (Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma leray_norm (k : Mode) (w : Vec) (a : Fin 3) : ‖leray k w a‖ ≤ ‖w a‖ + ∑ i, ‖w i‖ := by
  unfold leray
  split_ifs with hk
  · rw [Pi.zero_apply, norm_zero]
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · have m := modeSq_pos hk
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have e : (∑ i, ((k i : ℤ) : ℂ) * w i) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ)
        = ∑ i, (((k i : ℤ) : ℂ) * ((k a : ℤ) : ℂ) / ((modeSq k : ℝ) : ℂ)) * w i := by
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have sq : ∀ j : Fin 3, ((k j : ℤ) : ℝ) ^ 2 ≤ modeSq k := fun j =>
      Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have b : |((k i : ℤ) : ℝ)| * |((k a : ℤ) : ℝ)| ≤ modeSq k := by
      have h1 := sq i
      have h2 := sq a
      have h3 := two_mul_le_add_sq |((k i : ℤ) : ℝ)| |((k a : ℤ) : ℝ)|
      rw [sq_abs, sq_abs] at h3
      linarith
    rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg m.le, div_le_one m]
    exact b

lemma leray_dec {N : ℕ} {F : Field} (hF : DecF N C F) : DecF N (4 * C) (lerayField F) := by
  intro a k
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  show bw k ^ N * ‖leray k (F k) a‖ ≤ 4 * C
  refine (mul_le_mul_of_nonneg_left (leray_norm k (F k) a) p).trans ?_
  rw [mul_add, Finset.mul_sum]
  have h1 : bw k ^ N * ‖F k a‖ ≤ C := hF a k
  have h2 : ∑ i, bw k ^ N * ‖F k i‖ ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum fun i _ => hF i k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h2
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2
  linarith

lemma vel_dec {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (hf : DecF (N+4) C f) :
    DecF N (ν * (4 * π ^ 2) * C + 4 * (2 * π * (3 * (4 ^ N * (C * C) * (2 * Zs))))) (vel ν f) := by
  intro a k
  have p : 0 ≤ bw k ^ N := pow_nonneg (bw_pos k).le _
  have w0 : 0 ≤ waveSq k := by unfold waveSq; have := modeSq_nn0 k; positivity
  have h1 : bw k ^ N * ‖-((ν * waveSq k : ℝ) : ℂ) * f k a‖ ≤ ν * (4 * π ^ 2) * C := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hν w0)]
    have w : waveSq k ≤ 4 * π ^ 2 * bw k := by
      unfold waveSq bw; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : bw k ^ (N+1) * ‖f k a‖ ≤ C := ((hf a).mono (N := N+1) (by omega)) k
    calc bw k ^ N * (ν * waveSq k * ‖f k a‖) ≤ bw k ^ N * (ν * (4 * π ^ 2 * bw k) * ‖f k a‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w hν) (norm_nonneg _)) p
      _ = ν * (4 * π ^ 2) * (bw k ^ (N+1) * ‖f k a‖) := by ring
      _ ≤ ν * (4 * π ^ 2) * C := mul_le_mul_of_nonneg_left h2 (mul_nonneg hν (by positivity))
  have h3 := leray_dec (nonlin_dec hf) a k
  show bw k ^ N * ‖-((ν * waveSq k : ℝ) : ℂ) * f k a - lerayField (nonlin f) k a‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) p).trans ?_
  rw [mul_add]
  exact add_le_add h1 h3

variable {ν T : ℝ} {u₀ : Field}

lemma sol_dec (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (N : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, DecF N C (u t) := by
  obtain ⟨M, hM⟩ := Jacobs.Geometry.Moments.uniform_hs hν hu hD (((2*N+2 : ℕ)) : ℝ)
    (by exact_mod_cast (show 2 ≤ 2*N+2 by omega))
  refine ⟨Real.sqrt (max M 0), fun t ht a k => ?_⟩
  have b := bw_pos k
  have hs := Jacobs.Geometry.Moments.inHs_along hν hu hD (((2*N+2 : ℕ)) : ℝ) ht
  have hsM : hsNormSq (((2*N+2 : ℕ)) : ℝ) (u t) ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
  have h := Jacobs.Geometry.Moments.mode_decay hs hsM k
  rw [Real.rpow_neg (by have := modeSq_nn0 k; linarith), Real.rpow_natCast] at h
  have h' : modeE (u t) k ≤ max M 0 * (bw k ^ (2*N+2))⁻¹ := h
  have one : ‖u t k a‖ ^ 2 ≤ modeE (u t) k :=
    Finset.single_le_sum (f := fun a => ‖u t k a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  refine Real.le_sqrt_of_sq_le ?_
  have p2 : 0 ≤ (bw k ^ N) ^ 2 := sq_nonneg _
  have i2 : (bw k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_bw k))
  have split : (bw k ^ N) ^ 2 * (max M 0 * (bw k ^ (2*N+2))⁻¹) = max M 0 * (bw k ^ 2)⁻¹ := by
    have e : bw k ^ (2*N+2) = (bw k ^ N) ^ 2 * bw k ^ 2 := by ring
    have n : (bw k ^ N) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ b.ne')
    have n2 : bw k ^ 2 ≠ 0 := pow_ne_zero _ b.ne'
    rw [e]; field_simp
  calc (bw k ^ N * ‖u t k a‖) ^ 2 = (bw k ^ N) ^ 2 * ‖u t k a‖ ^ 2 := by ring
    _ ≤ (bw k ^ N) ^ 2 * (max M 0 * (bw k ^ (2*N+2))⁻¹) := mul_le_mul_of_nonneg_left (one.trans h') p2
    _ = max M 0 * (bw k ^ 2)⁻¹ := split
    _ ≤ max M 0 := mul_le_of_le_one_right (le_max_right _ _) i2

lemma sol_vel_dec (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, DecF 4 C (u t) ∧ DecF 4 C (vel ν (u t)) := by
  obtain ⟨C, hC⟩ := sol_dec hν hu hD 8
  refine ⟨max C (ν * (4 * π ^ 2) * C + 4 * (2 * π * (3 * (4 ^ 4 * (C * C) * (2 * Zs))))), fun t ht => ?_⟩
  have h8 := hC t ht
  have h4 : DecF 4 C (u t) := fun a => (h8 a).mono (by norm_num)
  have hv := vel_dec (N := 4) hν.le h8
  exact ⟨fun a k => (h4 a k).trans (le_max_left _ _), fun a k => (hv a k).trans (le_max_right _ _)⟩

theorem stretching_hasDerivAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => stretching (u s)) (stretchD (u t) (vel ν (u t))) t := by
  obtain ⟨C, hC⟩ := sol_vel_dec hν hu hD
  exact stretching_hasDerivAt_gen (u := u) (v := fun s => vel ν (u s)) (C := C) ht
    (fun r hr k a => mode_deriv hu k a hr)
    (fun r hr => (hC r (Ioo_subset_Icc_self hr)).1) (fun r hr => (hC r (Ioo_subset_Icc_self hr)).2)

lemma coeff_cont_on (hu : MildSolution 2 ν T u₀ u) (hT : 0 ≤ T) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun t => u t k a) (Icc 0 T) := mode_cont hT hu k a

lemma vel_cont_on (hu : MildSolution 2 ν T u₀ u) (hT : 0 ≤ T) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun t => vel ν (u t) k a) (Icc 0 T) :=
  (continuousOn_const.mul (mode_cont hT hu k a)).sub (leray_cont hu k a)

lemma tri3_cont {S : Set ℝ} {x y z : ℝ → Field} (hx : ∀ k a, ContinuousOn (fun t => x t k a) S)
    (hy : ∀ k a, ContinuousOn (fun t => y t k a) S) (hz : ∀ k a, ContinuousOn (fun t => z t k a) S)
    (p : Mode × Mode) : ContinuousOn (fun t => tri3 (vort (x t)) (y t) (vort (z t)) p) S := by
  have hv : ∀ {w : ℝ → Field}, (∀ k a, ContinuousOn (fun t => w t k a) S) → ∀ k i,
      ContinuousOn (fun t => vort (w t) k i) S := by
    intro w hw k i
    have key : ∀ p q : Fin 3, ContinuousOn
        (fun t => Complex.I * (((k p : ℤ) : ℂ) * w t k q - ((k q : ℤ) : ℂ) * w t k p)) S := fun p q =>
      continuousOn_const.mul ((continuousOn_const.mul (hw k q)).sub (continuousOn_const.mul (hw k p)))
    fin_cases i
    · exact key 1 2
    · exact key 2 0
    · exact key 0 1
  unfold tri3
  refine continuousOn_finsetSum _ fun a _ => ?_
  exact (continuous_star.comp_continuousOn (hv hz p.1 a)).mul
    ((continuousOn_finsetSum _ fun i _ => (hv hx p.2 i).mul continuousOn_const).mul (hy (p.1 - p.2) a))

lemma cub_cont {S : Set ℝ} {x y z : ℝ → Field} (hx : ∀ k a, ContinuousOn (fun t => x t k a) S)
    (hy : ∀ k a, ContinuousOn (fun t => y t k a) S) (hz : ∀ k a, ContinuousOn (fun t => z t k a) S)
    (bx : ∀ t ∈ S, DecF 4 C (x t)) (by' : ∀ t ∈ S, DecF 4 C (y t)) (bz : ∀ t ∈ S, DecF 4 C (z t)) :
    ContinuousOn (fun t => cub (vort (x t)) (y t) (vort (z t))) S :=
  continuousOn_tsum (fun p => tri3_cont hx hy hz p) (summ_major C)
    fun p t ht => term_bound (bx t ht) (by' t ht) (bz t ht) p

lemma stretching_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun t => stretching (u t)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := sol_vel_dec hν hu hD
  have c := coeff_cont_on hu hT
  have b := fun t ht => (hC t ht).1
  have h := cub_cont (C := C) c c c b b b
  exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul h))

lemma stretchD_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun t => stretchD (u t) (vel ν (u t))) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := sol_vel_dec hν hu hD
  have c := coeff_cont_on hu hT
  have d := vel_cont_on hu hT
  have b := fun t ht => (hC t ht).1
  have e := fun t ht => (hC t ht).2
  have h1 := cub_cont (C := C) (x := fun t => vel ν (u t)) (y := u) (z := u) d c c e b b
  have h2 := cub_cont (C := C) (x := u) (y := fun t => vel ν (u t)) (z := u) c d c b e b
  have h3 := cub_cont (C := C) (x := u) (y := u) (z := fun t => vel ν (u t)) c c d b b e
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul (continuousOn_const.mul ((h1.add h2).add h3)))

theorem stretching_hasDerivWithinAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => stretching (u s)) (stretchD (u t) (vel ν (u t))) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => stretchD (u s) (vel ν (u s)) := ⟨_, rfl⟩
  have gc : ContinuousOn g (Icc 0 T) := by rw [hg]; exact stretchD_cont hν hu hD hT
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, g' = IccExtend hT ((Icc (0:ℝ) T).restrict g) := ⟨_, rfl⟩
  have g'c : Continuous g' := by
    rw [hg']
    exact (continuousOn_iff_continuous_restrict.1 gc).Icc_extend'
  have eqg : ∀ s ∈ Icc (0:ℝ) T, g' s = g s := fun s hs => by
    rw [hg', IccExtend_of_mem hT _ hs]
    rfl
  have d : HasDerivAt (fun s => stretching (u 0) + ∫ r in (0:ℝ)..s, g' r) (g' t) t :=
    (intervalIntegral.integral_hasDerivAt_right (g'c.intervalIntegrable _ _)
      (g'c.stronglyMeasurableAtFilter _ _) g'c.continuousAt).const_add _
  have e : ∀ s ∈ Icc (0:ℝ) T, stretching (u s) = stretching (u 0) + ∫ r in (0:ℝ)..s, g' r := by
    intro s hs
    have sub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => stretching (u r)) (f' := g') hs.1
      ((stretching_cont hν hu hD hT).mono sub)
      (fun r hr => by
        have hr' : r ∈ Ioo (0:ℝ) T := ⟨hr.1, hr.2.trans_le hs.2⟩
        rw [eqg r (Ioo_subset_Icc_self hr'), hg]
        exact stretching_hasDerivAt hν hu hD hr')
      (g'c.intervalIntegrable _ _)
    rw [h]; ring
  have val : g' t = stretchD (u t) (vel ν (u t)) := by rw [eqg t ht, hg]
  rw [← val]
  exact d.hasDerivWithinAt.congr e (e t ht)

end Jacobs.Geometry.Discrim

end
