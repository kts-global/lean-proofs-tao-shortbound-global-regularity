import E37P29_Preserve_v2
import E37_EnergyIdentity
open Set MeasureTheory intervalIntegral OpenObligations.Torus
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)
open scoped BigOperators Real

namespace OpenObligations.Torus.Energy

noncomputable section

theorem observed_residual {X : Type*} (J : X ≃ X) (A W : X → ℂ) (hA : ∀ x, A (J x) = - A x)
    (hs : Summable fun x => W x * A x) :
    ∑' x, W x * A x = (1 / 2) * ∑' x, (W x - W (J x)) * A x := by
  have h1 : Summable fun x => W (J x) * A x := by
    refine ((Equiv.summable_iff J).2 hs).neg.congr fun x => ?_
    simp [hA]
  have h2 : ∑' x, W (J x) * A x = - ∑' x, W x * A x := by
    rw [← J.tsum_eq fun x => W x * A x, ← tsum_neg]
    exact tsum_congr fun x => by rw [hA]; ring
  have h3 : ∑' x, (W x - W (J x)) * A x = ∑' x, W x * A x - ∑' x, W (J x) * A x := by
    rw [← hs.tsum_sub h1]; exact tsum_congr fun x => by ring
  rw [h3, h2]; ring

theorem pair_cancels_iff {X : Type*} (J : X → X) (A W : X → ℂ) (hA : ∀ x, A (J x) = - A x) (x : X) (hx : A x ≠ 0) :
    W x * A x + W (J x) * A (J x) = 0 ↔ W x = W (J x) := by
  rw [hA, show W x * A x + W (J x) * -A x = (W x - W (J x)) * A x by ring, mul_eq_zero, or_iff_left hx, sub_eq_zero]

lemma midpoint (k j : Mode) : modeSq k - modeSq (j - k) = 2 * ∑ i, (j i : ℝ) * ((k i : ℝ) - (j i : ℝ) / 2) := by
  simp only [modeSq, Fin.sum_univ_three, Pi.sub_apply]; push_cast; ring

def tri3 (u v w : Field) (p : Mode × Mode) : ℂ :=
  ∑ a, star (w p.1 a) * ((∑ i, u p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) * v (p.1 - p.2) a)

lemma tri3_summable {u v w : Field} (hA : Summable (Acomp u)) (hv : InHs 1 v) (hw : InHs 0 w) : Summable (tri3 u v w) := by
  have h0 := fun a => (hw a : Summable fun k => weight 0 k ^ 2 * ‖w k a‖ ^ 2)
  have h1 := fun a => (hv a : Summable fun k => weight 1 k ^ 2 * ‖v k a‖ ^ 2)
  have key : ∀ a, Summable fun p : Mode × Mode =>
      Acomp u p.1 * (weight 1 p.2 ^ 2 * ‖v p.2 a‖ ^ 2 + weight 0 (p.2 + p.1) ^ 2 * ‖w (p.2 + p.1) a‖ ^ 2) := fun a =>
    pair_summable (A := Acomp u) (P := fun k => weight 1 k ^ 2 * ‖v k a‖ ^ 2) (Q := fun k => weight 0 k ^ 2 * ‖w k a‖ ^ 2)
      (Acomp_nn u) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hA (h1 a) (h0 a)
  have key2 : Summable fun p : Mode × Mode => ∑ a,
      Acomp u p.2 * (weight 1 (p.1 - p.2) ^ 2 * ‖v (p.1 - p.2) a‖ ^ 2 + weight 0 p.1 ^ 2 * ‖w p.1 a‖ ^ 2) := by
    refine summable_sum fun a _ => ?_
    refine (toPair_summable (key a)).congr fun p => ?_
    simp only [sub_add_cancel]
  refine Summable.of_norm_bounded key2 fun p => ?_
  unfold tri3
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_mul, norm_star, w0]
  have hn := norm_dot_le u p.2 (p.1 - p.2)
  have hw' := weight_nn 1 (p.1 - p.2)
  have hA0 := Acomp_nn u p.2
  calc ‖w p.1 a‖ * (‖∑ i, u p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)‖ * ‖v (p.1 - p.2) a‖)
      ≤ ‖w p.1 a‖ * ((Acomp u p.2 * weight 1 (p.1 - p.2)) * ‖v (p.1 - p.2) a‖) := by gcongr
    _ = Acomp u p.2 * ((weight 1 (p.1 - p.2) * ‖v (p.1 - p.2) a‖) * ‖w p.1 a‖) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [sq_nonneg (weight 1 (p.1 - p.2) * ‖v (p.1 - p.2) a‖ - ‖w p.1 a‖),
        sq_nonneg (weight 1 (p.1 - p.2) * ‖v (p.1 - p.2) a‖), sq_nonneg (‖w p.1 a‖)]

lemma tri3_exch {u v : Field} (hd : DivFree u) (hr : IsRealField v) (p : Mode × Mode) :
    tri3 u v v (exch p) = - tri3 u v v p := by
  obtain ⟨k, j⟩ := p
  have e1 : ∀ a, star (v (j - k) a) = v (k - j) a := fun a => by rw [← hr (j - k) a]; congr 1; abel
  have e2 : ∀ a, v (j - k - j) a = star (v k a) := fun a => by rw [← hr k a]; congr 1; abel
  have e3 : (∑ i, u j i * (((j - k - j) i : ℤ) : ℂ)) = - ∑ i, u j i * (((k - j) i : ℤ) : ℂ) := by
    have h := hd j
    simp only [Fin.sum_univ_three, Pi.sub_apply] at h ⊢
    push_cast; linear_combination -h
  show (∑ a, star (v (j - k) a) * ((∑ i, u j i * (((j - k - j) i : ℤ) : ℂ)) * v (j - k - j) a)) =
    - ∑ a, star (v k a) * ((∑ i, u j i * (((k - j) i : ℤ) : ℂ)) * v (k - j) a)
  rw [e3]
  simp only [e1, e2, Fin.sum_univ_three]; ring

lemma transport_zero {u v : Field} (hd : DivFree u) (hr : IsRealField v) : ∑' p, tri3 u v v p = 0 := by
  have h := exch.tsum_eq (tri3 u v v)
  simp only [tri3_exch hd hr, tsum_neg] at h
  exact self_eq_neg.1 h.symm

def vort (f : Field) : Field := fun k => ![Complex.I * ((k 1 : ℂ) * f k 2 - (k 2 : ℂ) * f k 1),
  Complex.I * ((k 2 : ℂ) * f k 0 - (k 0 : ℂ) * f k 2), Complex.I * ((k 0 : ℂ) * f k 1 - (k 1 : ℂ) * f k 0)]

lemma vort_real {f : Field} (hr : IsRealField f) : IsRealField (vort f) := by
  intro k i
  fin_cases i <;> simp [vort, hr k, Complex.ext_iff] <;> constructor <;> ring

lemma vort_inHs {s : ℝ} {f : Field} (hf : InHs (s + 1) f) : InHs s (vort f) := by
  have hc : ∀ k : Mode, ∀ i : Fin 3, ‖(k i : ℂ)‖ ^ 2 ≤ weight 1 k ^ 2 := fun k i =>
    pow_le_pow_left₀ (norm_nonneg _) (comp_le_weight1 k i) 2
  have hw : ∀ k : Mode, weight s k ^ 2 * weight 1 k ^ 2 = weight (s + 1) k ^ 2 := fun k => by
    rw [OpenObligations.Torus.Lowreg.wsq, OpenObligations.Torus.Lowreg.wsq, OpenObligations.Torus.Lowreg.wsq,
      ← Real.rpow_add (by linarith [modeSq_nn k])]
  have main : ∀ a b p q : Fin 3, Summable fun k : Mode =>
      weight s k ^ 2 * ‖Complex.I * ((k a : ℂ) * f k p - (k b : ℂ) * f k q)‖ ^ 2 := fun a b p q => by
    have hs := ((hf p : Summable fun k => weight (s + 1) k ^ 2 * ‖f k p‖ ^ 2).add
      (hf q : Summable fun k => weight (s + 1) k ^ 2 * ‖f k q‖ ^ 2)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := norm_sub_le ((k a : ℂ) * f k p) ((k b : ℂ) * f k q)
    rw [norm_mul, norm_mul] at h1
    have h2 : ‖(k a : ℂ) * f k p - (k b : ℂ) * f k q‖ ^ 2 ≤
        2 * (‖(k a : ℂ)‖ ^ 2 * ‖f k p‖ ^ 2 + ‖(k b : ℂ)‖ ^ 2 * ‖f k q‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (‖(k a : ℂ)‖ * ‖f k p‖ - ‖(k b : ℂ)‖ * ‖f k q‖)]
    have h3 : 2 * (‖(k a : ℂ)‖ ^ 2 * ‖f k p‖ ^ 2 + ‖(k b : ℂ)‖ ^ 2 * ‖f k q‖ ^ 2) ≤
        2 * (weight 1 k ^ 2 * ‖f k p‖ ^ 2 + weight 1 k ^ 2 * ‖f k q‖ ^ 2) := by
      have := hc k a; have := hc k b; gcongr
    refine (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)).trans_eq ?_
    rw [← hw]; ring
  intro i
  fin_cases i
  · exact main 1 2 2 1
  · exact main 2 0 0 2
  · exact main 0 1 1 0

def swap : Mode × Mode ≃ Mode × Mode where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem weighted_triad {f : Field} (hd : DivFree f) (p : Mode × Mode) :
    (modeSq p.1 : ℂ) * tri f p + (modeSq p.1 : ℂ) * tri f (swap p) =
      (tri3 f (vort f) (vort f) p + tri3 f (vort f) (vort f) (swap p)) -
        (tri3 (vort f) f (vort f) p + tri3 (vort f) f (vort f) (swap p)) := by
  obtain ⟨k, j⟩ := p
  obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by abel⟩
  have hj := hd j
  have hl := hd l
  have hk := congrArg (starRingEnd ℂ) (hd (j + l))
  have hI := Complex.I_mul_I
  simp only [Fin.sum_univ_three] at hj hl
  simp only [Fin.sum_univ_three, map_add, map_mul, map_zero, map_intCast, Pi.add_apply] at hk
  push_cast at hk
  simp only [tri, tri3, swap, Equiv.coe_fn_mk, add_sub_cancel_left, add_sub_cancel_right, vort, modeSq, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_mul, map_sub, map_intCast, Complex.conj_I,
    Pi.add_apply]
  push_cast
  generalize (starRingEnd ℂ) (f (j + l) 0) = c0 at *
  generalize (starRingEnd ℂ) (f (j + l) 1) = c1 at *
  generalize (starRingEnd ℂ) (f (j + l) 2) = c2 at *
  generalize f j 0 = a0 at *
  generalize f j 1 = a1 at *
  generalize f j 2 = a2 at *
  generalize f l 0 = b0 at *
  generalize f l 1 = b1 at *
  generalize f l 2 = b2 at *
  generalize (j 0 : ℂ) = j0 at *
  generalize (j 1 : ℂ) = j1 at *
  generalize (j 2 : ℂ) = j2 at *
  generalize (l 0 : ℂ) = l0 at *
  generalize (l 1 : ℂ) = l1 at *
  generalize (l 2 : ℂ) = l2 at *
  linear_combination ((((j1+l1)*c2-(j2+l2)*c1)*((a0*l0+a1*l1+a2*l2)*(l1*b2-l2*b1)+(b0*j0+b1*j1+b2*j2)*(j1*a2-j2*a1))+((j2+l2)*c0-(j0+l0)*c2)*((a0*l0+a1*l1+a2*l2)*(l2*b0-l0*b2)+(b0*j0+b1*j1+b2*j2)*(j2*a0-j0*a2))+((j0+l0)*c1-(j1+l1)*c0)*((a0*l0+a1*l1+a2*l2)*(l0*b1-l1*b0)+(b0*j0+b1*j1+b2*j2)*(j0*a1-j1*a0))) - (((j1+l1)*c2-(j2+l2)*c1)*(((j1*a2-j2*a1)*l0+(j2*a0-j0*a2)*l1+(j0*a1-j1*a0)*l2)*b0+((l1*b2-l2*b1)*j0+(l2*b0-l0*b2)*j1+(l0*b1-l1*b0)*j2)*a0)+((j2+l2)*c0-(j0+l0)*c2)*(((j1*a2-j2*a1)*l0+(j2*a0-j0*a2)*l1+(j0*a1-j1*a0)*l2)*b1+((l1*b2-l2*b1)*j0+(l2*b0-l0*b2)*j1+(l0*b1-l1*b0)*j2)*a1)+((j0+l0)*c1-(j1+l1)*c0)*(((j1*a2-j2*a1)*l0+(j2*a0-j0*a2)*l1+(j0*a1-j1*a0)*l2)*b2+((l1*b2-l2*b1)*j0+(l2*b0-l0*b2)*j1+(l0*b1-l1*b0)*j2)*a2))) * hI + ((j0+l0)*((a0*l0+a1*l1+a2*l2)*b0+(b0*j0+b1*j1+b2*j2)*a0)+(j1+l1)*((a0*l0+a1*l1+a2*l2)*b1+(b0*j0+b1*j1+b2*j2)*a1)+(j2+l2)*((a0*l0+a1*l1+a2*l2)*b2+(b0*j0+b1*j1+b2*j2)*a2)) * hk + (((j1+l1)*c2-(j2+l2)*c1)*(l1*b2-l2*b1)+((j2+l2)*c0-(j0+l0)*c2)*(l2*b0-l0*b2)+((j0+l0)*c1-(j1+l1)*c0)*(l0*b1-l1*b0)) * hj + (((j1+l1)*c2-(j2+l2)*c1)*(j1*a2-j2*a1)+((j2+l2)*c0-(j0+l0)*c2)*(j2*a0-j0*a2)+((j0+l0)*c1-(j1+l1)*c0)*(j0*a1-j1*a0)) * hl

theorem weighted_sum {f : Field} (hf : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    HasSum (fun p : Mode × Mode => (modeSq p.1 : ℂ) * tri f p) (- ∑' p, tri3 (vort f) f (vort f) p) := by
  have hv2 : InHs 2 (vort f) := vort_inHs (by norm_num; exact hf)
  have m := fun {r r' : ℝ} (h : r ≤ r') {g : Field} (hg : InHs r' g) => OpenObligations.Torus.Smooth.inHs_mono h hg
  have hA := (P_bound 3 (by norm_num) f hf).1
  have hAv := (P_bound 2 (by norm_num) _ hv2).1
  have hT : Summable (tri3 f (vort f) (vort f)) := tri3_summable hA (m (by norm_num) hv2) (m (by norm_num) hv2)
  have hS : Summable (tri3 (vort f) f (vort f)) := tri3_summable hAv (m (by norm_num) hf) (m (by norm_num) hv2)
  have hsw : ∀ {g : Mode × Mode → ℂ}, Summable g → Summable fun p => g (swap p) := fun h => (Equiv.summable_iff swap).2 h
  have hW : Summable fun p : Mode × Mode => (modeSq p.1 : ℂ) * tri f p := by
    have hlap : InHs 1 (fun k a => (modeSq k : ℂ) * f k a) := fun a => by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hf a : Summable fun k => weight 3 k ^ 2 * ‖f k a‖ ^ 2)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeSq_nn k), mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 : weight 3 k ^ 2 = (1 + modeSq k) ^ 3 := by
        rw [OpenObligations.Torus.Lowreg.wsq, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [w1, h3]
      nlinarith [modeSq_nn k, sq_nonneg (modeSq k), pow_nonneg (modeSq_nn k) 3]
    refine (tri3_summable hA (m (by norm_num) hf) (m (by norm_num) hlap)).congr fun p => ?_
    simp only [tri, tri3, Complex.star_def, map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]
  have e := tsum_congr (L := .unconditional _) fun p => weighted_triad hd p
  have hWs : Summable fun p : Mode × Mode => (modeSq p.1 : ℂ) * tri f (swap p) := hsw hW
  rw [hW.tsum_add hWs, (hT.add (hsw hT)).tsum_sub (hS.add (hsw hS)), hT.tsum_add (hsw hT), hS.tsum_add (hsw hS),
    swap.tsum_eq (tri3 f (vort f) (vort f)), swap.tsum_eq (tri3 (vort f) f (vort f)), transport_zero hd (vort_real hr)] at e
  have e2 : ∑' p : Mode × Mode, (modeSq p.1 : ℂ) * tri f (swap p) = ∑' p : Mode × Mode, (modeSq p.1 : ℂ) * tri f p :=
    swap.tsum_eq fun p : Mode × Mode => (modeSq p.1 : ℂ) * tri f p
  rw [e2] at e
  have : ∑' p : Mode × Mode, (modeSq p.1 : ℂ) * tri f p = - ∑' p, tri3 (vort f) f (vort f) p := by
    linear_combination (1 / 2 : ℂ) * e
  rw [← this]; exact hW.hasSum

def stretching (f : Field) : ℝ := ((2 * π * Complex.I) * ((4 * π ^ 2 : ℝ) * ∑' p, tri3 (vort f) f (vort f) p)).re

theorem stretching_survives {f : Field} (hf : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    HasSum (fun k => waveSq k * transfer f k) (- stretching f) := by
  have hf2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hf
  have hs := weighted_sum hf hd hr
  have h1 := hs.prod_fiberwise fun k => (hs.summable.prod_factor k).hasSum
  have h2 := Complex.hasSum_re ((h1.mul_left ((4 * π ^ 2 : ℝ) : ℂ)).mul_left (2 * π * Complex.I))
  have e : (fun k => waveSq k * transfer f k) = fun k => ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) *
      ∑' j, (modeSq k : ℂ) * tri f (k, j))).re := by
    funext k
    have hN := fun a => (Nform_bound 2 (by norm_num) k a f f hf2 hf2).1
    have ht : ∀ j, tri f (k, j) = ∑ a, star (f k a) * ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a) := fun _ => rfl
    have e0 : ∑ a, star (f k a) * nonlin f k a = (2 * π * Complex.I) * ∑' j, tri f (k, j) := by
      simp only [ht]
      rw [Summable.tsum_finsetSum fun a _ => (hN a).mul_left _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [tsum_mul_left]; unfold nonlin; ring
    rw [tsum_mul_left]; unfold transfer; rw [e0, ← Complex.re_ofReal_mul]
    congr 1; unfold waveSq; push_cast; ring
  rw [e]
  have e3 : -stretching f = ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * -∑' p, tri3 (vort f) f (vort f) p)).re := by
    unfold stretching; rw [← Complex.neg_re]; congr 1; ring
  rw [e3]; exact h2

theorem planar_no_stretching {f : Field} (hk : ∀ k : Mode, k 2 ≠ 0 → f k = 0) (h2 : ∀ k, f k 2 = 0) : stretching f = 0 := by
  have hz : ∀ p, tri3 (vort f) f (vort f) p = 0 := by
    rintro ⟨k, j⟩
    unfold tri3
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hl : (k - j) 2 = 0
    · by_cases hj : j 2 = 0
      · have h0 : k 2 = 0 := by simpa [hj] using hl
        fin_cases a <;> simp [Fin.sum_univ_three, vort, h2, h0]
      · simp [Fin.sum_univ_three, vort, hk j hj]
    · simp [hk _ hl]
  simp [stretching, hz]

theorem stretching_origin {f : Field} (χ : Mode → ℂ) (hm : ∀ j l, χ (j + l) = χ j * χ l) (h1 : ∀ k, star (χ k) * χ k = 1) :
    stretching (fun k a => χ k * f k a) = stretching f := by
  have hv : vort (fun k a => χ k * f k a) = fun k a => χ k * vort f k a := by
    funext k a; fin_cases a <;> simp [vort] <;> ring
  have e : ∀ p, tri3 (vort fun k a => χ k * f k a) (fun k a => χ k * f k a) (vort fun k a => χ k * f k a) p =
      tri3 (vort f) f (vort f) p := by
    rintro ⟨k, j⟩
    have hk : χ k = χ j * χ (k - j) := by rw [← hm]; congr 1; abel
    have h := h1 k
    rw [hv]; unfold tri3
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [star_mul', Fin.sum_univ_three]
    rw [show star (χ k) * star (vort f k a) * ((χ j * vort f j 0 * (((k - j) 0 : ℤ) : ℂ) + χ j * vort f j 1 * (((k - j) 1 : ℤ) : ℂ) +
      χ j * vort f j 2 * (((k - j) 2 : ℤ) : ℂ)) * (χ (k - j) * f (k - j) a)) = (star (χ k) * (χ j * χ (k - j))) * (star (vort f k a) *
      ((vort f j 0 * (((k - j) 0 : ℤ) : ℂ) + vort f j 1 * (((k - j) 1 : ℤ) : ℂ) + vort f j 2 * (((k - j) 2 : ℤ) : ℂ)) * f (k - j) a)) by ring,
      ← hk, h, one_mul]
  unfold stretching; simp only [e]

def lapSq (f : Field) : ℝ := ∑' k, waveSq k ^ 2 * modeE f k

lemma w2 (k : Mode) : weight 2 k ^ 2 = (1 + modeSq k) ^ 2 := by
  rw [OpenObligations.Torus.Lowreg.wsq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma lap_split {f : Field} (hf : InHs 2 f) :
    HasSum (fun k => waveSq k ^ 2 * modeE f k) (16 * π ^ 4 * (hsNormSq 2 f - 2 * hsNormSq 1 f + hsNormSq 0 f)) := by
  have m := fun {r : ℝ} (h : r ≤ 2) => OpenObligations.Torus.Smooth.inHs_mono h hf
  have h := (((hasSum_hs 2 hf).sub ((hasSum_hs 1 (m (by norm_num))).mul_left 2)).add (hasSum_l2 (m (by norm_num)))).mul_left (16 * π ^ 4)
  refine h.congr_fun fun k => ?_
  rw [w1, w2]; unfold waveSq; ring

theorem lapSq_cont {T : ℝ} {ν : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) :
    ContinuousOn (fun t => lapSq (u t)) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => 16 * π ^ 4 * (hsNormSq 2 (u t) - 2 * hsNormSq 1 (u t) + hsNormSq 0 (u t))) (Icc 0 T) :=
    continuousOn_const.mul (((hs_cont le_rfl hu).sub (continuousOn_const.mul (hs_cont (by norm_num) hu))).add (hs_cont (by norm_num) hu))
  exact hc.congr fun t ht => (lap_split (hu.inHs t ht)).tsum_eq

theorem gradient_balance {T : ℝ} (hT : 0 ≤ T) {ν : ℝ} (hν : 0 < ν) {u₀ : Field} {u : ℝ → Field}
    (hu : MildSolution 2 ν T u₀ u) (hd : DivFree u₀) (hr : IsRealField u₀) :
    IntervalIntegrable (fun t => lapSq (u t)) volume 0 T ∧ IntervalIntegrable (fun t => stretching (u t)) volume 0 T ∧
    gradSq (u T) + 2 * ν * ∫ t in (0 : ℝ)..T, lapSq (u t) = gradSq u₀ + 2 * ∫ t in (0 : ℝ)..T, stretching (u t) := by
  have hdt := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hd
  have hrt := Jacobs.Geometry.Preserve.real_preserved 2 ν T u₀ u (by norm_num) hν hu hr
  have h3 := OpenObligations.Torus.Smooth.K6_smoothing 2 ν T (by norm_num) hν u₀ u hu 3
  have m := fun {r : ℝ} (h : r ≤ 2) t ht => OpenObligations.Torus.Smooth.inHs_mono h (hu.inHs t ht)
  obtain ⟨M, hM0, hM⟩ := OpenObligations.Torus.Uniq.bounded_on_Icc 2 T u hu.inHs hu.continuous
  obtain ⟨B, hB0, hB⟩ := OpenObligations.Torus.K5c.Gf_bound 2 (by norm_num) T u hu.inHs hu.continuous
  let D : Mode → ℝ → ℝ := fun k t => waveSq k * (-(2 * ν) * (waveSq k * modeE (u t) k) - 2 * transfer (u t) k)
  have hDc : ∀ k, ContinuousOn (D k) (Icc 0 T) := fun k =>
    continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul (modeE_cont hT hu k))).sub (continuousOn_const.mul (transfer_cont hT hu k)))
  have hDi : ∀ k, IntervalIntegrable (D k) volume 0 T := fun k => by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact hDc k
  have hF : ∀ k, ∫ t in (0 : ℝ)..T, D k t = waveSq k * modeE (u T) k - waveSq k * modeE u₀ k := fun k => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (f := fun t => waveSq k * modeE (u t) k)
      (continuousOn_const.mul (modeE_cont hT hu k)) (fun t ht => (modeE_deriv hu hd k ht).const_mul (waveSq k)) (hDi k)
    simpa only [hu.initial] using h
  set C : ℝ := (2 * ν + 1) * (16 * π ^ 4 * M ^ 2) + B ^ 2 with hC
  have hpart : ∀ t ∈ Icc (0 : ℝ) T, ∀ S : Finset Mode, ∑ k ∈ S, ‖D k t‖ ≤ C := by
    intro t ht S
    have h1 : ∑ k ∈ S, waveSq k ^ 2 * modeE (u t) k ≤ 16 * π ^ 4 * M ^ 2 := by
      have hh := hasSum_hs 2 (hu.inHs t ht)
      have h2 : ∑ k ∈ S, weight 2 k ^ 2 * modeE (u t) k ≤ M ^ 2 :=
        (hh.summable.sum_le_tsum S fun k _ => mul_nonneg (sq_nonneg _) (modeE_nn _ k)).trans (hh.tsum_eq.le.trans (hM t ht))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [w2]; unfold waveSq
      have hq := modeSq_nn k
      have hw : modeSq k ^ 2 ≤ (1 + modeSq k) ^ 2 := by nlinarith
      calc (4 * π ^ 2 * modeSq k) ^ 2 * modeE (u t) k = 16 * π ^ 4 * (modeSq k ^ 2 * modeE (u t) k) := by ring
        _ ≤ _ := by have := modeE_nn (u t) k; gcongr
    have hb3 : ∑ k ∈ S, modeE (nonlin (u t)) k ≤ B ^ 2 := (partial_le (2 - 1) (by norm_num) (hB t ht).1 S).trans (hB t ht).2
    calc ∑ k ∈ S, ‖D k t‖ ≤ ∑ k ∈ S, ((2 * ν + 1) * (waveSq k ^ 2 * modeE (u t) k) + modeE (nonlin (u t)) k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hW := waveSq_nn k
          have hE := modeE_nn (u t) k
          have hx : 2 * waveSq k * |transfer (u t) k| ≤ waveSq k ^ 2 * modeE (u t) k + modeE (nonlin (u t)) k := by
            have ha : |transfer (u t) k| ≤ ∑ a, ‖u t k a‖ * ‖nonlin (u t) k a‖ := by
              unfold transfer
              refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
              exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, norm_star]
            refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
            unfold modeE
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (waveSq k * ‖u t k a‖ - ‖nonlin (u t) k a‖)]
          have hn : ‖D k t‖ ≤ 2 * ν * (waveSq k ^ 2 * modeE (u t) k) + 2 * waveSq k * |transfer (u t) k| := by
            have e : D k t = -(2 * ν * (waveSq k ^ 2 * modeE (u t) k)) - 2 * waveSq k * transfer (u t) k := by simp only [D]; ring
            rw [e]
            refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
            · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
            · rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
          linarith
      _ = (2 * ν + 1) * ∑ k ∈ S, waveSq k ^ 2 * modeE (u t) k + ∑ k ∈ S, modeE (nonlin (u t)) k := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C := by rw [hC]; gcongr
  have hInt : ∀ k, Integrable (D k) (volume.restrict (Ioc 0 T)) := fun k => by
    have := hDi k; rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at this
  have hsum : Summable fun k => ∫ t in Ioc 0 T, ‖D k t‖ := by
    refine summable_of_sum_le (c := ∫ _ in Ioc (0 : ℝ) T, C) (fun k => integral_nonneg fun t => norm_nonneg _) fun S => ?_
    rw [← integral_finsetSum S fun k _ => (hInt k).norm]
    refine setIntegral_mono_on (integrable_finsetSum S fun k _ => (hInt k).norm) (by simp) measurableSet_Ioc fun t ht => ?_
    exact hpart t (Ioc_subset_Icc_self ht) S
  have hmain := hasSum_integral_of_summable_integral_norm hInt hsum
  have hDs : ∀ t ∈ Ioc (0 : ℝ) T, HasSum (fun k => D k t) (-(2 * ν) * lapSq (u t) + 2 * stretching (u t)) := fun t ht => by
    have hc := Ioc_subset_Icc_self ht
    have a := (lap_split (hu.inHs t hc)).summable.hasSum.mul_left (-(2 * ν))
    have b := (stretching_survives (h3 t ht) (hdt t hc) (hrt t hc)).mul_left (-2)
    have e : -(2 * ν) * lapSq (u t) + 2 * stretching (u t) = -(2 * ν) * (∑' k, waveSq k ^ 2 * modeE (u t) k) + -2 * -stretching (u t) := by
      unfold lapSq; ring
    rw [e]
    exact (a.add b).congr_fun fun k => by simp only [D]; ring
  have hL : IntervalIntegrable (fun t => lapSq (u t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact lapSq_cont hu
  have hsm : IntegrableOn (fun t => -(2 * ν) * lapSq (u t) + 2 * stretching (u t)) (Ioc 0 T) volume := by
    have hme : AEStronglyMeasurable (fun t => -(2 * ν) * lapSq (u t) + 2 * stretching (u t)) (volume.restrict (Ioc 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset Mode)) (f := fun S t => ∑ k ∈ S, D k t)
        (fun S => (integrable_finsetSum S fun k _ => hInt k).aestronglyMeasurable) ?_
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => hDs t ht)
    refine Integrable.mono' (g := fun _ => C) (by simp) hme ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    refine le_of_tendsto (hDs t ht).norm (Filter.Eventually.of_forall fun S => ?_)
    exact (norm_sum_le _ _).trans (hpart t (Ioc_subset_Icc_self ht) S)
  have hSi : IntervalIntegrable (fun t => stretching (u t)) volume 0 T := by
    have a := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hsm).add (hL.const_mul (2 * ν))
    refine (a.const_mul (1 / 2)).congr fun t _ => ?_
    ring
  have hTm : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hg : ∀ t ∈ Icc (0 : ℝ) T, HasSum (fun k => waveSq k * modeE (u t) k) (gradSq (u t)) := fun t ht =>
    (h1_split (m (by norm_num) t ht) (m (by norm_num) t ht)).1.hasSum
  have hleft : HasSum (fun k => ∫ t in Ioc 0 T, D k t) (gradSq (u T) - gradSq u₀) := by
    have h0 := hg 0 h0m; rw [hu.initial] at h0
    have e : (fun k => ∫ t in Ioc 0 T, D k t) = fun k => waveSq k * modeE (u T) k - waveSq k * modeE u₀ k := by
      funext k; rw [← intervalIntegral.integral_of_le hT, hF]
    rw [e]; exact (hg T hTm).sub h0
  have hval := hmain.unique hleft
  have hcongr : ∫ t in Ioc 0 T, ∑' k, D k t = -(2 * ν) * (∫ t in (0 : ℝ)..T, lapSq (u t)) + 2 * ∫ t in (0 : ℝ)..T, stretching (u t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => (hDs t ht).tsum_eq, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_add (hL.const_mul _) (hSi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcongr] at hval
  exact ⟨hL, hSi, by linarith⟩

lemma lapSq_nn (f : Field) : 0 ≤ lapSq f := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)

theorem blind_iff {P : Type*} [DecidableEq P] (J : P → P) (hJ : ∀ p, J (J p) = p) (W : P → ℝ) :
    (∀ A : P → ℝ, A.support.Finite → (∀ p, A (J p) = -A p) → ∑' p, W p * A p = 0) ↔ ∀ p, W (J p) = W p := by
  constructor
  · intro h p
    by_cases hp : J p = p
    · rw [hp]
    · have hp' : p ≠ J p := fun e => hp e.symm
      have h1 := h (fun q => if q = p then 1 else if q = J p then -1 else 0)
        ((Set.toFinite {p, J p}).subset fun q hq => by
          by_contra hn
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
          exact hq (by simp [hn.1, hn.2]))
        (fun q => by
          by_cases a : q = p
          · subst a; simp [hp]
          · by_cases b : q = J p
            · subst b; simp [hJ, hp]
            · have c : J q ≠ p := fun e => b (by rw [← e, hJ])
              have d : J q ≠ J p := fun e => a (by rw [← hJ q, e, hJ])
              simp [a, b, c, d])
      rw [tsum_eq_sum (s := {p, J p}) (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; simp [hq.1, hq.2]), Finset.sum_pair hp'] at h1
      simp [hp] at h1; linarith
  · intro h A _ hA
    have e := (Function.Involutive.toPerm J hJ).tsum_eq fun p => W p * A p
    have e2 : ∑' p, W (J p) * A (J p) = -∑' p, W p * A p := by
      rw [← tsum_neg]; exact tsum_congr fun p => by rw [h, hA]; ring
    have e3 : ∑' p, W (J p) * A (J p) = ∑' p, W p * A p := e
    linarith

lemma vort_neg (f : Field) : vort (fun k a => -f k a) = fun k a => -vort f k a := by
  funext k a; fin_cases a <;> simp [vort] <;> ring

theorem stretching_reversed (f : Field) : stretching (fun k a => -f k a) = -stretching f := by
  have e : ∀ p, tri3 (vort fun k a => -f k a) (fun k a => -f k a) (vort fun k a => -f k a) p = -tri3 (vort f) f (vort f) p := by
    intro p; rw [vort_neg]; unfold tri3
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [star_neg, Fin.sum_univ_three]; ring
  unfold stretching; simp only [e, tsum_neg]; simp

theorem modeE_reversed (f : Field) (k : Mode) : modeE (fun k a => -f k a) k = modeE f k := by simp [modeE]

theorem modeE_origin (f : Field) (χ : Mode → ℂ) (h : ∀ k, ‖χ k‖ = 1) (k : Mode) :
    modeE (fun k a => χ k * f k a) k = modeE f k := by simp [modeE, h]

def triad (A : ℝ) (c : ℂ) : Field := fun k a =>
  if k = ![1, 0, 0] ∨ k = ![-1, 0, 0] then ![0, (A : ℂ), 0] a
  else if k = ![0, 1, 0] ∨ k = ![0, -1, 0] then ![0, 0, (A : ℂ)] a
  else if k = ![1, 1, 0] then ![0, 0, (A : ℂ) * c] a
  else if k = ![-1, -1, 0] then ![0, 0, (A : ℂ) * star c] a else 0

def six : Finset Mode := {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![1, 1, 0], ![-1, -1, 0]}

lemma triad_off {A : ℝ} {c : ℂ} {k : Mode} (h : k ∉ six) : triad A c k = 0 := by
  simp only [six, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  funext a; simp [triad, h]

lemma sum_six (F : Mode → ℝ) : ∑ k ∈ six, F k = F ![1, 0, 0] + F ![-1, 0, 0] + F ![0, 1, 0] + F ![0, -1, 0] + F ![1, 1, 0] + F ![-1, -1, 0] := by
  unfold six
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

lemma sum_sixC (F : Mode → ℂ) : ∑ k ∈ six, F k = F ![1, 0, 0] + F ![-1, 0, 0] + F ![0, 1, 0] + F ![0, -1, 0] + F ![1, 1, 0] + F ![-1, -1, 0] := by
  unfold six
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

theorem triad_div (A : ℝ) (c : ℂ) : DivFree (triad A c) := by
  intro k
  by_cases h : k ∈ six
  · simp only [six, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [triad, Fin.sum_univ_three]
  · simp [triad_off h]

theorem triad_real (A : ℝ) (c : ℂ) : IsRealField (triad A c) := by
  intro k
  by_cases h : k ∈ six
  · simp only [six, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (try intro a) <;> (try fin_cases a) <;> simp [triad]
  · have h' : -k ∉ six := fun hn => h (by
      simp only [six, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      have e : k = - -k := (neg_neg k).symm
      rcases hn with g | g | g | g | g | g <;> rw [e, g] <;> simp)
    simp [triad_off h, triad_off h']

theorem triad_smooth (A : ℝ) (c : ℂ) : (∀ r, InHs r (triad A c)) ∧ triad A c 0 = 0 ∧ ∀ k : Mode, k 2 ≠ 0 → triad A c k = 0 := by
  refine ⟨fun r a => summable_of_hasFiniteSupport (six.finite_toSet.subset fun k hk => ?_), triad_off (by decide), fun k hk => triad_off fun h => hk ?_⟩
  · by_contra h
    exact hk (by simp [triad_off (show k ∉ six from h)])
  · simp only [six, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem triad_energy (A : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (k : Mode) : modeE (triad A c) k = modeE (triad A 1) k := by
  unfold modeE
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold triad
  split_ifs <;> fin_cases a <;> simp [hc]

theorem triad_stretching (A : ℝ) (c : ℂ) : stretching (triad A c) = -(16 * π ^ 3 * A ^ 3 * c.im) := by
  have hv : ∀ k, k ∉ six → vort (triad A c) k = 0 := fun k h => by
    funext a; fin_cases a <;> simp [vort, triad_off h]
  have ht : ∑' p, tri3 (vort (triad A c)) (triad A c) (vort (triad A c)) p =
      ∑ k ∈ six, ∑ j ∈ six, tri3 (vort (triad A c)) (triad A c) (vort (triad A c)) (k, j) := by
    rw [← Finset.sum_product']
    refine tsum_eq_sum fun p hp => ?_
    rw [Finset.mem_product, not_and_or] at hp
    unfold tri3
    rcases hp with h | h <;> simp [hv _ h]
  unfold stretching
  rw [ht]
  simp only [sum_sixC]
  have z1 : (0 : Fin 1 → ℤ) = ![0] := by decide
  have z2 : (0 : Fin 2 → ℤ) = ![0, 0] := by decide
  simp [tri3, vort, triad, Fin.sum_univ_three, z1, z2]
  have hp : ((π : ℂ) ^ 2).re = π ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring_nf
  simp
  ring_nf
  exact Or.inl (Or.inl (by rw [hp]; ring))

theorem triad_laplacian (A : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : lapSq (triad A c) = 192 * π ^ 4 * A ^ 2 := by
  unfold lapSq
  rw [tsum_eq_sum (s := six) (fun k h => by simp [modeE, triad_off h]), sum_six]
  simp [modeE, triad, waveSq, modeSq, Fin.sum_univ_three, hc]
  ring

theorem separating_pair {ν A : ℝ} (hν : 0 < ν) (hA : 12 * π * ν < A) :
    (∀ k, modeE (triad A Complex.I) k = modeE (triad A (-Complex.I)) k) ∧
    stretching (triad A Complex.I) = -stretching (triad A (-Complex.I)) ∧
    -(2 * ν) * lapSq (triad A Complex.I) + 2 * stretching (triad A Complex.I) < 0 ∧
    0 < -(2 * ν) * lapSq (triad A (-Complex.I)) + 2 * stretching (triad A (-Complex.I)) := by
  have hp := Real.pi_pos
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have h1 : ‖Complex.I‖ = 1 := by simp
  have h2 : ‖-Complex.I‖ = 1 := by simp
  refine ⟨fun k => by rw [triad_energy A h1, triad_energy A h2], ?_, ?_, ?_⟩
  · rw [triad_stretching, triad_stretching]; simp
  · rw [triad_stretching, triad_laplacian A h1]; simp only [Complex.I_im]
    have : 0 < 2 * ν * (192 * π ^ 4 * A ^ 2) + 2 * (16 * π ^ 3 * A ^ 3) := by positivity
    linarith
  · rw [triad_stretching, triad_laplacian A h2]; simp only [Complex.neg_im, Complex.I_im]
    have : 0 < 32 * π ^ 3 * A ^ 2 * (A - 12 * π * ν) := by have := sub_pos.2 hA; positivity
    linarith

theorem energies_do_not_determine : ¬ ∃ R : (Mode → ℝ) → ℝ, ∀ f : Field, DivFree f → IsRealField f → stretching f = R (modeE f) := by
  rintro ⟨R, hR⟩
  have a := hR _ (triad_div 1 Complex.I) (triad_real 1 Complex.I)
  have b := hR _ (triad_div 1 (-Complex.I)) (triad_real 1 (-Complex.I))
  have e : modeE (triad 1 Complex.I) = modeE (triad 1 (-Complex.I)) := by
    funext k; rw [triad_energy 1 (by simp), triad_energy 1 (c := -Complex.I) (by simp)]
  rw [e, ← b, triad_stretching, triad_stretching] at a
  simp at a
  have := pow_pos Real.pi_pos 3
  linarith

theorem pair_is_reversal (A : ℝ) : ∃ χ : Mode → ℂ, (∀ j l, χ (j + l) = χ j * χ l) ∧ (∀ k, ‖χ k‖ = 1) ∧
    triad A (-Complex.I) = fun k a => χ k * -triad A Complex.I k a := by
  refine ⟨fun k => (-1 : ℂ) ^ (k 0 + k 1), fun j l => ?_, fun k => by simp, ?_⟩
  · rw [← zpow_add₀ (by norm_num)]; simp only [Pi.add_apply]; ring_nf
  · funext k a
    by_cases h : k ∈ six
    · simp only [six, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases a <;> simp [triad, zpow_neg]
    · simp [triad_off h]

theorem boundary_account {f : Field} (hf : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    ∫ s in Ioi (0 : ℝ), ∑' k, (if s < waveSq k then transfer f k else 0) = -stretching f := by
  have hS := stretching_survives hf hd hr
  have ei : ∀ k, (fun s : ℝ => if s < waveSq k then transfer f k else 0) = (Iio (waveSq k)).indicator fun _ => transfer f k := fun k => by
    funext s; simp [indicator, mem_Iio]
  have hset : ∀ k, Iio (waveSq k) ∩ Ioi (0 : ℝ) = Ioo 0 (waveSq k) := fun k => by ext s; simp [and_comm]
  have hv : ∀ (k : Mode) (c : ℝ), ∫ s in Ioi (0 : ℝ), (Iio (waveSq k)).indicator (fun _ => c) s = waveSq k * c := fun k c => by
    rw [MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]
    simp [Measure.real, waveSq_nn k]
  have hi : ∀ k, Integrable (fun s : ℝ => if s < waveSq k then transfer f k else 0) (volume.restrict (Ioi 0)) := fun k => by
    rw [ei, integrable_indicator_iff measurableSet_Iio, IntegrableOn, Measure.restrict_restrict measurableSet_Iio, hset]
    simp
  have hn : ∀ k, ∫ s in Ioi (0 : ℝ), ‖(if s < waveSq k then transfer f k else 0 : ℝ)‖ = |waveSq k * transfer f k| := fun k => by
    have e : (fun s : ℝ => ‖(if s < waveSq k then transfer f k else 0 : ℝ)‖) = (Iio (waveSq k)).indicator fun _ => |transfer f k| := by
      funext s; by_cases h : s < waveSq k <;> simp [indicator, h]
    rw [e, hv, abs_mul, abs_of_nonneg (waveSq_nn k)]
  have h := hasSum_integral_of_summable_integral_norm hi (by simpa only [hn] using hS.summable.abs)
  have hk : ∀ k, ∫ s in Ioi (0 : ℝ), (if s < waveSq k then transfer f k else 0 : ℝ) = waveSq k * transfer f k := fun k => by rw [ei, hv]
  simp only [hk] at h
  exact h.unique hS

end
end OpenObligations.Torus.Energy

#print axioms OpenObligations.Torus.Energy.stretching_survives
#print axioms OpenObligations.Torus.Energy.gradient_balance
#print axioms OpenObligations.Torus.Energy.separating_pair
#print axioms OpenObligations.Torus.Energy.energies_do_not_determine
#print axioms OpenObligations.Torus.Energy.boundary_account
