import E37P20_Mean_v1
import E35P4H

set_option autoImplicit false

open MeasureTheory Set Metric
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open scoped BigOperators Real

namespace E37P21

lemma summable_int_two_thirds : Summable (fun n : ℤ => (1 + (n:ℝ) ^ 2) ^ (-(2/3) : ℝ)) := by
  have h1 : Summable (fun n : ℤ => |(n:ℝ)| ^ (-(4/3) : ℝ)) := Real.summable_abs_int_rpow (by norm_num)
  have h2 : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn, add_zero]
    have hpos : (0:ℝ) < |(n:ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    have e : |(n:ℝ)| ^ (-(4/3) : ℝ) = ((n:ℝ) ^ 2) ^ (-(2/3) : ℝ) := by
      rw [← sq_abs, ← Real.rpow_natCast |(n:ℝ)| 2, ← Real.rpow_mul hpos.le]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (by rw [← sq_abs]; positivity) (by linarith) (by norm_num)

end E37P21

namespace E37P22

noncomputable def kap (k : Mode) : ℝ := Real.sqrt (waveSq k)
noncomputable def Af (f : Field) (k : Mode) : ℝ := ∑ i, ‖f k i‖
noncomputable def nrm (m : ℕ) (f : Field) : ℝ := ∑' k, kap k ^ m * Af f k
noncomputable def w4 (k : Mode) : ℝ := ((1 + modeSq k) ^ 2)⁻¹

lemma modeSq_nn (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma waveSq_nn (k : Mode) : 0 ≤ waveSq k := mul_nonneg (by positivity) (modeSq_nn k)
lemma kap_nn (k : Mode) : 0 ≤ kap k := Real.sqrt_nonneg _
lemma kap_sq (k : Mode) : kap k ^ 2 = waveSq k := Real.sq_sqrt (waveSq_nn k)
lemma Af_nn (f : Field) (k : Mode) : 0 ≤ Af f k := Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma nrm_nn (m : ℕ) (f : Field) : 0 ≤ nrm m f :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (kap_nn k) m) (Af_nn f k)

lemma kap_eq (k : Mode) : kap k = 2 * π * Real.sqrt (modeSq k) := by
  unfold kap waveSq
  rw [Real.sqrt_mul (by positivity), show (4 * π ^ 2 : ℝ) = (2 * π) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

lemma sqrt_modeSq_le_kap (k : Mode) : Real.sqrt (modeSq k) ≤ kap k := by
  rw [kap_eq]
  have h : 1 ≤ 2 * π := by have := Real.pi_gt_three; linarith
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h

noncomputable def kv (k : Mode) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => ((k i : ℤ) : ℝ)

lemma norm_kv (k : Mode) : ‖kv k‖ = Real.sqrt (modeSq k) := by
  rw [EuclideanSpace.norm_eq]
  unfold modeSq kv
  simp

lemma kap_add (p q : Mode) : kap (p + q) ≤ kap p + kap q := by
  rw [kap_eq, kap_eq, kap_eq, ← mul_add, ← norm_kv, ← norm_kv, ← norm_kv]
  have e : kv (p + q) = kv p + kv q := by
    ext i; simp [kv]
  rw [e]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma kap_pow_split (m : ℕ) (k p : Mode) : kap k ^ m ≤ 2 ^ m * (kap p ^ m + kap (k - p) ^ m) := by
  have h : kap k ≤ kap p + kap (k - p) := by
    have := kap_add p (k - p)
    rwa [add_sub_cancel] at this
  have h2 : kap p + kap (k - p) ≤ 2 * max (kap p) (kap (k - p)) := by
    have := le_max_left (kap p) (kap (k - p))
    have := le_max_right (kap p) (kap (k - p))
    linarith
  refine (pow_le_pow_left₀ (kap_nn k) (h.trans h2) m).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (kap p) (kap (k - p)) with hc | hc
  · rw [max_eq_right hc]
    exact le_add_of_nonneg_left (pow_nonneg (kap_nn _) m)
  · rw [max_eq_left hc]
    exact le_add_of_nonneg_right (pow_nonneg (kap_nn _) m)

lemma abs_k_le (k : Mode) (i : Fin 3) : |((k i : ℤ) : ℝ)| ≤ Real.sqrt (modeSq k) := by
  apply Real.abs_le_sqrt
  unfold modeSq
  exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma w4_nn (k : Mode) : 0 ≤ w4 k := by
  unfold w4; positivity

lemma w4_le_one (k : Mode) : w4 k ≤ 1 := by
  unfold w4
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have := modeSq_nn k; linarith

lemma summable_w4 : Summable w4 := by
  have hB : Summable (fun k : Mode => ∏ j : Fin 3, (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ)) :=
    E34P6K10.summable_pi_prod 3 (fun z : ℤ => (1 + (z:ℝ) ^ 2) ^ (-(2/3) : ℝ))
      (fun z => Real.rpow_nonneg (by positivity) _) E37P21.summable_int_two_thirds
  refine Summable.of_nonneg_of_le w4_nn (fun k => ?_) hB
  unfold w4
  set m : ℝ := 1 + modeSq k with hm
  have hm0 : 0 < m := by have := modeSq_nn k; linarith
  have hkj : ∀ j : Fin 3, 1 + (((k j : ℤ) : ℝ)) ^ 2 ≤ m := fun j => by
    rw [hm]; unfold modeSq
    have := Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
    linarith
  have h1 : ∀ j : Fin 3, m ^ (-(2/3) : ℝ) ≤ (1 + (((k j : ℤ) : ℝ)) ^ 2) ^ (-(2/3) : ℝ) := fun j =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (hkj j) (by norm_num)
  have h0 : 0 ≤ m ^ (-(2/3) : ℝ) := Real.rpow_nonneg hm0.le _
  have e : (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ)) * (m ^ (-(2/3) : ℝ)) = (m ^ 2)⁻¹ := by
    rw [← Real.rpow_add hm0, ← Real.rpow_add hm0, ← Real.rpow_natCast m 2, ← Real.rpow_neg hm0.le]
    norm_num
  rw [← e, Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul (h1 0) (h1 1) h0 (h0.trans (h1 0))) (h1 2) h0
    (mul_nonneg (h0.trans (h1 0)) (h0.trans (h1 1)))

lemma bnd_of {S : Set ℝ} {ψ : ℝ → Field}
    (h : ∀ q : ℝ, ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ j : Mode, weight q j * OpenObligations.Torus.Fidelity.Acomp (ψ t) j ≤ C)
    (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ k, kap k ^ m * Af (ψ t) k ≤ C * w4 k := by
  obtain ⟨C, hC, hb⟩ := h (m + 4)
  refine ⟨(2 * π) ^ m * C, by positivity, fun t ht k => ?_⟩
  set x : ℝ := 1 + modeSq k with hx
  have hx0 : 0 < x := by have := modeSq_nn k; linarith
  have hx1 : 1 ≤ x := by have := modeSq_nn k; linarith
  have hsq : Real.sqrt (modeSq k) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have hk : kap k ^ m ≤ (2 * π) ^ m * Real.sqrt x ^ m := by
    rw [kap_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq m) (by positivity)
  have hw : weight (m + 4) k = Real.sqrt x ^ m * x ^ 2 := by
    unfold weight
    rw [← hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1/2 : ℝ)) m, ← Real.rpow_mul hx0.le,
      ← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
    congr 1
    push_cast; ring
  have hb' : Real.sqrt x ^ m * x ^ 2 * Af (ψ t) k ≤ C := by
    rw [← hw]; exact hb t ht k
  unfold w4
  rw [← hx, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx0 2)]
  calc kap k ^ m * Af (ψ t) k * x ^ 2
      ≤ ((2 * π) ^ m * Real.sqrt x ^ m) * Af (ψ t) k * x ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Af_nn _ _)) (by positivity)
    _ = (2 * π) ^ m * (Real.sqrt x ^ m * x ^ 2 * Af (ψ t) k) := by ring
    _ ≤ (2 * π) ^ m * C := mul_le_mul_of_nonneg_left hb' (by positivity)

lemma reg_bnd {T : ℝ} {ψ : ℝ → Field} (h : E35P3R.Reg T ψ) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ k, kap k ^ m * Af (ψ t) k ≤ C * w4 k :=
  bnd_of h.1 m

lemma rdf_bnd {f : Field} (h : E35P4D.RDF f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k, kap k ^ m * Af f k ≤ C * w4 k := by
  have h' : ∀ q : ℝ, ∃ C, 0 ≤ C ∧ ∀ t ∈ ({0} : Set ℝ), ∀ j : Mode,
      weight q j * OpenObligations.Torus.Fidelity.Acomp ((fun _ : ℝ => f) t) j ≤ C := fun q => by
    obtain ⟨C, hC, hb⟩ := h q
    exact ⟨C, hC, fun _ _ j => hb j⟩
  obtain ⟨C, hC, hb⟩ := bnd_of h' m
  exact ⟨C, hC, hb 0 rfl⟩

lemma summable_kA {f : Field} (h : E35P4D.RDF f) (m : ℕ) : Summable (fun k => kap k ^ m * Af f k) := by
  obtain ⟨C, _, hb⟩ := rdf_bnd h m
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (kap_nn k) m) (Af_nn f k)) hb
    (summable_w4.mul_left C)

lemma summable_A {f : Field} (h : E35P4D.RDF f) : Summable (Af f) := by
  have := summable_kA h 0
  simpa using this

noncomputable def conv (h g : Mode → ℝ) (k : Mode) : ℝ := ∑' p, h p * g (k - p)

def convEquiv : Mode × Mode ≃ Mode × Mode where
  toFun x := (x.2, x.1 - x.2)
  invFun y := (y.1 + y.2, y.1)
  left_inv x := by simp
  right_inv y := by simp

lemma conv_facts {h g : Mode → ℝ} (h0 : ∀ k, 0 ≤ h k) (g0 : ∀ k, 0 ≤ g k) (hh : Summable h) (hg : Summable g) :
    (∀ k, Summable fun p => h p * g (k - p)) ∧ Summable (conv h g) ∧ ∑' k, conv h g k = (∑' k, h k) * ∑' k, g k := by
  have hprod : Summable (fun y : Mode × Mode => h y.1 * g y.2) := hh.mul_of_nonneg hg h0 g0
  have hs : Summable (fun x : Mode × Mode => h x.2 * g (x.1 - x.2)) := convEquiv.summable_iff.2 hprod
  refine ⟨fun k => hs.prod_factor k, hs.prod, ?_⟩
  unfold conv
  rw [← hs.tsum_prod, hh.tsum_mul_tsum hg hprod]
  exact convEquiv.tsum_eq (fun y : Mode × Mode => h y.1 * g y.2)

lemma summable_nterm {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (k : Mode) :
    Summable fun p => Af f p * (kap (k - p) * Af g (k - p)) := by
  have hg1 : Summable (fun q => kap q * Af g q) := by simpa using summable_kA hg 1
  exact (conv_facts (Af_nn f) (fun q => mul_nonneg (kap_nn q) (Af_nn g q)) (summable_A hf) hg1).1 k

lemma norm_dot_le (f : Field) (k p : Mode) : ‖∑ i, f p i * (((k - p) i : ℤ) : ℂ)‖ ≤ Af f p * Real.sqrt (modeSq (k - p)) := by
  refine (norm_sum_le _ _).trans ?_
  unfold Af
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (abs_k_le _ i) (norm_nonneg _)

lemma norm_two_pi_I : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_two]

lemma Af_nl2_le {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (k : Mode) :
    Af (nonlin2 f g) k ≤ conv (Af f) (fun q => kap q * Af g q) k := by
  have hs := summable_nterm hf hg k
  have hb : ∀ a p, ‖(∑ i, f p i * (((k - p) i : ℤ) : ℂ)) * g (k - p) a‖
      ≤ Af f p * (Real.sqrt (modeSq (k - p)) * ‖g (k - p) a‖) := by
    intro a p
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_dot_le f k p) (norm_nonneg _)
  have hsa : ∀ a, Summable (fun p => Af f p * (kap (k - p) * ‖g (k - p) a‖)) := by
    intro a
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Af_nn _ _) (mul_nonneg (kap_nn _) (norm_nonneg _)))
      (fun p => ?_) hs
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (kap_nn _)) (Af_nn _ _)
    exact Finset.single_le_sum (f := fun i => ‖g (k - p) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have ha : ∀ a, ‖nonlin2 f g k a‖ ≤ ∑' p, Af f p * (kap (k - p) * ‖g (k - p) a‖) := by
    intro a
    have hsb : Summable (fun p => Af f p * (Real.sqrt (modeSq (k - p)) * ‖g (k - p) a‖)) :=
      Summable.of_nonneg_of_le (fun p => mul_nonneg (Af_nn _ _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
        (fun p => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_modeSq_le_kap _) (norm_nonneg _))
          (Af_nn _ _)) (hsa a)
    have hsn : Summable (fun p => ‖(∑ i, f p i * (((k - p) i : ℤ) : ℂ)) * g (k - p) a‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb a) hsb
    have h1 : ‖OpenObligations.Torus.Fidelity.Nform k a f g‖
        ≤ ∑' p, Af f p * (Real.sqrt (modeSq (k - p)) * ‖g (k - p) a‖) :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (hb a) hsb)
    show ‖2 * (π:ℂ) * Complex.I * OpenObligations.Torus.Fidelity.Nform k a f g‖ ≤ _
    rw [norm_mul, norm_two_pi_I]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [kap_eq]; ring
  unfold Af conv
  refine (Finset.sum_le_sum fun a _ => ha a).trans (le_of_eq ?_)
  rw [← Summable.tsum_finsetSum (fun a _ => hsa a)]
  refine tsum_congr fun p => ?_
  unfold Af
  simp only [Finset.mul_sum]

lemma Af_nl2_le_div {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (hd : DivFree f) (k : Mode) :
    Af (nonlin2 f g) k ≤ kap k * conv (Af f) (Af g) k := by
  have hs : Summable (fun p => Af f p * Af g (k - p)) := (conv_facts (Af_nn f) (Af_nn g) (summable_A hf) (summable_A hg)).1 k
  have hdot : ∀ p, (∑ i, f p i * (((k - p) i : ℤ) : ℂ)) = ∑ i, f p i * ((k i : ℤ) : ℂ) := by
    intro p
    have h0 : ∑ i, ((p i : ℤ) : ℂ) * f p i = 0 := hd p
    have e : ∀ i, f p i * (((k - p) i : ℤ) : ℂ) = f p i * ((k i : ℤ) : ℂ) - ((p i : ℤ) : ℂ) * f p i := by
      intro i; rw [Pi.sub_apply, Int.cast_sub]; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, h0, sub_zero]
  have hdn : ∀ p, ‖∑ i, f p i * (((k - p) i : ℤ) : ℂ)‖ ≤ Af f p * Real.sqrt (modeSq k) := by
    intro p
    rw [hdot]
    refine (norm_sum_le _ _).trans ?_
    unfold Af
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (abs_k_le _ i) (norm_nonneg _)
  have hsa : ∀ a, Summable (fun p => Af f p * ‖g (k - p) a‖) := by
    intro a
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Af_nn _ _) (norm_nonneg _)) (fun p => ?_) hs
    refine mul_le_mul_of_nonneg_left ?_ (Af_nn _ _)
    exact Finset.single_le_sum (f := fun i => ‖g (k - p) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have ha : ∀ a, ‖nonlin2 f g k a‖ ≤ kap k * ∑' p, Af f p * ‖g (k - p) a‖ := by
    intro a
    have hb : ∀ p, ‖(∑ i, f p i * (((k - p) i : ℤ) : ℂ)) * g (k - p) a‖
        ≤ Real.sqrt (modeSq k) * (Af f p * ‖g (k - p) a‖) := by
      intro p
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (hdn p) (norm_nonneg _)).trans (le_of_eq (by ring))
    have hsb := (hsa a).mul_left (Real.sqrt (modeSq k))
    have hsn : Summable (fun p => ‖(∑ i, f p i * (((k - p) i : ℤ) : ℂ)) * g (k - p) a‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsb
    have h1 : ‖OpenObligations.Torus.Fidelity.Nform k a f g‖
        ≤ ∑' p, Real.sqrt (modeSq k) * (Af f p * ‖g (k - p) a‖) :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hsb)
    show ‖2 * (π:ℂ) * Complex.I * OpenObligations.Torus.Fidelity.Nform k a f g‖ ≤ _
    rw [norm_mul, norm_two_pi_I]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [tsum_mul_left, kap_eq]; ring
  unfold Af conv
  refine (Finset.sum_le_sum fun a _ => ha a).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun a _ => hsa a)]
  congr 1
  refine tsum_congr fun p => ?_
  unfold Af
  rw [Finset.mul_sum]

lemma conv_nn {h g : Mode → ℝ} (h0 : ∀ k, 0 ≤ h k) (g0 : ∀ k, 0 ≤ g k) (k : Mode) : 0 ≤ conv h g k :=
  tsum_nonneg fun _ => mul_nonneg (h0 _) (g0 _)

lemma sum_split {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (m r : ℕ) (F : Mode → ℝ) (F0 : ∀ k, 0 ≤ F k)
    (hF : ∀ k, F k ≤ conv (Af f) (fun q => kap q ^ r * Af g q) k) :
    Summable (fun k => kap k ^ m * F k) ∧
      ∑' k, kap k ^ m * F k ≤ 2 ^ m * (nrm m f * nrm r g + nrm 0 f * nrm (m + r) g) := by
  set h1 : Mode → ℝ := fun p => kap p ^ m * Af f p with e1
  set g1 : Mode → ℝ := fun q => kap q ^ r * Af g q with e2
  set g2 : Mode → ℝ := fun q => kap q ^ (m + r) * Af g q with e3
  have n1 : ∀ k, 0 ≤ h1 k := fun k => mul_nonneg (pow_nonneg (kap_nn k) m) (Af_nn f k)
  have n2 : ∀ k, 0 ≤ g1 k := fun k => mul_nonneg (pow_nonneg (kap_nn k) r) (Af_nn g k)
  have n3 : ∀ k, 0 ≤ g2 k := fun k => mul_nonneg (pow_nonneg (kap_nn k) _) (Af_nn g k)
  have c1 := conv_facts n1 n2 (summable_kA hf m) (summable_kA hg r)
  have c2 := conv_facts (Af_nn f) n3 (summable_A hf) (summable_kA hg (m + r))
  have c0 := conv_facts (Af_nn f) n2 (summable_A hf) (summable_kA hg r)
  have hb : ∀ k, kap k ^ m * F k ≤ 2 ^ m * (conv h1 g1 k + conv (Af f) g2 k) := by
    intro k
    refine (mul_le_mul_of_nonneg_left (hF k) (pow_nonneg (kap_nn k) m)).trans ?_
    unfold conv
    rw [← tsum_mul_left, ← (c1.1 k).tsum_add (c2.1 k), ← tsum_mul_left]
    refine ((c0.1 k).mul_left _).tsum_le_tsum (fun p => ?_) (((c1.1 k).add (c2.1 k)).mul_left _)
    have h := kap_pow_split m k p
    refine (mul_le_mul_of_nonneg_right h (mul_nonneg (Af_nn f p) (n2 _))).trans (le_of_eq ?_)
    simp only [e1, e2, e3, pow_add]
    ring
  have hsum : Summable (fun k => 2 ^ m * (conv h1 g1 k + conv (Af f) g2 k)) := (c1.2.1.add c2.2.1).mul_left _
  have hsF : Summable (fun k => kap k ^ m * F k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (kap_nn k) m) (F0 k)) hb hsum
  refine ⟨hsF, (hsF.tsum_le_tsum hb hsum).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, c1.2.1.tsum_add c2.2.1, c1.2.2, c2.2.2]
  unfold nrm
  simp only [pow_zero, one_mul, e1, e2, e3]

lemma nrm_nl2 {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (m : ℕ) :
    Summable (fun k => kap k ^ m * Af (nonlin2 f g) k) ∧
      nrm m (nonlin2 f g) ≤ 2 ^ m * (nrm m f * nrm 1 g + nrm 0 f * nrm (m + 1) g) :=
  sum_split hf hg m 1 (Af (nonlin2 f g)) (Af_nn _) (fun k => by simpa using Af_nl2_le hf hg k)

noncomputable def lapF (f : Field) : Field := fun k a => -((waveSq k : ℝ) : ℂ) * f k a
noncomputable def dspF (i : Fin 3) (f : Field) : Field := fun k a => (2 * π * Complex.I * ((k i : ℤ) : ℂ)) * f k a
noncomputable def presF (f : Field) : Field := fun k a =>
  if a = 0 then -(∑ i, ((k i : ℤ) : ℂ) * f k i) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ)) else 0

lemma Af_leray_le (f : Field) (k : Mode) : Af (lerayField f) k ≤ 4 * Af f k := by
  by_cases hk : k = 0
  · have : Af (lerayField f) k = 0 := by
      unfold Af lerayField leray
      simp [hk]
    rw [this]; exact mul_nonneg (by norm_num) (Af_nn _ _)
  have hm : 0 < modeSq k := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have h1 : (((k i : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hi
    refine lt_of_lt_of_le (by positivity : (0:ℝ) < (((k i : ℤ) : ℝ)) ^ 2) ?_
    exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h : ∀ a, ‖lerayField f k a‖ ≤ ‖f k a‖ + Af f k := by
    intro a
    have e : lerayField f k a = f k a - (∑ i, ((k i : ℤ) : ℂ) * f k i) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ) := by
      unfold lerayField leray
      rw [if_neg hk]
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have h1 : ‖∑ i, ((k i : ℤ) : ℂ) * f k i‖ ≤ Real.sqrt (modeSq k) * Af f k := by
      refine (norm_sum_le _ _).trans ?_
      unfold Af
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (abs_k_le _ i) (norm_nonneg _)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, Complex.norm_intCast]
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    refine (mul_le_mul h1 (abs_k_le k a) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Af_nn _ _))).trans
      (le_of_eq ?_)
    have := Real.mul_self_sqrt hm.le
    calc Real.sqrt (modeSq k) * Af f k * Real.sqrt (modeSq k)
        = Af f k * (Real.sqrt (modeSq k) * Real.sqrt (modeSq k)) := by ring
      _ = Af f k * modeSq k := by rw [this]
  have : Af (lerayField f) k ≤ ∑ a, (‖f k a‖ + Af f k) := Finset.sum_le_sum fun a _ => h a
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold Af
  ring

lemma Af_pres_le {f : Field} (k : Mode) (c : ℝ) (hc : 0 ≤ c) (h : Af f k ≤ kap k * c) : Af (presF f) k ≤ c := by
  have e : Af (presF f) k = ‖-(∑ i, ((k i : ℤ) : ℂ) * f k i) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ))‖ := by
    unfold Af presF
    rw [Fin.sum_univ_three]
    simp
  rw [e]
  by_cases hk : k = 0
  · subst hk
    simpa using hc
  have hm : 0 < modeSq k := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have h1 : (((k i : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hi
    refine lt_of_lt_of_le (by positivity : (0:ℝ) < (((k i : ℤ) : ℝ)) ^ 2) ?_
    exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : ‖∑ i, ((k i : ℤ) : ℂ) * f k i‖ ≤ Real.sqrt (modeSq k) * Af f k := by
    refine (norm_sum_le _ _).trans ?_
    unfold Af
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (abs_k_le _ i) (norm_nonneg _)
  rw [norm_div, norm_neg, norm_mul, norm_two_pi_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [kap_eq]
  have := Real.mul_self_sqrt hm.le
  calc Real.sqrt (modeSq k) * (2 * π * Real.sqrt (modeSq k) * c)
      = c * (2 * π * (Real.sqrt (modeSq k) * Real.sqrt (modeSq k))) := by ring
    _ = c * (2 * π * modeSq k) := by rw [this]

lemma nrm_pres {f g : Field} (hf : E35P4D.RDF f) (hg : E35P4D.RDF g) (hd : DivFree f) (m : ℕ) :
    Summable (fun k => kap k ^ m * Af (presF (nonlin2 f g)) k) ∧
      nrm m (presF (nonlin2 f g)) ≤ 2 ^ m * (nrm m f * nrm 0 g + nrm 0 f * nrm m g) := by
  have h := sum_split hf hg m 0 (Af (presF (nonlin2 f g))) (Af_nn _) (fun k => by
    have := Af_pres_le (f := nonlin2 f g) k (conv (Af f) (Af g) k) (conv_nn (Af_nn f) (Af_nn g) k)
      (Af_nl2_le_div hf hg hd k)
    simpa using this)
  simpa [nrm] using h

lemma weight_two (k : Mode) : weight 2 k = 1 + modeSq k := by
  unfold weight; norm_num
lemma weight_zero (k : Mode) : weight 0 k = 1 := by
  unfold weight; norm_num

noncomputable def Ac (c : ℂ) : Mode → Fin 3 → Fin 3 → ℂ := fun _ a i => if i = a then c else 0
noncomputable def Alap : Mode → Fin 3 → Fin 3 → ℂ := fun k a i => if i = a then -((waveSq k : ℝ) : ℂ) else 0
noncomputable def Adsp (j : Fin 3) : Mode → Fin 3 → Fin 3 → ℂ :=
  fun k a i => if i = a then 2 * π * Complex.I * ((k j : ℤ) : ℂ) else 0
noncomputable def Apres : Mode → Fin 3 → Fin 3 → ℂ := fun k a i =>
  if a = 0 then -((k i : ℤ) : ℂ) / (2 * π * Complex.I * ((modeSq k : ℝ) : ℂ)) else 0
noncomputable def Aleray : Mode → Fin 3 → Fin 3 → ℂ := fun k a i =>
  if k = 0 then 0 else (if i = a then 1 else 0) - ((k i : ℤ) : ℂ) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ)

lemma mult_Ac (c : ℂ) (f : Field) : E35P3R.Mult (Ac c) f = fun k a => c * f k a := by
  funext k a; simp [E35P3R.Mult, Ac]
lemma mult_lap (f : Field) : E35P3R.Mult Alap f = lapF f := by
  funext k a; simp [E35P3R.Mult, Alap, lapF]
lemma mult_dsp (j : Fin 3) (f : Field) : E35P3R.Mult (Adsp j) f = dspF j f := by
  funext k a; simp [E35P3R.Mult, Adsp, dspF]
lemma mult_pres (f : Field) : E35P3R.Mult Apres f = presF f := by
  funext k a
  unfold E35P3R.Mult Apres presF
  by_cases ha : a = 0
  · simp only [ha, if_true]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [ha]
lemma mult_leray (f : Field) : E35P3R.Mult Aleray f = lerayField f := by
  funext k a
  unfold E35P3R.Mult Aleray lerayField leray
  by_cases hk : k = 0
  · simp [hk]
  · simp only [if_neg hk]
    have e : ∀ i, ((if i = a then (1:ℂ) else 0) - ((k i : ℤ) : ℂ) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ)) * f k i
        = (if i = a then f k i else 0) - (((k i : ℤ) : ℂ) * f k i) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ) := by
      intro i; split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a (fun i => f k i), ← Finset.sum_mul,
      ← Finset.sum_div]
    simp

lemma diffN_Ac {T : ℝ} (c : ℂ) (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t k a => c * ψ t k a := by
  have := E35P3R.diffN_mult T (Ac c) ‖c‖ 0 (norm_nonneg _) (fun k a i => by
    rw [weight_zero, mul_one]; unfold Ac; split_ifs <;> simp) n h
  simpa only [mult_Ac] using this

lemma diffN_lap {T : ℝ} (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t => lapF (ψ t) := by
  have := E35P3R.diffN_mult T Alap (4 * π ^ 2) 2 (by positivity) (fun k a i => by
    rw [weight_two]; unfold Alap
    split_ifs
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (waveSq_nn k)]
      unfold waveSq
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (by have := modeSq_nn k; linarith)) n h
  simpa only [mult_lap] using this

lemma diffN_dsp {T : ℝ} (j : Fin 3) (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t => dspF j (ψ t) := by
  have := E35P3R.diffN_mult T (Adsp j) (2 * π) 2 (by positivity) (fun k a i => by
    rw [weight_two]; unfold Adsp
    split_ifs
    · rw [norm_mul, norm_two_pi_I, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_k_le k j).trans ?_
      have h0 := modeSq_nn k
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (by have := modeSq_nn k; linarith)) n h
  simpa only [mult_dsp] using this

lemma diffN_pres {T : ℝ} (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t => presF (ψ t) := by
  have := E35P3R.diffN_mult T Apres 1 0 zero_le_one (fun k a i => by
    rw [weight_zero, mul_one]; unfold Apres
    split_ifs
    · by_cases hk : k = 0
      · subst hk; simp
      have hm : 0 < modeSq k := by
        obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
        have h1 : (((k l : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hl
        refine lt_of_lt_of_le (by positivity : (0:ℝ) < (((k l : ℤ) : ℝ)) ^ 2) ?_
        exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
      have h1 : Real.sqrt (modeSq k) ≤ modeSq k := by
        have h2 : 1 ≤ modeSq k := by
          obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
          have h3 : (1:ℤ) ≤ (k l) ^ 2 := by
            have := sq_pos_of_ne_zero (a := k l) hl
            omega
          refine le_trans ?_ (Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
          exact_mod_cast h3
        rw [Real.sqrt_le_left hm.le]
        nlinarith
      rw [norm_div, norm_neg, norm_mul, norm_two_pi_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
        Complex.norm_intCast, div_le_one (by positivity)]
      refine (abs_k_le k i).trans (h1.trans ?_)
      exact le_mul_of_one_le_left hm.le (by have := Real.pi_gt_three; linarith)
    · simp) n h
  simpa only [mult_pres] using this

lemma diffN_leray {T : ℝ} (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t => lerayField (ψ t) := by
  have := E35P3R.diffN_mult T Aleray 2 0 (by norm_num) (fun k a i => by
    rw [weight_zero, mul_one]; unfold Aleray
    split_ifs with hk hi
    · simp
    all_goals
      have hm : 0 < modeSq k := by
        obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
        have h1 : (((k l : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hl
        refine lt_of_lt_of_le (by positivity : (0:ℝ) < (((k l : ℤ) : ℝ)) ^ 2) ?_
        exact Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
      have h2 : ‖((k i : ℤ) : ℂ) / ((modeSq k : ℝ) : ℂ) * ((k a : ℤ) : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, Complex.norm_intCast,
          Complex.norm_intCast, div_mul_eq_mul_div, div_le_one hm]
        refine (mul_le_mul (abs_k_le k i) (abs_k_le k a) (abs_nonneg _) (Real.sqrt_nonneg _)).trans
          (le_of_eq (Real.mul_self_sqrt hm.le))
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖(1:ℂ)‖ = 1 := norm_one
      have h4 : ‖(0:ℂ)‖ = 0 := norm_zero
      linarith) n h
  simpa only [mult_leray] using this

lemma hasDeriv_tsum_Icc {ι : Type*} [Countable ι] {T : ℝ} (hT : 0 < T) (g g' : ι → ℝ → ℂ) (u : ι → ℝ)
    (hu : Summable u) (hd : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (g i) (g' i t) (Icc 0 T) t)
    (hc : ∀ i, ContinuousOn (g' i) (Icc 0 T)) (hb : ∀ i, ∀ t ∈ Icc 0 T, ‖g' i t‖ ≤ u i)
    (hs : ∀ t ∈ Icc 0 T, Summable (fun i => g i t)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ∑' i, g i s) (∑' i, g' i t) (Icc 0 T) t := by
  intro t ht
  set p : ℝ → ℝ := fun r => (projIcc 0 T hT.le r : ℝ) with hp
  have hpc : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : ∀ r, p r ∈ Icc 0 T := fun r => (projIcc 0 T hT.le r).2
  have hpid : ∀ r ∈ Icc 0 T, p r = r := fun r hr => by rw [hp]; simp [projIcc_of_mem hT.le hr]
  have hGc : ∀ i, Continuous (fun r => g' i (p r)) := fun i => (hc i).comp_continuous hpc hpm
  set G : ℝ → ℂ := fun r => ∑' i, g' i (p r) with hG
  have hGcont : Continuous G := continuous_tsum hGc hu (fun i r => hb i _ (hpm r))
  have hint : ∀ s ∈ Icc 0 T, (∑' i, g i s) = (∑' i, g i 0) + ∫ r in (0:ℝ)..s, G r := by
    intro s hs'
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hterm : ∀ i, g i s - g i 0 = ∫ r in (0:ℝ)..s, g' i (p r) := by
      intro i
      have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs'.2
      have hcont : ContinuousOn (g i) (Icc 0 s) := fun r hr =>
        (hd i r (hsub hr)).continuousWithinAt.mono hsub
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs'.1 hcont
        (f' := fun r => g' i (p r)) (fun r hr => by
          have hr' : r ∈ Icc 0 T := hsub ⟨hr.1.le, hr.2.le⟩
          have hrT : r < T := lt_of_lt_of_le hr.2 hs'.2
          rw [hpid r hr']
          exact (hd i r hr').hasDerivAt (Icc_mem_nhds hr.1 hrT))
        ((hGc i).intervalIntegrable _ _)
      exact h1.symm
    have hsum : HasSum (fun i => ∫ r in (0:ℝ)..s, g' i (p r)) (∫ r in (0:ℝ)..s, G r) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => u i)
        (fun i => (hGc i).aestronglyMeasurable) (fun i => ?_) ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun r _ => hb i _ (hpm r)
      · exact Filter.Eventually.of_forall fun _ _ => hu
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun r _ => ?_
        exact (Summable.of_norm_bounded hu (fun i => hb i _ (hpm r))).hasSum
    have h2 := ((hs s hs').hasSum.sub (hs 0 h0).hasSum)
    have h3 : HasSum (fun i => g i s - g i 0) (∫ r in (0:ℝ)..s, G r) := by
      simp_rw [hterm]; exact hsum
    rw [← h2.unique h3]; ring
  have hder : HasDerivAt (fun s => (∑' i, g i 0) + ∫ r in (0:ℝ)..s, G r) (G t) t :=
    ((hGcont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hGt : G t = ∑' i, g' i t := by
    rw [hG]; simp only [hpid t ht]
  rw [← hGt]
  exact hder.hasDerivWithinAt.congr (fun s hs' => hint s hs') (hint t ht)

lemma derivOK_mult {T : ℝ} (A : Mode → Fin 3 → Fin 3 → ℂ) {ψ ψ' : ℝ → Field} (h : E35P3R.DerivOK T ψ ψ') :
    E35P3R.DerivOK T (fun t => E35P3R.Mult A (ψ t)) (fun t => E35P3R.Mult A (ψ' t)) := by
  intro j a t ht
  exact HasDerivWithinAt.fun_sum fun i _ => (h j i t ht).const_mul _

lemma norm_le_Af (f : Field) (k : Mode) (a : Fin 3) : ‖f k a‖ ≤ Af f k :=
  Finset.single_le_sum (f := fun i => ‖f k i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

lemma derivOK_nl2 {T : ℝ} (hT : 0 < T) {f f' g g' : ℝ → Field} (hf : E35P3R.Reg T f) (hf' : E35P3R.Reg T f')
    (hg : E35P3R.Reg T g) (hg' : E35P3R.Reg T g') (df : E35P3R.DerivOK T f f') (dg : E35P3R.DerivOK T g g') :
    E35P3R.DerivOK T (fun t => nonlin2 (f t) (g t)) (fun t => nonlin2 (f' t) (g t) + nonlin2 (f t) (g' t)) := by
  intro k α t ht
  obtain ⟨Cf, Cf0, bf⟩ := reg_bnd hf 0
  obtain ⟨Cf', Cf'0, bf'⟩ := reg_bnd hf' 0
  obtain ⟨Cg, Cg0, bg⟩ := reg_bnd hg 1
  obtain ⟨Cg', Cg'0, bg'⟩ := reg_bnd hg' 1
  have gb : ∀ (h : ℝ → Field) (C : ℝ), 0 ≤ C → (∀ t ∈ Icc 0 T, ∀ k, kap k ^ 1 * Af (h t) k ≤ C * w4 k) →
      ∀ t ∈ Icc 0 T, ∀ q, Real.sqrt (modeSq q) * ‖h t q α‖ ≤ C := by
    intro h C C0 b s hs q
    have h1 := b s hs q
    rw [pow_one] at h1
    refine le_trans (mul_le_mul (sqrt_modeSq_le_kap q) (norm_le_Af _ _ _) (norm_nonneg _) (kap_nn _)) (h1.trans ?_)
    exact mul_le_of_le_one_right C0 (w4_le_one q)
  have tb : ∀ (h l : ℝ → Field) (C D : ℝ), 0 ≤ D → (∀ t ∈ Icc 0 T, ∀ k, kap k ^ 0 * Af (h t) k ≤ C * w4 k) →
      (∀ t ∈ Icc 0 T, ∀ q, Real.sqrt (modeSq q) * ‖l t q α‖ ≤ D) → ∀ s ∈ Icc 0 T, ∀ p,
      ‖(∑ i, h s p i * (((k - p) i : ℤ) : ℂ)) * l s (k - p) α‖ ≤ C * D * w4 p := by
    intro h l C D D0 bh bl s hs p
    have h1 := bh s hs p
    rw [pow_zero, one_mul] at h1
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (norm_dot_le (h s) k p) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul h1 (bl s hs (k - p)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      ((Af_nn _ _).trans h1)).trans (le_of_eq (by ring))
  set term : (ℝ → Field) → (ℝ → Field) → Mode → ℝ → ℂ := fun h l p s =>
    (∑ i, h s p i * (((k - p) i : ℤ) : ℂ)) * l s (k - p) α with hterm
  have B1 := tb f' g Cf' Cg Cg0 bf' (gb g Cg Cg0 bg)
  have B2 := tb f g' Cf Cg' Cg'0 bf (gb g' Cg' Cg'0 bg')
  have B0 := tb f g Cf Cg Cg0 bf (gb g Cg Cg0 bg)
  have S0 : ∀ s ∈ Icc 0 T, Summable (fun p => term f g p s) := fun s hs =>
    Summable.of_norm_bounded (summable_w4.mul_left _) (B0 s hs)
  have S1 : Summable (fun p => term f' g p t) := Summable.of_norm_bounded (summable_w4.mul_left _) (B1 t ht)
  have S2 : Summable (fun p => term f g' p t) := Summable.of_norm_bounded (summable_w4.mul_left _) (B2 t ht)
  have hmain := hasDeriv_tsum_Icc hT (fun p s => term f g p s) (fun p s => term f' g p s + term f g' p s)
    (fun p => (Cf' * Cg + Cf * Cg') * w4 p) (summable_w4.mul_left _)
    (fun p s hs => by
      have h1 : HasDerivWithinAt (fun s => ∑ i, f s p i * (((k - p) i : ℤ) : ℂ))
          (∑ i, f' s p i * (((k - p) i : ℤ) : ℂ)) (Icc 0 T) s :=
        HasDerivWithinAt.fun_sum fun i _ => (df p i s hs).mul_const _
      exact h1.mul (dg (k - p) α s hs))
    (fun p => by
      have c1 : ∀ (h : ℝ → Field), E35P3R.Reg T h → ContinuousOn (fun s => ∑ i, h s p i * (((k - p) i : ℤ) : ℂ)) (Icc 0 T) :=
        fun h hh => continuousOn_finsetSum _ fun i _ => (hh.2 p i).mul continuousOn_const
      exact ((c1 f' hf').mul (hg.2 _ _)).add ((c1 f hf).mul (hg'.2 _ _)))
    (fun p s hs => by
      refine (norm_add_le _ _).trans ((add_le_add (B1 s hs p) (B2 s hs p)).trans (le_of_eq (by ring))))
    S0 t ht
  have e : (nonlin2 (f' t) (g t) + nonlin2 (f t) (g' t)) k α
      = 2 * (π:ℂ) * Complex.I * ∑' p, (term f' g p t + term f g' p t) := by
    rw [S1.tsum_add S2, mul_add]
    rfl
  show HasDerivWithinAt (fun s => nonlin2 (f s) (g s) k α) ((nonlin2 (f' t) (g t) + nonlin2 (f t) (g' t)) k α) (Icc 0 T) t
  rw [e]
  exact hmain.const_mul _

noncomputable def D (ν : ℝ) (u : ℝ → Field) : ℕ → ℝ → Field
  | 0 => u
  | j + 1 => fun t k a => (ν:ℂ) * lapF (D ν u j t) k a
      - lerayField (fun k a => ∑ i : Fin (j + 1), (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a) k a
  termination_by j => j
  decreasing_by all_goals omega

noncomputable def NL (ν : ℝ) (u : ℝ → Field) (j : ℕ) (t : ℝ) : Field :=
  fun k a => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a

lemma D_zero (ν : ℝ) (u : ℝ → Field) : D ν u 0 = u := by rw [D]

lemma D_succ (ν : ℝ) (u : ℝ → Field) (j : ℕ) (t : ℝ) :
    D ν u (j + 1) t = fun k a => (ν:ℂ) * lapF (D ν u j t) k a - lerayField (NL ν u j t) k a := by
  rw [D]
  beta_reduce
  have e : (fun k a => ∑ i : Fin (j + 1), (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a)
      = NL ν u j t := by
    funext k a
    exact Fin.sum_univ_eq_sum_range (fun i => (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a) (j + 1)
  rw [e]

lemma diffN_sum {T : ℝ} (n : ℕ) {ι : Type*} (s : Finset ι) (ψ : ι → ℝ → Field) (z : ℝ → Field)
    (hz : E35P3R.DiffN T n z) (h : ∀ i ∈ s, E35P3R.DiffN T n (ψ i)) :
    E35P3R.DiffN T n fun t k a => ∑ i ∈ s, ψ i t k a := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 := diffN_Ac (T := T) 0 n hz
    have e : (fun (t : ℝ) (k : Mode) (a : Fin 3) => ∑ i ∈ (∅ : Finset ι), ψ i t k a)
        = fun t k a => (0:ℂ) * z t k a := by
      funext t k a; simp
    rw [e]; exact h0
  | insert i s hi ih =>
    have h1 := E35P3R.diffN_add T n (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have e : (fun (t : ℝ) (k : Mode) (a : Fin 3) => ∑ j ∈ insert i s, ψ j t k a)
        = fun t => ψ i t + (fun k a => ∑ j ∈ s, ψ j t k a) := by
      funext t k a
      rw [Finset.sum_insert hi]; rfl
    rw [e]; exact h1

section Tower
variable {ν T : ℝ} {u : ℝ → Field}

lemma diffN_NL (hT : 0 ≤ T) (j n : ℕ) (h : ∀ i ≤ j, E35P3R.DiffN T n (D ν u i)) :
    E35P3R.DiffN T n (NL ν u j) := by
  have h0 : E35P3R.DiffN T n (D ν u 0) := h 0 (Nat.zero_le _)
  exact diffN_sum n _ (fun i t k a => (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a) _ h0
    (fun i hi => diffN_Ac _ n (E35P3R.diffN_nl2 T hT n
      (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (h (j - i) (Nat.sub_le _ _))))

lemma diffN_D (hT : 0 ≤ T) (hu : ∀ n, E35P3R.DiffN T n u) : ∀ j n, E35P3R.DiffN T n (D ν u j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n
    cases j with
    | zero => rw [D_zero]; exact hu n
    | succ j =>
      have h1 := diffN_Ac (T := T) (ν:ℂ) n (diffN_lap n (ih j (Nat.lt_succ_self j) n))
      have h2 := diffN_Ac (T := T) (-1) n (diffN_leray n
        (diffN_NL (ν := ν) (u := u) hT j n (fun i hi => ih i (Nat.lt_succ_of_le hi) n)))
      have h3 := E35P3R.diffN_add T n h1 h2
      have e : D ν u (j + 1) = fun t => (fun k a => (ν:ℂ) * lapF (D ν u j t) k a)
          + (fun k a => (-1 : ℂ) * lerayField (NL ν u j t) k a) := by
        funext t k a
        rw [D_succ]
        simp only [Pi.add_apply]
        ring
      rw [e]; exact h3

lemma reg_D (hT : 0 ≤ T) (hu : ∀ n, E35P3R.DiffN T n u) (j : ℕ) : E35P3R.Reg T (D ν u j) :=
  E35P3R.DiffN.reg T 0 (diffN_D hT hu j 0)

lemma rdf_D (hT : 0 ≤ T) (hu : ∀ n, E35P3R.DiffN T n u) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E35P4D.RDF (D ν u j t) :=
  E35P4F.rdf_of_reg (reg_D hT hu j) ht

lemma derivOK_D (hT : 0 < T) (hu : ∀ n, E35P3R.DiffN T n u) (h0 : E35P3R.DerivOK T u (D ν u 1)) :
    ∀ j, E35P3R.DerivOK T (D ν u j) (D ν u (j + 1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [D_zero]; exact h0
    | succ j =>
      intro k a t ht
      have hr : ∀ i, E35P3R.Reg T (D ν u i) := fun i => reg_D hT.le hu i
      have hlap : E35P3R.DerivOK T (fun t => lapF (D ν u j t)) (fun t => lapF (D ν u (j + 1) t)) := by
        have := derivOK_mult Alap (ih j (Nat.lt_succ_self j))
        simpa only [mult_lap] using this
      set dN : ℝ → Field := fun t k a => NL ν u (j + 1) t k a with hdN
      have hNL : E35P3R.DerivOK T (NL ν u j) (NL ν u (j + 1)) := by
        intro k a t ht
        have h1 : HasDerivWithinAt (fun s => NL ν u j s k a)
            (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
              (nonlin2 (D ν u (i + 1) t) (D ν u (j - i) t) + nonlin2 (D ν u i t) (D ν u (j - i + 1) t)) k a)
            (Icc 0 T) t := by
          refine HasDerivWithinAt.fun_sum fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact (derivOK_nl2 hT (hr i) (hr (i + 1)) (hr (j - i)) (hr (j - i + 1))
            (ih i (Nat.lt_succ_of_le hij)) (ih (j - i) (Nat.lt_succ_of_le (Nat.sub_le _ _))) k a t ht).const_mul _
        refine h1.congr_deriv ?_
        have hp := Finset.sum_choose_succ_nsmul (fun i l => nonlin2 (D ν u i t) (D ν u l t) k a) j
        simp only [nsmul_eq_mul] at hp
        unfold NL
        rw [show j + 1 + 1 = j + 2 from rfl, hp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [show j - i + 1 = j + 1 - i by omega, Pi.add_apply, Pi.add_apply]
        ring
      have hler : E35P3R.DerivOK T (fun t => lerayField (NL ν u j t)) (fun t => lerayField (NL ν u (j + 1) t)) := by
        have := derivOK_mult Aleray hNL
        simpa only [mult_leray] using this
      have h2 := ((hlap k a t ht).const_mul (ν:ℂ)).sub (hler k a t ht)
      have e : (fun s => D ν u (j + 1) s k a)
          = fun s => (ν:ℂ) * lapF (D ν u j s) k a - lerayField (NL ν u j s) k a := by
        funext s; rw [D_succ]
      have e' : D ν u (j + 1 + 1) t k a
          = (ν:ℂ) * lapF (D ν u (j + 1) t) k a - lerayField (NL ν u (j + 1) t) k a := by
        rw [D_succ]
      rw [e, e']
      exact h2

lemma divFree_D (hd : ∀ t ∈ Icc 0 T, DivFree (u t)) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : DivFree (D ν u j t) := by
  cases j with
  | zero => rw [D_zero]; exact hd t ht
  | succ j =>
    have hprev : DivFree (D ν u j t) := by
      induction j with
      | zero => rw [D_zero]; exact hd t ht
      | succ j ih =>
        intro k
        rw [D_succ]
        have h1 : ∑ i, ((k i : ℤ) : ℂ) * lapF (D ν u j t) k i = 0 := by
          have e : ∀ i, ((k i : ℤ) : ℂ) * lapF (D ν u j t) k i
              = -((waveSq k : ℝ) : ℂ) * (((k i : ℤ) : ℂ) * D ν u j t k i) := fun i => by
            unfold lapF; ring
          simp_rw [e]
          rw [← Finset.mul_sum, ih k, mul_zero]
        have h2 := divFree_leray (NL ν u j t) k
        have e : ∀ i, ((k i : ℤ) : ℂ) * ((ν:ℂ) * lapF (D ν u j t) k i - lerayField (NL ν u j t) k i)
            = (ν:ℂ) * (((k i : ℤ) : ℂ) * lapF (D ν u j t) k i)
              - ((k i : ℤ) : ℂ) * lerayField (NL ν u j t) k i := fun i => by ring
        simp_rw [e]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_zero, sub_zero]
    intro k
    rw [D_succ]
    have h1 : ∑ i, ((k i : ℤ) : ℂ) * lapF (D ν u j t) k i = 0 := by
      have e : ∀ i, ((k i : ℤ) : ℂ) * lapF (D ν u j t) k i
          = -((waveSq k : ℝ) : ℂ) * (((k i : ℤ) : ℂ) * D ν u j t k i) := fun i => by
        unfold lapF; ring
      simp_rw [e]
      rw [← Finset.mul_sum, hprev k, mul_zero]
    have h2 := divFree_leray (NL ν u j t) k
    have e : ∀ i, ((k i : ℤ) : ℂ) * ((ν:ℂ) * lapF (D ν u j t) k i - lerayField (NL ν u j t) k i)
        = (ν:ℂ) * (((k i : ℤ) : ℂ) * lapF (D ν u j t) k i)
          - ((k i : ℤ) : ℂ) * lerayField (NL ν u j t) k i := fun i => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_zero, sub_zero]
  where
  divFree_leray (f : Field) : DivFree (lerayField f) := by
    intro k
    unfold lerayField leray
    by_cases hk : k = 0
    · simp [hk]
    have hm : ((modeSq k : ℝ) : ℂ) ≠ 0 := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hk
      have h1 : (((k l : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast hl
      have : 0 < modeSq k := lt_of_lt_of_le (by positivity : (0:ℝ) < (((k l : ℤ) : ℝ)) ^ 2)
        (Finset.single_le_sum (f := fun j => (((k j : ℤ) : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
      exact_mod_cast this.ne'
    have hm2 : ∑ i, ((k i : ℤ) : ℂ) * ((k i : ℤ) : ℂ) = ((modeSq k : ℝ) : ℂ) := by
      unfold modeSq
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [if_neg hk]
    have e : ∀ i, ((k i : ℤ) : ℂ) * (f k i - (∑ l, ((k l : ℤ) : ℂ) * f k l) / ((modeSq k : ℝ) : ℂ) * ((k i : ℤ) : ℂ))
        = ((k i : ℤ) : ℂ) * f k i
          - (∑ l, ((k l : ℤ) : ℂ) * f k l) / ((modeSq k : ℝ) : ℂ) * (((k i : ℤ) : ℂ) * ((k i : ℤ) : ℂ)) :=
      fun i => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm2, div_mul_cancel₀ _ hm, sub_self]

end Tower

lemma nrm_le_of {m : ℕ} {f : Field} {F : Mode → ℝ} (hf : Summable (fun k => kap k ^ m * Af f k)) (hF : Summable F)
    (h : ∀ k, kap k ^ m * Af f k ≤ F k) : nrm m f ≤ ∑' k, F k := hf.tsum_le_tsum h hF

lemma Af_D_succ_le (ν : ℝ) (u : ℝ → Field) (j : ℕ) (t : ℝ) (k : Mode) :
    Af (D ν u (j + 1) t) k ≤ |ν| * (waveSq k * Af (D ν u j t) k)
      + 4 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Af (nonlin2 (D ν u i t) (D ν u (j - i) t)) k := by
  have h1 : Af (D ν u (j + 1) t) k ≤ (∑ a, ‖(ν:ℂ) * lapF (D ν u j t) k a‖) + Af (lerayField (NL ν u j t)) k := by
    unfold Af
    rw [← Finset.sum_add_distrib, D_succ]
    exact Finset.sum_le_sum fun a _ => norm_sub_le _ _
  have h2 : (∑ a, ‖(ν:ℂ) * lapF (D ν u j t) k a‖) = |ν| * (waveSq k * Af (D ν u j t) k) := by
    unfold Af lapF
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (waveSq_nn k)]
  have h3 : Af (NL ν u j t) k ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Af (nonlin2 (D ν u i t) (D ν u (j - i) t)) k := by
    unfold Af NL
    have : ∀ a, ‖∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * nonlin2 (D ν u i t) (D ν u (j - i) t) k a‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖nonlin2 (D ν u i t) (D ν u (j - i) t) k a‖ := by
      intro a
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, Complex.norm_natCast]
    refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h4 := Af_leray_le (NL ν u j t) k
  rw [h2] at h1
  linarith

structure Base (ν T L : ℝ) (B0 : ℕ → ℝ) (u : ℝ → Field) : Prop where
  Tpos : 0 < T
  Lpos : 0 < L
  diff : ∀ n, E35P3R.DiffN T n u
  bound : ∀ m, ∀ s ∈ Icc 0 T, nrm m (u s) ≤ B0 m * L ^ (m + 1)

theorem tower_bound (ν : ℝ) (B0 : ℕ → ℝ) (hB0 : ∀ m, 0 ≤ B0 m) : ∀ j m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (T L : ℝ) (u : ℝ → Field), Base ν T L B0 u → ∀ s ∈ Icc 0 T, nrm m (D ν u j s) ≤ B * L ^ (m + 2 * j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m
    cases j with
    | zero =>
      refine ⟨B0 m, hB0 m, fun T L u h s hs => ?_⟩
      rw [D_zero]; simpa using h.bound m s hs
    | succ j =>
      have hA : ∀ i : ℕ, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (i ≤ j → ∀ (T L : ℝ) (u : ℝ → Field), Base ν T L B0 u →
          ∀ s ∈ Icc 0 T, nrm m (D ν u i s) ≤ B * L ^ (m + 2 * i + 1)) := by
        intro i m
        by_cases hi : i ≤ j
        · obtain ⟨B, hB, h⟩ := ih i (Nat.lt_succ_of_le hi) m
          exact ⟨B, hB, fun _ => h⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      choose B hB hb using hA
      set C : ℝ := |ν| * B j (m + 2) + 4 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (2 ^ m * (B i m * B (j - i) 1 + B i 0 * B (j - i) (m + 1))) with hC
      have hC0 : 0 ≤ C := by
        refine add_nonneg (mul_nonneg (abs_nonneg _) (hB _ _)) (mul_nonneg (by norm_num) ?_)
        refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) ?_)
        exact add_nonneg (mul_nonneg (hB _ _) (hB _ _)) (mul_nonneg (hB _ _) (hB _ _))
      refine ⟨C, hC0, fun T L u h s hs => ?_⟩
      have hr : ∀ i, E35P4D.RDF (D ν u i s) := fun i => rdf_D h.Tpos.le h.diff i hs
      have hL := h.Lpos

      have s1 : Summable (fun k => |ν| * (kap k ^ (m + 2) * Af (D ν u j s) k)) := (summable_kA (hr j) (m + 2)).mul_left _
      have s2 : ∀ i, Summable (fun k => (j.choose i : ℝ) * (kap k ^ m * Af (nonlin2 (D ν u i s) (D ν u (j - i) s)) k)) :=
        fun i => (nrm_nl2 (hr i) (hr (j - i)) m).1.mul_left _
      have s3 : Summable (fun k => 4 * ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (kap k ^ m * Af (nonlin2 (D ν u i s) (D ν u (j - i) s)) k)) :=
        (summable_sum fun i _ => s2 i).mul_left _
      have hpt : ∀ k, kap k ^ m * Af (D ν u (j + 1) s) k ≤ |ν| * (kap k ^ (m + 2) * Af (D ν u j s) k)
          + 4 * ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (kap k ^ m * Af (nonlin2 (D ν u i s) (D ν u (j - i) s)) k) := by
        intro k
        refine (mul_le_mul_of_nonneg_left (Af_D_succ_le ν u j s k) (pow_nonneg (kap_nn k) m)).trans (le_of_eq ?_)
        have e : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (kap k ^ m * Af (nonlin2 (D ν u i s) (D ν u (j - i) s)) k)
            = kap k ^ m * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Af (nonlin2 (D ν u i s) (D ν u (j - i) s)) k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, pow_add, kap_sq]
        ring
      refine (nrm_le_of (summable_kA (hr (j + 1)) m) (s1.add s3) hpt).trans ?_
      rw [s1.tsum_add s3, tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum (fun i _ => s2 i)]
      simp_rw [tsum_mul_left]
      change |ν| * nrm (m + 2) (D ν u j s) + 4 * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * nrm m (nonlin2 (D ν u i s) (D ν u (j - i) s)) ≤ C * L ^ (m + 2 * (j + 1) + 1)
      have h1 : nrm (m + 2) (D ν u j s) ≤ B j (m + 2) * L ^ (m + 2 * (j + 1) + 1) := by
        have := hb j (m + 2) le_rfl T L u h s hs
        rwa [show m + 2 + 2 * j + 1 = m + 2 * (j + 1) + 1 by ring] at this
      have h2 : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * nrm m (nonlin2 (D ν u i s) (D ν u (j - i) s))
          ≤ ((j.choose i : ℝ) * (2 ^ m * (B i m * B (j - i) 1 + B i 0 * B (j - i) (m + 1))))
            * L ^ (m + 2 * (j + 1) + 1) := by
        intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hle : j - i ≤ j := Nat.sub_le _ _
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (nrm_nl2 (hr i) (hr (j - i)) m).2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a1 := hb i m hij T L u h s hs
        have a2 := hb (j - i) 1 hle T L u h s hs
        have a3 := hb i 0 hij T L u h s hs
        have a4 := hb (j - i) (m + 1) hle T L u h s hs
        have p1 : L ^ (m + 2 * i + 1) * L ^ (1 + 2 * (j - i) + 1) = L ^ (m + 2 * (j + 1) + 1) := by
          rw [← pow_add]; congr 1; omega
        have p2 : L ^ (0 + 2 * i + 1) * L ^ (m + 1 + 2 * (j - i) + 1) = L ^ (m + 2 * (j + 1) + 1) := by
          rw [← pow_add]; congr 1; omega
        have q1 : nrm m (D ν u i s) * nrm 1 (D ν u (j - i) s) ≤ B i m * B (j - i) 1 * L ^ (m + 2 * (j + 1) + 1) := by
          refine (mul_le_mul a1 a2 (nrm_nn _ _) (mul_nonneg (hB _ _) (pow_nonneg hL.le _))).trans (le_of_eq ?_)
          rw [← p1]; ring
        have q2 : nrm 0 (D ν u i s) * nrm (m + 1) (D ν u (j - i) s)
            ≤ B i 0 * B (j - i) (m + 1) * L ^ (m + 2 * (j + 1) + 1) := by
          refine (mul_le_mul a3 a4 (nrm_nn _ _) (mul_nonneg (hB _ _) (pow_nonneg hL.le _))).trans (le_of_eq ?_)
          rw [← p2]; ring
        rw [add_mul]
        exact add_le_add q1 q2
      refine (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by norm_num))).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, hC]
      ring

noncomputable def Dp (ν : ℝ) (u : ℝ → Field) (j : ℕ) (t : ℝ) : Field := presF (NL ν u j t)

lemma diffN_Dp {ν T : ℝ} {u : ℝ → Field} (hT : 0 ≤ T) (hu : ∀ n, E35P3R.DiffN T n u) (j n : ℕ) :
    E35P3R.DiffN T n (Dp ν u j) :=
  diffN_pres n (diffN_NL hT j n (fun i _ => diffN_D hT hu i n))

lemma derivOK_Dp {ν T : ℝ} {u : ℝ → Field} (hT : 0 < T) (hu : ∀ n, E35P3R.DiffN T n u)
    (h0 : E35P3R.DerivOK T u (D ν u 1)) (j : ℕ) : E35P3R.DerivOK T (Dp ν u j) (Dp ν u (j + 1)) := by
  have hr : ∀ i, E35P3R.Reg T (D ν u i) := fun i => reg_D hT.le hu i
  have hD := derivOK_D hT hu h0
  have hNL : E35P3R.DerivOK T (NL ν u j) (NL ν u (j + 1)) := by
    intro k a t ht
    have h1 : HasDerivWithinAt (fun s => NL ν u j s k a)
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
          (nonlin2 (D ν u (i + 1) t) (D ν u (j - i) t) + nonlin2 (D ν u i t) (D ν u (j - i + 1) t)) k a) (Icc 0 T) t := by
      refine HasDerivWithinAt.fun_sum fun i _ => ?_
      exact (derivOK_nl2 hT (hr i) (hr (i + 1)) (hr (j - i)) (hr (j - i + 1)) (hD i) (hD (j - i)) k a t ht).const_mul _
    refine h1.congr_deriv ?_
    have hp := Finset.sum_choose_succ_nsmul (fun i l => nonlin2 (D ν u i t) (D ν u l t) k a) j
    simp only [nsmul_eq_mul] at hp
    unfold NL
    rw [show j + 1 + 1 = j + 2 from rfl, hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show j - i + 1 = j + 1 - i by omega, Pi.add_apply, Pi.add_apply]
    ring
  have := derivOK_mult Apres hNL
  simp only [mult_pres] at this
  exact this

theorem pressure_bound (ν : ℝ) (B0 : ℕ → ℝ) (hB0 : ∀ m, 0 ≤ B0 m) (j m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (T L : ℝ) (u : ℝ → Field), Base ν T L B0 u → (∀ t ∈ Icc 0 T, DivFree (u t)) →
      ∀ s ∈ Icc 0 T, nrm m (Dp ν u j s) ≤ B * L ^ (m + 2 * j + 2) := by
  have hA : ∀ i m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (T L : ℝ) (u : ℝ → Field), Base ν T L B0 u →
      ∀ s ∈ Icc 0 T, nrm m (D ν u i s) ≤ B * L ^ (m + 2 * i + 1) := fun i m => tower_bound ν B0 hB0 i m
  choose B hB hb using hA
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (2 ^ m * (B i m * B (j - i) 0 + B i 0 * B (j - i) m)),
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (hB _ _) (hB _ _)) (mul_nonneg (hB _ _) (hB _ _)))), fun T L u h hdiv s hs => ?_⟩
  have hL := h.Lpos
  have hr : ∀ i, E35P4D.RDF (D ν u i s) := fun i => rdf_D h.Tpos.le h.diff i hs
  have hdf : ∀ i, DivFree (D ν u i s) := fun i => divFree_D hdiv i hs
  have s2 : ∀ i, Summable (fun k => (j.choose i : ℝ) * (kap k ^ m * Af (presF (nonlin2 (D ν u i s) (D ν u (j - i) s))) k)) :=
    fun i => (nrm_pres (hr i) (hr (j - i)) (hdf i) m).1.mul_left _
  have hsum : Summable (fun k => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (kap k ^ m * Af (presF (nonlin2 (D ν u i s) (D ν u (j - i) s))) k)) :=
    summable_sum fun i _ => s2 i
  have hpt : ∀ k, kap k ^ m * Af (Dp ν u j s) k ≤ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (kap k ^ m * Af (presF (nonlin2 (D ν u i s) (D ν u (j - i) s))) k) := by
    intro k
    have hlin : ∀ a, Dp ν u j s k a
        = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * presF (nonlin2 (D ν u i s) (D ν u (j - i) s)) k a := by
      intro a
      unfold Dp NL presF
      by_cases ha : a = 0
      · simp only [ha, if_true]
        have e : ∑ x, ((k x : ℤ) : ℂ) * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
              nonlin2 (D ν u i s) (D ν u (j - i) s) k x)
            = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * ∑ x, ((k x : ℤ) : ℂ) *
              nonlin2 (D ν u i s) (D ν u (j - i) s) k x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
        rw [e, ← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [ha]
    have h1 : Af (Dp ν u j s) k
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Af (presF (nonlin2 (D ν u i s) (D ν u (j - i) s))) k := by
      unfold Af
      have : ∀ a, ‖Dp ν u j s k a‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖presF (nonlin2 (D ν u i s) (D ν u (j - i) s)) k a‖ := by
        intro a
        rw [hlin]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_mul, Complex.norm_natCast]
      refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (kap_nn k) m)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrP : E35P4D.RDF (Dp ν u j s) :=
    E35P4F.rdf_of_reg (E35P3R.DiffN.reg T 0 (diffN_Dp h.Tpos.le h.diff j 0)) hs
  refine (nrm_le_of (summable_kA hrP m) hsum hpt).trans ?_
  rw [Summable.tsum_finsetSum (fun i _ => s2 i), Finset.sum_mul]
  simp_rw [tsum_mul_left]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  change (j.choose i : ℝ) * nrm m (presF (nonlin2 (D ν u i s) (D ν u (j - i) s))) ≤ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (nrm_pres (hr i) (hr (j - i)) (hdf i) m).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have p1 : L ^ (m + 2 * i + 1) * L ^ (0 + 2 * (j - i) + 1) = L ^ (m + 2 * j + 2) := by
    rw [← pow_add]; congr 1; omega
  have p2 : L ^ (0 + 2 * i + 1) * L ^ (m + 2 * (j - i) + 1) = L ^ (m + 2 * j + 2) := by
    rw [← pow_add]; congr 1; omega
  have q1 : nrm m (D ν u i s) * nrm 0 (D ν u (j - i) s) ≤ B i m * B (j - i) 0 * L ^ (m + 2 * j + 2) := by
    refine (mul_le_mul (hb i m T L u h s hs) (hb (j - i) 0 T L u h s hs) (nrm_nn _ _)
      (mul_nonneg (hB _ _) (pow_nonneg hL.le _))).trans (le_of_eq ?_)
    rw [← p1]; ring
  have q2 : nrm 0 (D ν u i s) * nrm m (D ν u (j - i) s) ≤ B i 0 * B (j - i) m * L ^ (m + 2 * j + 2) := by
    refine (mul_le_mul (hb i 0 T L u h s hs) (hb (j - i) m T L u h s hs) (nrm_nn _ _)
      (mul_nonneg (hB _ _) (pow_nonneg hL.le _))).trans (le_of_eq ?_)
    rw [← p2]; ring
  rw [add_mul]
  exact add_le_add q1 q2

end E37P22

#print axioms E37P22.tower_bound
#print axioms E37P22.pressure_bound
#print axioms E37P22.derivOK_D
#print axioms E37P22.derivOK_Dp
