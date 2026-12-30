import E37P33_Shear_v3
import E37P26_Agmon_v2

set_option autoImplicit false

open Set MeasureTheory Matrix
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open Jacobs.Geometry.Periodic Jacobs.Geometry.Discrim Jacobs.Geometry.Duration
open scoped BigOperators Real

namespace Jacobs.Geometry.Middle

noncomputable section

lemma three {x y z m : ℝ} (m0 : 0 ≤ m) (s : x + y + z = 0) (h1 : x ≤ m ∨ y ≤ m) (h2 : x ≤ m ∨ z ≤ m)
    (h3 : y ≤ m ∨ z ≤ m) : -(x * y * z) ≤ m / 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have key : ∀ a b c : ℝ, 0 < b → 0 < c → a + b + c = 0 → b ≤ m → -(a * b * c) ≤ m / 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c hb hc e h
    have ac : 0 ≤ (-a) * c := mul_nonneg (by linarith) hc.le
    have := mul_le_mul_of_nonneg_right h ac
    nlinarith [mul_nonneg m0 (sq_nonneg (a + c)), mul_nonneg m0 (sq_nonneg b)]
  rcases le_or_gt 0 (x * y * z) with h | h
  · nlinarith [mul_nonneg m0 (show (0:ℝ) ≤ x ^ 2 + y ^ 2 + z ^ 2 by positivity)]
  have pos : ∀ a b c : ℝ, a < 0 → a * b * c < 0 → a + b + c = 0 → 0 < b ∧ 0 < c := by
    intro a b c ha hp e
    have bc : 0 < b * c := by nlinarith
    rcases mul_pos_iff.1 bc with p | n
    · exact p
    · exfalso; linarith [n.1, n.2]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · obtain ⟨hy, hz⟩ := pos x y z hx h s
    rcases h3 with q | q
    · exact key x y z hy hz s q
    · have := key x z y hz hy (by linarith) q; nlinarith
  · rw [hx] at h; simp at h
  rcases lt_trichotomy y 0 with hy | hy | hy
  · obtain ⟨hx', hz⟩ := pos y x z hy (by linarith [show y * x * z = x * y * z by ring]) (by linarith)
    rcases h2 with q | q
    · have := key y x z hx' hz (by linarith) q; nlinarith
    · have := key y z x hz hx' (by linarith) q; nlinarith
  · rw [hy] at h; simp at h
  have hz : z < 0 := by linarith
  rcases h1 with q | q
  · have := key z x y hx hy (by linarith) q; nlinarith
  · have := key z y x hy hx (by linarith) q; nlinarith

lemma det_le_of_mid {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (tr : A.trace = 0) {m : ℝ} (m0 : 0 ≤ m)
    (n : Fin 3 → ℝ) (h : ∀ w : Fin 3 → ℝ, n ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ w) ≤ m * (w ⬝ᵥ w)) :
    -A.det ≤ m / 2 * ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → Fin 3 → ℝ, v = fun k => ⇑(hA.eigenvectorBasis k) := ⟨_, rfl⟩
  have eig : ∀ k, A *ᵥ v k = hA.eigenvalues k • v k := fun k => by
    rw [hv]; exact hA.mulVec_eigenvectorBasis k
  have orth : ∀ p q, v p ⬝ᵥ v q = if p = q then 1 else 0 := fun p q => by
    have o := (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal) q p
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at o
    rw [hv]
    refine o.trans ?_
    by_cases e : p = q
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg fun c => e c.symm]
  have comp : ∀ a b : Fin 3, ∑ k, v k a * v k b = if a = b then 1 else 0 := fun a b => by
    have u := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have e := congrFun (congrFun u a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Unitary.coe_star, Matrix.star_apply, star_trivial, hA.eigenvectorUnitary_apply, hA.eigenvectorUnitary_apply, hv]
  have one : ∀ p q, p ≠ q → m < hA.eigenvalues p → m < hA.eigenvalues q → False := by
    intro p q pq lp lq
    obtain ⟨α, β, ne, orthn⟩ : ∃ α β : ℝ, 0 < α ^ 2 + β ^ 2 ∧ α * (n ⬝ᵥ v p) + β * (n ⬝ᵥ v q) = 0 := by
      by_cases z : n ⬝ᵥ v p = 0
      · exact ⟨1, 0, by norm_num, by rw [z]; simp⟩
      · refine ⟨n ⬝ᵥ v q, -(n ⬝ᵥ v p), ?_, by ring⟩
        have : 0 < (n ⬝ᵥ v p) ^ 2 := by positivity
        nlinarith [sq_nonneg (n ⬝ᵥ v q)]
    have nw : n ⬝ᵥ (α • v p + β • v q) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, orthn]
    have ww : (α • v p + β • v q) ⬝ᵥ (α • v p + β • v q) = α ^ 2 + β ^ 2 := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, orth,
        if_neg pq, if_neg (Ne.symm pq), if_true]
      ring
    have wAw : (α • v p + β • v q) ⬝ᵥ (A *ᵥ (α • v p + β • v q))
        = α ^ 2 * hA.eigenvalues p + β ^ 2 * hA.eigenvalues q := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, eig, eig]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, orth,
        if_neg pq, if_neg (Ne.symm pq), if_true]
      ring
    have le := h _ nw
    rw [ww, wAw] at le
    have a2 : α ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg α) (sub_pos.2 lp).le, mul_nonneg (sq_nonneg β) (sub_pos.2 lq).le,
        mul_nonneg (sq_nonneg β) (sq_nonneg α), sub_pos.2 lp]
    have b2 : β ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg β) (sub_pos.2 lq).le, sub_pos.2 lq]
    linarith
  have pair : ∀ p q : Fin 3, p ≠ q → hA.eigenvalues p ≤ m ∨ hA.eigenvalues q ≤ m := fun p q pq => by
    by_contra c
    rw [not_or, not_le, not_le] at c
    exact one p q pq c.1 c.2
  have frob : ∑ i, ∑ j, A i j ^ 2 = ∑ k, hA.eigenvalues k ^ 2 := by
    have e1 : ∀ k, (A *ᵥ v k) ⬝ᵥ (A *ᵥ v k) = hA.eigenvalues k ^ 2 := fun k => by
      rw [eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, orth, if_pos rfl]; ring
    have e2 : ∑ i, ∑ j, A i j ^ 2 = ∑ i, ∑ a, ∑ b, A i a * A i b * (∑ k, v k a * v k b) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [comp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [e2, ← Finset.sum_congr rfl fun k _ => e1 k]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have sum0 : hA.eigenvalues 0 + hA.eigenvalues 1 + hA.eigenvalues 2 = 0 := by
    have t := hA.trace_eq_sum_eigenvalues
    rw [tr, Fin.sum_univ_three] at t
    exact_mod_cast t.symm
  have det : A.det = hA.eigenvalues 0 * hA.eigenvalues 1 * hA.eigenvalues 2 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_three]
    norm_cast
  rw [det, frob, Fin.sum_univ_three]
  exact three m0 sum0 (pair 0 1 (by decide)) (pair 0 2 (by decide)) (pair 1 2 (by decide))

def MidLE (f : Field) (m : ℝ) : Prop :=
  ∀ p : R3, ∃ n : Fin 3 → ℝ, ∀ w : Fin 3 → ℝ, n ⬝ᵥ w = 0 →
    w ⬝ᵥ ((Matrix.of fun i j => Sm f i j p) *ᵥ w) ≤ m * (w ⬝ᵥ w)

lemma cont_strain {f : Field} (h3 : InHs 3 f) (i j : Fin 3) : Continuous (Sm f i j) := by
  have c := cont_ser (summ_sco h3 i j)
  have e : Sm f i j = fun p => (ser (sco f i j) p).re := funext fun p => Sm_eq h3 i j p
  rw [e]; exact Complex.continuous_re.comp c

lemma strain_symm (f : Field) (i j : Fin 3) (p : R3) : Sm f i j p = Sm f j i p := by
  unfold Sm; ring

lemma strain_herm (f : Field) (p : R3) : (Matrix.of fun i j => Sm f i j p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [Matrix.of_apply, Matrix.of_apply, star_trivial]
  exact strain_symm f j i p

lemma strain_trace {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (p : R3) : ∑ i, Sm f i i p = 0 := by
  have s : ∀ i : Fin 3, Summable fun k => sco f i i k * ec k p := fun i =>
    (summ_ser (summ_sco h3 i i) p).of_norm
  have z : ∑ i, ser (sco f i i) p = 0 := by
    unfold ser
    rw [← Summable.tsum_finsetSum fun i _ => s i]
    have : ∀ k, ∑ i, sco f i i k * ec k p = 0 := fun k => by
      rw [← Finset.sum_mul]
      have e : ∑ i, sco f i i k = (2 * π * Complex.I) * ∑ i, (k i : ℂ) * f k i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold sco dF; ring
      rw [e, hd k, mul_zero, zero_mul]
    simp only [this, tsum_zero]
  simp only [Sm_eq h3]
  rw [← Complex.re_sum, z, Complex.zero_re]

theorem stretching_le_mid {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) {m : ℝ} (m0 : 0 ≤ m)
    (h : MidLE f m) : stretching f ≤ m * gradSq f := by
  have c := cont_strain h3
  have cd : Continuous fun p => (Matrix.of fun i j => Sm f i j p).det :=
    (continuous_matrix fun i j => c i j).matrix_det
  have cs : Continuous fun p => ∑ i, ∑ j, Sm f i j p ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (c i j).pow 2
  have pt : ∀ p, -(Matrix.of fun i j => Sm f i j p).det ≤ m / 2 * ∑ i, ∑ j, Sm f i j p ^ 2 := fun p => by
    obtain ⟨n, hn⟩ := h p
    exact det_le_of_mid (strain_herm f p) (strain_trace h3 hd p) m0 n hn
  have ent : ∀ i j, Integrable (fun p => Sm f i j p ^ 2) box := fun i j =>
    integrable_box (fun p => Sm f i j p ^ 2) ((c i j).pow 2)
  have mono : ∫ p, -(Matrix.of fun i j => Sm f i j p).det ∂box
      ≤ ∫ p, m / 2 * ∑ i, ∑ j, Sm f i j p ^ 2 ∂box :=
    integral_mono (integrable_box (fun p => -(Matrix.of fun i j => Sm f i j p).det) cd.neg)
      (integrable_box (fun p => m / 2 * ∑ i, ∑ j, Sm f i j p ^ 2) (cs.const_mul (m / 2))) pt
  have tot : ∫ p, ∑ i, ∑ j, Sm f i j p ^ 2 ∂box = gradSq f / 2 := by
    rw [← grad_strain h3 hd hr, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ent i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => ent i j
  rw [integral_neg, integral_const_mul, tot] at mono
  rw [stretching_eq_det h3 hd hr]
  nlinarith

lemma midLE_offDiag {f : Field} (h3 : InHs 3 f) (od : OffDiag f) : MidLE f (∑' k, ‖sco f 0 1 k‖) := by
  intro p
  have diag : ∀ i, Sm f i i p = 0 := fun i => by
    rw [Sm_eq h3]
    have : ser (sco f i i) p = 0 := by unfold ser; simp [od i]
    rw [this, Complex.zero_re]
  have a1 : |Sm f 0 1 p| ≤ ∑' k, ‖sco f 0 1 k‖ := by
    rw [Sm_eq h3]
    exact (Complex.abs_re_le_norm _).trans (norm_ser_le (summ_sco h3 0 1) p)
  obtain ⟨a, ha⟩ : ∃ a, a = Sm f 0 1 p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Sm f 0 2 p := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Sm f 1 2 p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (b ^ 2 + c ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  refine ⟨![b, c, r], fun w hw => ?_⟩
  have e : b * w 0 + c * w 1 = -(r * w 2) := by
    simp [dotProduct, Fin.sum_univ_three] at hw
    linarith
  have form : w ⬝ᵥ ((Matrix.of fun i j => Sm f i j p) *ᵥ w) = 2 * a * (w 0 * w 1) + 2 * w 2 * (b * w 0 + c * w 1) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, diag]
    rw [strain_symm f 1 0, strain_symm f 2 0, strain_symm f 2 1, ← ha, ← hb, ← hc]
    ring
  rw [form, e]
  rw [← ha] at a1
  have A0 : 0 ≤ ∑' k, ‖sco f 0 1 k‖ := tsum_nonneg fun _ => norm_nonneg _
  have prod : 2 * a * (w 0 * w 1) ≤ |a| * (w 0 ^ 2 + w 1 ^ 2) := by
    rcases abs_cases a with ⟨q, s⟩ | ⟨q, s⟩ <;> rw [q]
    · nlinarith [mul_nonneg s (sq_nonneg (w 0 - w 1))]
    · nlinarith [mul_nonneg (neg_nonneg.2 s.le) (sq_nonneg (w 0 + w 1))]
  have ww : w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  rw [ww]
  have s1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ w 0 ^ 2 + w 1 ^ 2 by positivity)
  nlinarith [mul_nonneg r0 (sq_nonneg (w 2)), mul_nonneg A0 (sq_nonneg (w 2))]

theorem grad_le_of_mid {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u)
    (hD : Data u₀) {m M : ℝ → ℝ} (m0 : ∀ s, 0 ≤ m s) (hM : ∀ s, HasDerivAt M (m s) s)
    (h : ∀ s ∈ Icc (0:ℝ) T, MidLE (u s) (m s)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ gradSq u₀ * Real.exp (2 * (M t - M 0) - 8 * π ^ 2 * ν * t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => Real.exp (8 * π ^ 2 * ν * s - 2 * (M s - M 0)) := ⟨_, rfl⟩
  have dE : ∀ s, HasDerivAt E (E s * (8 * π ^ 2 * ν - 2 * m s)) s := fun s => by
    have d := (((hasDerivAt_id' s).const_mul (8 * π ^ 2 * ν)).sub (((hM s).sub_const (M 0)).const_mul 2)).exp
    rw [hE]
    refine d.congr_deriv ?_
    simp only [Pi.sub_apply, mul_one]
  have anti : AntitoneOn (fun s => gradSq (u s) * E s) (Icc 0 T) := by
    have int : interior (Icc (0:ℝ) T) = Ioo 0 T := interior_Icc
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => (2 * stretching (u s) - 2 * ν * lapSq (u s)) * E s
        + gradSq (u s) * (E s * (8 * π ^ 2 * ν - 2 * m s)))
      (convex_Icc _ _)
      ((grad_cont hν hu hD).mul (continuous_iff_continuousAt.2 fun s => (dE s).continuousAt).continuousOn)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [int] at hs ⊢
      have d1 := ((Jacobs.Geometry.Moments.balances hν hu hD (Ioo_subset_Icc_self hs)).2.1).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      exact (d1.mul (dE s)).hasDerivWithinAt
    · rw [int] at hs
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨r, dv, re⟩ := sol_class hν hu hD hs'
      have P := stretching_le_mid (r.inHs 3) dv re (m0 s) (h s hs')
      have low := Jacobs.Geometry.Agmon.grad_le_lap (r.inHs 2)
      have e0 : 0 < E s := by rw [hE]; exact Real.exp_pos _
      have key : 2 * stretching (u s) - 2 * ν * lapSq (u s) + gradSq (u s) * (8 * π ^ 2 * ν - 2 * m s) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left low hν.le]
      have := mul_nonpos_of_nonpos_of_nonneg key e0.le
      nlinarith
  have mm := anti (left_mem_Icc.2 hT) ht ht.1
  simp only [hu.initial] at mm
  have E0 : E 0 = 1 := by simp [hE]
  rw [E0, mul_one] at mm
  have inv : E t * Real.exp (2 * (M t - M 0) - 8 * π ^ 2 * ν * t) = 1 := by
    simp only [hE]
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1; ring
  have := mul_le_mul_of_nonneg_right mm (Real.exp_pos (2 * (M t - M 0) - 8 * π ^ 2 * ν * t)).le
  rwa [mul_assoc, inv, mul_one] at this

def MidControlled (ν : ℝ) (u₀ : Field) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ T' ∈ Icc (0:ℝ) T, ∀ u : ℝ → Field, MildSolution 2 ν T' u₀ u →
    ∃ m M : ℝ → ℝ, (∀ s, 0 ≤ m s) ∧ (∀ s, HasDerivAt M (m s) s)
      ∧ (∀ s ∈ Icc (0:ℝ) T', MidLE (u s) (m s)) ∧ M T' - M 0 ≤ B

theorem global_of_midControlled {ν : ℝ} (hν : 0 < ν) {u₀ : Field} (D : Data u₀) (h : MidControlled ν u₀) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    u₀ (D.smooth 2) D.div
  refine ⟨u, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  obtain ⟨B, hB⟩ := h (Tstar.toReal + 1) (by positivity)
  refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
    (gradSq u₀ * Real.exp (2 * B)) fun t t0 tlt => ?_
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt)
  obtain ⟨m, M, m0, hM, mid, bnd⟩ := hB t ⟨t0, by linarith⟩ u hu
  refine (grad_le_of_mid hν hu D m0 hM mid ⟨t0, le_rfl⟩).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gradSq_nn _))
  have : 0 ≤ 8 * π ^ 2 * ν * t := by positivity
  linarith

variable {S R : Finset Mode} {V w : Mode → ℂ}

lemma shear_mid {ν T : ℝ} {u : ℝ → Field} (h : Shear S R V w) (hν : 0 < ν)
    (hu : MildSolution 2 ν T (shearD V w) u) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    MidLE (u s) (shearA S V * Real.exp (-(4 * π ^ 2 * ν * s))) := by
  obtain ⟨r, dv, re⟩ := sol_class hν hu h.data hs
  obtain ⟨pl, h0, h1⟩ := along h hν hu hs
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
  have le := sup_strain h hν hs.1 h0 h1
  intro p
  obtain ⟨n, hn⟩ := midLE_offDiag (r.inHs 3) od p
  refine ⟨n, fun z hz => (hn z hz).trans (mul_le_mul_of_nonneg_right le ?_)⟩
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma shear_prim {ν : ℝ} (hν : 0 < ν) (A : ℝ) (s : ℝ) :
    HasDerivAt (fun t => -(A / (4 * π ^ 2 * ν)) * Real.exp (-(4 * π ^ 2 * ν * t)))
      (A * Real.exp (-(4 * π ^ 2 * ν * s))) s := by
  have d := (((hasDerivAt_id' s).const_mul (4 * π ^ 2 * ν)).neg.exp).const_mul (-(A / (4 * π ^ 2 * ν)))
  refine d.congr_deriv ?_
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have hn : ν ≠ 0 := hν.ne'
  simp only [Pi.neg_apply, mul_one]
  field_simp

lemma shear_int {ν : ℝ} (hν : 0 < ν) {A : ℝ} (A0 : 0 ≤ A) (t : ℝ) :
    -(A / (4 * π ^ 2 * ν)) * Real.exp (-(4 * π ^ 2 * ν * t))
      - -(A / (4 * π ^ 2 * ν)) * Real.exp (-(4 * π ^ 2 * ν * 0)) ≤ A / (4 * π ^ 2 * ν) := by
  have c : 0 ≤ A / (4 * π ^ 2 * ν) := div_nonneg A0 (by positivity)
  have e := mul_nonneg c (Real.exp_pos (-(4 * π ^ 2 * ν * t))).le
  rw [mul_zero, neg_zero, Real.exp_zero]
  linarith

theorem shear_midControlled {ν : ℝ} (h : Shear S R V w) (hν : 0 < ν) : MidControlled ν (shearD V w) := by
  intro T _
  refine ⟨shearA S V / (4 * π ^ 2 * ν), fun T' _ u hu => ?_⟩
  exact ⟨fun s => shearA S V * Real.exp (-(4 * π ^ 2 * ν * s)), _,
    fun s => mul_nonneg (shearA_nn S V) (Real.exp_pos _).le, shear_prim hν _,
    fun s hs => shear_mid h hν hu hs, shear_int hν (shearA_nn S V) T'⟩

theorem shear_grad_decay {ν T : ℝ} {u : ℝ → Field} (h : Shear S R V w) (hν : 0 < ν)
    (hu : MildSolution 2 ν T (shearD V w) u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ gradSq (shearD V w) * Real.exp (shearA S V / (2 * π ^ 2 * ν) - 8 * π ^ 2 * ν * t) := by
  have g := grad_le_of_mid hν hu h.data (fun s => mul_nonneg (shearA_nn S V) (Real.exp_pos _).le)
    (shear_prim hν (shearA S V)) (fun s hs => shear_mid h hν hu hs) ht
  refine g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gradSq_nn _))
  have b := shear_int hν (shearA_nn S V) t
  have e : 2 * (shearA S V / (4 * π ^ 2 * ν)) = shearA S V / (2 * π ^ 2 * ν) := by
    have hπ : π ≠ 0 := Real.pi_pos.ne'
    have hn : ν ≠ 0 := hν.ne'
    field_simp
    ring
  linarith

end

end Jacobs.Geometry.Middle

#print axioms Jacobs.Geometry.Middle.stretching_le_mid
#print axioms Jacobs.Geometry.Middle.grad_le_of_mid
#print axioms Jacobs.Geometry.Middle.global_of_midControlled
#print axioms Jacobs.Geometry.Middle.shear_midControlled
#print axioms Jacobs.Geometry.Middle.shear_grad_decay
