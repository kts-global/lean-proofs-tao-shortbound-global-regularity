import E37P29_Preserve_v2
import E37P22_Limit_v1

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open Clay.NavierStokes (dx comp lap grad div advect NSEq Initial SmoothHalf SmoothDivFree zeroForce)
open E34P6K10 (Diter Dj)
open scoped BigOperators Real Topology

namespace E37P22

lemma lat1 {L : ℝ} (hL : 1 ≤ L) :
    Summable (fun n : ℤ => (1 + ((n:ℝ)/L)^2)⁻¹) ∧ ∑' n : ℤ, (1 + ((n:ℝ)/L)^2)⁻¹ ≤ (1+π)*L := by
  have hL0 : 0 < L := by linarith
  set f : ℝ → ℝ := fun x => (1 + (x/L)^2)⁻¹ with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => by rw [hf]; positivity
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, f ((i:ℝ) + 1) ≤ L * (π/2) := by
    intro N
    have hanti : AntitoneOn f (Icc (0:ℝ) (0 + N)) := by
      intro a ha b _ hab
      have ha0 : 0 ≤ a := ha.1
      rw [hf]
      refine inv_anti₀ (by positivity) (add_le_add le_rfl ?_)
      exact pow_le_pow_left₀ (div_nonneg ha0 hL0.le) (div_le_div_of_nonneg_right hab hL0.le) 2
    have h := hanti.sum_le_integral
    have e1 : ∀ i : ℕ, f (0 + ((i+1 : ℕ) : ℝ)) = f ((i:ℝ)+1) := fun i => by push_cast; rw [zero_add]
    simp only [e1] at h
    refine h.trans ?_
    rw [hf, zero_add, intervalIntegral.integral_comp_div (fun y => (1 + y^2)⁻¹) hL0.ne', integral_inv_one_add_sq,
      zero_div, Real.arctan_zero, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le hL0.le
  have s1 : Summable (fun i : ℕ => f ((i:ℝ)+1)) := summable_of_sum_range_le (fun i => f0 _) hsum
  have t1 : ∑' i : ℕ, f ((i:ℝ)+1) ≤ L * (π/2) := Real.tsum_le_of_sum_range_le (fun i => f0 _) hsum
  have s0 : Summable (fun i : ℕ => f (i:ℝ)) := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa using s1
  have eneg : ∀ i : ℕ, f (((-((i:ℤ)+1)) : ℤ) : ℝ) = f ((i:ℝ)+1) := fun i => by
    rw [hf]
    push_cast
    ring
  have hp : Summable (fun i : ℕ => f (((i:ℤ)) : ℝ)) := by simpa using s0
  have hm : Summable (fun i : ℕ => f (((-((i:ℤ)+1)) : ℤ) : ℝ)) := by simpa only [eneg] using s1
  have hZ : Summable (fun n : ℤ => f (n:ℝ)) := Summable.of_nat_of_neg_add_one hp hm
  refine ⟨hZ, ?_⟩
  show ∑' n : ℤ, f (n:ℝ) ≤ (1+π)*L
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => f (n:ℝ)) hp hm]
  simp_rw [eneg]
  have e0 : ∑' i : ℕ, f (((i:ℤ)) : ℝ) = f 0 + ∑' i : ℕ, f ((i:ℝ)+1) := by
    have : ∑' i : ℕ, f (((i:ℤ)) : ℝ) = ∑' i : ℕ, f (i:ℝ) := tsum_congr fun i => by push_cast; rfl
    rw [this, s0.tsum_eq_zero_add]
    push_cast
    rfl
  have f00 : f 0 = 1 := by rw [hf]; simp
  rw [e0, f00]
  have := Real.pi_pos
  nlinarith

lemma lat3 {L : ℝ} (hL : 1 ≤ L) (F : Finset Mode) :
    ∑ k ∈ F, ∏ j, (1 + (((k j:ℤ):ℝ)/L)^2)⁻¹ ≤ ((1+π)*L)^3 := by
  obtain ⟨s, t⟩ := lat1 hL
  set g : ℤ → ℝ := fun n => (1 + ((n:ℝ)/L)^2)⁻¹ with hg
  have g0 : ∀ n, 0 ≤ g n := fun n => by rw [hg]; positivity
  set T : Fin 3 → Finset ℤ := fun j => F.image (fun k => k j) with hT
  have hsub : F ⊆ Fintype.piFinset T := fun k hk =>
    Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hk
  have h1 : ∑ k ∈ F, ∏ j, g (k j) ≤ ∑ k ∈ Fintype.piFinset T, ∏ j, g (k j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => g0 _
  have h2 : ∑ k ∈ Fintype.piFinset T, ∏ j, g (k j) = ∏ j, ∑ n ∈ T j, g n :=
    (Finset.prod_univ_sum T (fun _ n => g n)).symm
  have h3 : ∏ j, ∑ n ∈ T j, g n ≤ ∏ _j : Fin 3, (1+π)*L :=
    Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => g0 _)
      (fun j _ => le_trans (s.sum_le_tsum (T j) (fun _ _ => g0 _)) t)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  exact h1.trans (h2 ▸ h3)

lemma Diter_zero (j : Fin 3) (v : E → E) : Diter j 0 v = v := rfl
lemma Diter_succ (j : Fin 3) (n : ℕ) (v : E → E) : Diter j (n+1) v = fun y => dx (Diter j n v) j y := rfl

lemma smooth_Diter (j : Fin 3) (v : E → E) (hv : ContDiff ℝ (⊤ : ℕ∞) v) : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Diter j n v)
  | 0 => hv
  | n+1 => by
    rw [Diter_succ]
    exact E37P21.smooth_dx (smooth_Diter j v hv n) j

lemma Diter_scale (j : Fin 3) (c : E → E) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (L : ℝ) :
    ∀ n, Diter j n (fun x => L • c (L • x)) = fun x => L^(n+1) • Diter j n c (L • x)
  | 0 => by
    funext x
    rw [Diter_zero, Diter_zero, zero_add, pow_one]
  | n+1 => by
    rw [Diter_succ, Diter_scale j c hc L n]
    funext x
    rw [E37P21.dx_scale (Diter j n c) (E37P21.smooth_diff (smooth_Diter j c hc n)) L (L^(n+1)), Diter_succ,
      ← pow_succ]

lemma Diter_congr (j : Fin 3) {v v' : E → E} {x : E} (h : v =ᶠ[𝓝 x] v') : ∀ n, Diter j n v =ᶠ[𝓝 x] Diter j n v'
  | 0 => h
  | n+1 => by
    have h1 := (Diter_congr j h n).fderiv (𝕜 := ℝ)
    rw [Diter_succ, Diter_succ]
    filter_upwards [h1] with y hy
    unfold Clay.NavierStokes.dx
    rw [hy]

lemma Diter_shift (j : Fin 3) (v : E → E) (a : E) : ∀ n, Diter j n (fun x => v (x - a)) = fun x => Diter j n v (x - a)
  | 0 => rfl
  | n+1 => by
    rw [Diter_succ, Diter_shift j v a n]
    funext x
    rw [Diter_succ]
    unfold Clay.NavierStokes.dx
    rw [fderiv_comp_sub]

lemma Diter_const_zero (j : Fin 3) : ∀ n, Diter j n (fun _ => (0:E)) = fun _ => 0
  | 0 => rfl
  | n+1 => by
    rw [Diter_succ, Diter_const_zero j n]
    funext x
    unfold Clay.NavierStokes.dx
    simp

lemma sum_ev (v : E) : v = ∑ i, v i • E35P4C.ev i := by
  ext l
  fin_cases l <;> simp [Fin.sum_univ_three, E35P4C.ev, PiLp.single_apply]

lemma sum_e_apply (r : Fin 3 → ℝ) (a : Fin 3) : (∑ i, r i • Clay.NavierStokes.e i) a = r a := by
  fin_cases a <;> simp [Fin.sum_univ_three, Clay.NavierStokes.e, PiLp.single_apply]

lemma comp_eq (v : E) (j : Fin 3) : comp v j = v j := by
  unfold Clay.NavierStokes.comp Clay.NavierStokes.e
  simp [EuclideanSpace.inner_single_right]

abbrev Idx := Bool × ℕ × (Fin 3 → ℕ)
def tdI (b : Idx) : Idx := (b.1, b.2.1+1, b.2.2)
def sdI (i : Fin 3) (b : Idx) : Idx := (b.1, b.2.1, b.2.2 + Pi.single i 1)
def b0 : Idx := (false, 0, 0)
def pb : Idx := (true, 0, 0)

structure NSJets (ν : ℝ) (H : Idx → ℝ × E → E) : Prop where
  jets : Jets Idx tdI sdI H
  pde : ∀ (t : ℝ) (x : E), 0 ≤ t → H (tdI b0) (t,x) + ∑ j, (H b0 (t,x)) j • H (sdI j b0) (t,x)
    = ν • ∑ j, H (sdI j (sdI j b0)) (t,x) - ∑ i, (H (sdI i pb) (t,x)) 0 • Clay.NavierStokes.e i
  dvg : ∀ (t : ℝ) (x : E), 0 ≤ t → ∑ j, (H (sdI j b0) (t,x)) j = 0

lemma cont_slice {H : Idx → ℝ × E → E} (h : Jets Idx tdI sdI H) (b : Idx) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => H b (t,x)) :=
  continuous_iff_continuousAt.2 fun x => (h.space b t ht x).continuousAt

lemma dx_jet {H : Idx → ℝ × E → E} (h : Jets Idx tdI sdI H) (b : Idx) {t : ℝ} (ht : 0 ≤ t) (a x : E) (j : Fin 3) :
    dx (fun y => H b (t, y + a)) j x = H (sdI j b) (t, x + a) := by
  unfold Clay.NavierStokes.dx
  rw [show fderiv ℝ (fun y => H b (t, y + a)) x = fderiv ℝ (fun z => H b (t, z)) (x + a) from
    fderiv_comp_add_right (f := fun z => H b (t, z)) a, (h.space b t ht (x+a)).fderiv, grad3_apply]
  unfold Clay.NavierStokes.e
  simp [PiLp.single_apply]

theorem sol_of_jets {ν : ℝ} {H : Idx → ℝ × E → E} (h : NSJets ν H) (a : E) :
    NSEq ν (fun t x => H b0 (t, x + a)) (fun t x => H pb (t, x + a) 0) zeroForce ∧
      Clay.NavierStokes.DivFree (fun t x => H b0 (t, x + a)) := by
  refine ⟨fun t ht x => ?_, fun t ht x => ?_⟩
  · have hT : derivWithin (fun s => H b0 (s, x+a)) (Ici 0) t = H (tdI b0) (t, x+a) :=
      (h.jets.time b0 t ht (x+a)).derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht)
    have hadv : advect (fun y => H b0 (t, y+a)) x = ∑ j, (H b0 (t,x+a)) j • H (sdI j b0) (t,x+a) := by
      unfold Clay.NavierStokes.advect
      exact Finset.sum_congr rfl fun j _ => by rw [comp_eq, dx_jet h.jets b0 ht]
    have hlap : lap (fun y => H b0 (t, y+a)) x = ∑ j, H (sdI j (sdI j b0)) (t,x+a) := by
      unfold Clay.NavierStokes.lap
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun y => dx (fun z => H b0 (t, z+a)) j y) = fun y => H (sdI j b0) (t, y+a) := by
        funext y; exact dx_jet h.jets b0 ht a y j
      rw [this, dx_jet h.jets _ ht]
    have hgrad : grad (fun y => H pb (t, y+a) 0) x = ∑ i, (H (sdI i pb) (t,x+a)) 0 • Clay.NavierStokes.e i := by
      unfold Clay.NavierStokes.grad
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : DifferentiableAt ℝ (fun y => H pb (t, y+a)) x :=
        DifferentiableAt.comp (g := fun z => H pb (t, z)) (f := fun y : E => y + a) x
          (h.jets.space pb t ht (x+a)).differentiableAt (differentiableAt_id.add_const a)
      have e1 : dx (fun y => H pb (t, y+a) 0) i x = (dx (fun y => H pb (t, y+a)) i x) 0 := by
        unfold Clay.NavierStokes.dx
        have e2 := ((EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
        rw [show (fun y => H pb (t, y+a) 0)
          = (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ) ∘ (fun y => H pb (t, y+a)) from rfl, e2]
        rfl
      rw [e1, dx_jet h.jets pb ht]
    show derivWithin (fun s => H b0 (s, x+a)) (Ici 0) t + advect (fun y => H b0 (t, y+a)) x
      = ν • lap (fun y => H b0 (t, y+a)) x - grad (fun y => H pb (t, y+a) 0) x + zeroForce t x
    rw [hT, hadv, hlap, hgrad]
    simp only [Clay.NavierStokes.zeroForce, add_zero]
    exact h.pde t (x+a) ht
  · show div (fun y => H b0 (t, y+a)) x = 0
    unfold Clay.NavierStokes.div
    rw [← h.dvg t (x+a) ht]
    exact Finset.sum_congr rfl fun j _ => by rw [dx_jet h.jets b0 ht, comp_eq]

lemma norm_expk (k : Mode) (x : E) : ‖E35P4B.expk k x‖ = 1 := by
  unfold E35P4B.expk
  rw [Complex.norm_exp]
  have e : (∑ i, ((k i : ℤ) : ℂ) * ((x i : ℝ) : ℂ)) = ((∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e]
  simp [Complex.mul_re, Complex.mul_im]

lemma Fs_summable {g : Field} (hg : E35P4D.RDF g) (a : Fin 3) (x : E) :
    Summable (fun k => g k a * E35P4B.expk k x) := by
  refine Summable.of_norm_bounded (summable_A hg) (fun k => ?_)
  rw [norm_mul, norm_expk, mul_one]
  exact norm_le_Af g k a

lemma Fs_real {g : Field} (hr : IsRealField g) (a : Fin 3) (x : E) :
    (E35P4C.Fs (fun k => g k a) x).im = 0 := by
  have hstar : ∀ k : Mode, star (E35P4B.expk k x) = E35P4B.expk (-k) x := by
    intro k
    unfold E35P4B.expk
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
      map_intCast, map_ofNat, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have h : star (E35P4C.Fs (fun k => g k a) x) = E35P4C.Fs (fun k => g k a) x := by
    unfold E35P4C.Fs
    rw [tsum_star]
    have e : (fun k : Mode => star (g k a * E35P4B.expk k x))
        = (fun k : Mode => g k a * E35P4B.expk k x) ∘ (Equiv.neg Mode) := by
      funext k
      show star (g k a * E35P4B.expk k x) = g (-k) a * E35P4B.expk (-k) x
      rw [star_mul', hstar, hr k a]
    rw [e]
    exact (Equiv.neg Mode).tsum_eq (fun k : Mode => g k a * E35P4B.expk k x)
  exact Complex.conj_eq_iff_im.1 h

lemma norm_synth_le {g : Field} (hg : E35P4D.RDF g) (y : E) : ‖synth g y‖ ≤ nrm 0 g := by
  have h1 : ‖synth g y‖ ≤ ∑ a, |synth g y a| := by
    conv_lhs => rw [sum_ev (synth g y)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖E35P4C.ev a‖ = 1 := by
      unfold E35P4C.ev
      simp
    rw [this, mul_one]
  have hs : ∀ a, Summable (fun k => ‖g k a‖) := fun a =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_Af g k a) (summable_A hg)
  have h2 : ∀ a, |synth g y a| ≤ ∑' k, ‖g k a‖ := by
    intro a
    rw [E35P4F.synth_apply]
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold E35P4C.Fs
    refine (norm_tsum_le_tsum_norm ((hs a).congr fun k => by rw [norm_mul, norm_expk, mul_one])).trans
      (le_of_eq (tsum_congr fun k => by rw [norm_mul, norm_expk, mul_one]))
  refine h1.trans ((Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_))
  rw [← Summable.tsum_finsetSum (fun a _ => hs a)]
  unfold nrm
  exact tsum_congr fun k => by rw [pow_zero, one_mul]; rfl

lemma diff_synth {g : Field} (hg : E35P4D.RDF g) : Differentiable ℝ (synth g) :=
  (E35P4F.contDiff_synth hg 1).differentiable (by norm_num)

lemma smooth_synth {g : Field} (hg : E35P4D.RDF g) : ContDiff ℝ (⊤ : ℕ∞) (synth g) :=
  contDiff_infty.2 fun n => E35P4F.contDiff_synth hg n

lemma dsp_ev (g : Field) (i a : Fin 3) : E35P4C.dsp (E35P4C.ev i) (fun k => g k a) = fun k => dspF i g k a := by
  funext k
  unfold E35P4C.dsp dspF E35P4C.ev
  have : ∑ x, ((k x : ℤ) : ℂ) * (((EuclideanSpace.single i (1:ℝ) : E) x : ℝ) : ℂ) = ((k i : ℤ) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  rw [this]

lemma fderiv_synth_ev {g : Field} (hg : E35P4D.RDF g) (x : E) (i : Fin 3) :
    fderiv ℝ (synth g) x (E35P4C.ev i) = synth (dspF i g) x := by
  ext a
  rw [E35P4F.fderiv_synth_apply hg, E35P4F.synth_apply, dsp_ev]

lemma hasFDerivAt_synthF {g : Field} (hg : E35P4D.RDF g) (c L : ℝ) (a x : E) :
    HasFDerivAt (fun y => c • synth g (L • (y + a)))
      (grad3 fun i => (c * L) • synth (dspF i g) (L • (x + a))) x := by
  have h1 : HasFDerivAt (fun y : E => L • (y + a)) (L • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).add_const a).const_smul L
  have h2 := ((diff_synth hg (L • (x+a))).hasFDerivAt.comp x h1).const_smul c
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have e : fderiv ℝ (synth g) (L • (x+a)) v = ∑ i, v i • synth (dspF i g) (L • (x+a)) := by
    conv_lhs => rw [sum_ev v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, fderiv_synth_ev hg]
  rw [grad3_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, e, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

lemma hasDeriv_synth {S : ℝ} (hS : 0 ≤ S) {ψ ψ' : ℝ → Field} (h1 : E35P3R.Reg S ψ) (h2 : E35P3R.Reg S ψ')
    (h3 : E35P3R.DerivOK S ψ ψ') (y : E) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => synth (ψ s) y) (synth (ψ' t) y) (Icc 0 S) t := by
  have h : ∀ a : Fin 3, HasDerivWithinAt (fun s => (∑' k, ψ s k a * E35P4B.expk k y).re)
      ((∑' k, ψ' t k a * E35P4B.expk k y).re) (Icc 0 S) t := fun a =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (E35P4E.series_time_deriv S hS ψ ψ' h1 h2 h3 a y t ht)
  have h' := hasDerivWithinAt_pi.2 h
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt t h'

noncomputable def Dsp (α : Fin 3 → ℕ) (f : Field) : Field :=
  fun k a => (∏ l, (2 * π * Complex.I * ((k l : ℤ) : ℂ)) ^ α l) * f k a

noncomputable def Am (α : Fin 3 → ℕ) : Mode → Fin 3 → Fin 3 → ℂ :=
  fun k a i => if i = a then ∏ l, (2 * π * Complex.I * ((k l : ℤ) : ℂ)) ^ α l else 0

lemma mult_Am (α : Fin 3 → ℕ) (f : Field) : E35P3R.Mult (Am α) f = Dsp α f := by
  funext k a; simp [E35P3R.Mult, Am, Dsp]

lemma Dsp_zero (f : Field) : Dsp 0 f = f := by
  funext k a; simp [Dsp]

lemma Dsp_add (α : Fin 3 → ℕ) (i : Fin 3) (f : Field) : Dsp (α + Pi.single i 1) f = dspF i (Dsp α f) := by
  funext k a
  unfold Dsp dspF
  have h1 : ∏ l, (2 * π * Complex.I * ((k l : ℤ) : ℂ)) ^ (α + Pi.single i 1 : Fin 3 → ℕ) l
      = (∏ l, (2 * π * Complex.I * ((k l : ℤ) : ℂ)) ^ α l) * (2 * π * Complex.I * ((k i : ℤ) : ℂ)) := by
    simp only [Pi.add_apply, pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  rw [h1]; ring

lemma norm_mono (α : Fin 3 → ℕ) (k : Mode) :
    ‖∏ l, (2 * π * Complex.I * ((k l : ℤ) : ℂ)) ^ α l‖ ≤ kap k ^ (α 0 + α 1 + α 2) := by
  have h : ∀ l, ‖2 * (π:ℂ) * Complex.I * ((k l : ℤ) : ℂ)‖ ≤ kap k := by
    intro l
    rw [norm_mul, norm_two_pi_I, Complex.norm_intCast, kap_eq]
    exact mul_le_mul_of_nonneg_left (abs_k_le k l) (by positivity)
  rw [norm_prod, Fin.prod_univ_three, pow_add, pow_add]
  simp only [norm_pow]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h 0) _) (pow_le_pow_left₀ (norm_nonneg _) (h 1) _)
    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (kap_nn k) _)) (pow_le_pow_left₀ (norm_nonneg _) (h 2) _)
    (pow_nonneg (norm_nonneg _) _) (mul_nonneg (pow_nonneg (kap_nn k) _) (pow_nonneg (kap_nn k) _))

lemma Af_Dsp_le (α : Fin 3 → ℕ) (f : Field) (k : Mode) : Af (Dsp α f) k ≤ kap k ^ (α 0 + α 1 + α 2) * Af f k := by
  unfold Af Dsp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_mono α k) (norm_nonneg _)

lemma nrm_Dsp (α : Fin 3 → ℕ) {f : Field} (hf : E35P4D.RDF f) (hD : E35P4D.RDF (Dsp α f)) :
    nrm 0 (Dsp α f) ≤ nrm (α 0 + α 1 + α 2) f := by
  unfold nrm
  refine (summable_kA hD 0).tsum_le_tsum (fun k => ?_) (summable_kA hf _)
  rw [pow_zero, one_mul]
  exact Af_Dsp_le α f k

lemma diffN_Dsp {T : ℝ} (α : Fin 3 → ℕ) (n : ℕ) {ψ : ℝ → Field} (h : E35P3R.DiffN T n ψ) :
    E35P3R.DiffN T n fun t => Dsp α (ψ t) := by
  set N := α 0 + α 1 + α 2 with hN
  have := E35P3R.diffN_mult T (Am α) ((2*π)^N) (2*N) (by positivity) (fun k a i => by
    have hw : weight (2*(N:ℝ)) k = (1 + modeSq k) ^ N := by
      unfold weight
      rw [← Real.rpow_natCast (1 + modeSq k) N]
      congr 1; ring
    rw [hw]
    unfold Am
    split_ifs
    · have h1 : ∀ l, ‖2 * (π:ℂ) * Complex.I * ((k l : ℤ) : ℂ)‖ ≤ 2 * π * (1 + modeSq k) := by
        intro l
        rw [norm_mul, norm_two_pi_I, Complex.norm_intCast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_k_le k l).trans ?_
        have h0 := modeSq_nn k
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      rw [← mul_pow, norm_prod, hN, Fin.prod_univ_three, pow_add, pow_add]
      simp only [norm_pow]
      have hb : 0 ≤ 2 * π * (1 + modeSq k) := by have := modeSq_nn k; positivity
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h1 0) _) (pow_le_pow_left₀ (norm_nonneg _) (h1 1) _)
        (pow_nonneg (norm_nonneg _) _) (pow_nonneg hb _)) (pow_le_pow_left₀ (norm_nonneg _) (h1 2) _)
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg hb _))
    · rw [norm_zero]
      have := modeSq_nn k
      positivity) n h
  simpa only [mult_Am] using this

noncomputable def src (ν : ℝ) (w : ℝ → Field) (b : Idx) (s : ℝ) : Field :=
  Dsp b.2.2 (if b.1 then Dp ν w b.2.1 s else D ν w b.2.1 s)

def ex (b : Idx) : ℕ := (if b.1 then 2 else 1) + 2 * b.2.1 + (b.2.2 0 + b.2.2 1 + b.2.2 2)

lemma ex_td (b : Idx) : ex (tdI b) = ex b + 2 := by
  unfold ex tdI; dsimp only; omega

lemma ex_sd (i : Fin 3) (b : Idx) : ex (sdI i b) = ex b + 1 := by
  unfold ex sdI
  dsimp only
  fin_cases i <;> simp [Pi.single_apply] <;> omega

lemma src_sd (ν : ℝ) (w : ℝ → Field) (i : Fin 3) (b : Idx) (s : ℝ) : src ν w (sdI i b) s = dspF i (src ν w b s) :=
  Dsp_add b.2.2 i _

lemma diffN_src {ν S : ℝ} {w : ℝ → Field} (hS : 0 ≤ S) (hw : ∀ n, E35P3R.DiffN S n w) (b : Idx) (n : ℕ) :
    E35P3R.DiffN S n (src ν w b) := by
  refine diffN_Dsp b.2.2 n ?_
  cases h : b.1
  · simpa using diffN_D hS hw b.2.1 n
  · simpa using diffN_Dp hS hw b.2.1 n

lemma derivOK_src {ν S : ℝ} {w : ℝ → Field} (hS : 0 < S) (hw : ∀ n, E35P3R.DiffN S n w)
    (h0 : E35P3R.DerivOK S w (D ν w 1)) (b : Idx) : E35P3R.DerivOK S (src ν w b) (src ν w (tdI b)) := by
  have h : E35P3R.DerivOK S (fun s => if b.1 then Dp ν w b.2.1 s else D ν w b.2.1 s)
      (fun s => if b.1 then Dp ν w (b.2.1+1) s else D ν w (b.2.1+1) s) := by
    cases h : b.1
    · simpa using derivOK_D hS hw h0 b.2.1
    · simpa using derivOK_Dp hS hw h0 b.2.1
  have := derivOK_mult (Am b.2.2) h
  simp only [mult_Am] at this
  exact this

lemma D_one (ν : ℝ) (w : ℝ → Field) (s : ℝ) :
    D ν w 1 s = fun k a => -((ν * waveSq k : ℝ) : ℂ) * w s k a - lerayField (nonlin (w s)) k a := by
  rw [D_succ]
  have e : NL ν w 0 s = nonlin (w s) := by
    rw [← nonlin2_self]
    funext k a
    unfold NL
    simp [D_zero]
  funext k a
  rw [e, D_zero]
  unfold lapF
  push_cast
  ring

lemma derivOK_one {ν S : ℝ} {u₀ : Field} {w : ℝ → Field} (hS : 0 ≤ S) (hu : MildSolution 2 ν S u₀ w) :
    E35P3R.DerivOK S w (D ν w 1) := by
  intro k a t ht
  have h := E35P1b.fixed_mode_deriv ν S hS u₀ w hu k a t ht
  rw [D_one]
  exact h

lemma mild_divFree {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u)
    (hd : DivFree u₀) : ∀ t ∈ Icc 0 T, DivFree (u t) := by
  intro t ht k
  have h := scalar_duhamel (a := ν * waveSq k) (T := T) (mul_nonneg hν (waveSq_nn k)) hT
    (fun s => ∑ i, ((k i : ℤ) : ℂ) * u s k i) (fun _ => 0) (fun s hs => by
      have h1 : HasDerivWithinAt (fun s => ∑ i, ((k i : ℤ) : ℂ) * u s k i)
          (∑ i, ((k i : ℤ) : ℂ) * (-((ν * waveSq k : ℝ) : ℂ) * u s k i - lerayField (nonlin (u s)) k i))
          (Icc 0 T) s :=
        HasDerivWithinAt.fun_sum fun i _ => (E35P1b.fixed_mode_deriv ν T hT u₀ u hu k i s hs).const_mul _
      refine h1.congr_deriv ?_
      have h2 := divFree_D.divFree_leray (nonlin (u s)) k
      have e : ∀ i, ((k i : ℤ) : ℂ) * (-((ν * waveSq k : ℝ) : ℂ) * u s k i - lerayField (nonlin (u s)) k i)
          = -((ν * waveSq k : ℝ) : ℂ) * (((k i : ℤ) : ℂ) * u s k i)
            - ((k i : ℤ) : ℂ) * lerayField (nonlin (u s)) k i := fun i => by ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2, sub_zero, add_zero]) continuousOn_const t ht
  have h0 : (∑ i, ((k i : ℤ) : ℂ) * u 0 k i) = 0 := by rw [hu.initial]; exact hd k
  simp only [h0, norm_zero, intervalIntegral.integral_zero, add_zero] at h
  have hI : 0 ≤ ν * waveSq k * ∫ s in (0:ℝ)..t, ‖∑ i, ((k i : ℤ) : ℂ) * u s k i‖ :=
    mul_nonneg (mul_nonneg hν (waveSq_nn k)) (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _)
  exact norm_le_zero_iff.1 (by linarith)

lemma core_div {g : Field} (hg : E35P4D.RDF g) (hd : DivFree g) (hD : ∀ j, E35P4D.RDF (dspF j g)) (y : E) :
    ∑ j, (synth (dspF j g) y) j = 0 := by
  have h : ∑ j, E35P4C.Fs (fun k => dspF j g k j) y = 0 := by
    unfold E35P4C.Fs
    rw [← Summable.tsum_finsetSum (fun j _ => Fs_summable (hD j) j y)]
    have : ∀ k : Mode, ∑ j, dspF j g k j * E35P4B.expk k y = 0 := by
      intro k
      rw [← Finset.sum_mul]
      have e : ∑ j, dspF j g k j = 2 * π * Complex.I * ∑ j, ((k j : ℤ) : ℂ) * g k j := by
        unfold dspF
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hd k, mul_zero, zero_mul]
    simp [this]
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun j _ => E35P4F.synth_apply _ _ _

lemma core_pde {ν : ℝ} {g d1 P : Field} (hg : E35P4D.RDF g) (hr : IsRealField g) (hd : DivFree g)
    (hD : ∀ j, E35P4D.RDF (dspF j g)) (hDD : ∀ j, E35P4D.RDF (dspF j (dspF j g))) (h1 : E35P4D.RDF d1)
    (hP : ∀ j, E35P4D.RDF (dspF j P))
    (e1 : d1 = fun k a => -((ν * waveSq k : ℝ) : ℂ) * g k a - lerayField (nonlin g) k a)
    (eP : P = presF (nonlin g)) (y : E) :
    synth d1 y + ∑ j, (synth g y) j • synth (dspF j g) y
      = ν • ∑ j, synth (dspF j (dspF j g)) y - ∑ i, (synth (dspF i P) y) 0 • Clay.NavierStokes.e i := by
  ext a
  have hsum : ∀ (V : Fin 3 → E), (∑ j, V j) a = ∑ j, V j a := fun V => by
    fin_cases a <;> simp [Fin.sum_univ_three]
  rw [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum, hsum, sum_e_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, E35P4F.synth_apply]
  have hN : E35P4D.RDF (nonlin g) := E35P4F.rdf_nonlin hg
  have t1 : ∑ j, (E35P4C.Fs (fun k => g k j) y).re * (E35P4C.Fs (fun k => dspF j g k a) y).re
      = (E35P4C.Fs (fun k => nonlin g k a) y).re := by
    have h := E35P4D.advect_series hg a y
    simp only [dsp_ev] at h
    rw [← h, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re, Fs_real hr, zero_mul, sub_zero]
  have t2 : ∑ j, E35P4C.Fs (fun k => dspF j (dspF j g) k a) y
      = E35P4C.Fs (E35P4C.lapc fun k => g k a) y := by
    unfold E35P4C.Fs
    rw [← Summable.tsum_finsetSum (fun j _ => Fs_summable (hDD j) a y)]
    refine tsum_congr fun k => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold dspF E35P4C.lapc waveSq modeSq
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    push_cast
    linear_combination (4 * (π:ℂ)^2 * ((((k 0 : ℤ)) : ℂ)^2 + (((k 1 : ℤ)) : ℂ)^2 + (((k 2 : ℤ)) : ℂ)^2) * g k a) * Complex.I_sq
  have sL : Summable (fun k => E35P4C.lapc (fun k => g k a) k * E35P4B.expk k y) := by
    have h := summable_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => Fs_summable (hDD j) a y)
    refine h.congr fun k => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold dspF E35P4C.lapc waveSq modeSq
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    push_cast
    linear_combination (4 * (π:ℂ)^2 * ((((k 0 : ℤ)) : ℂ)^2 + (((k 1 : ℤ)) : ℂ)^2 + (((k 2 : ℤ)) : ℂ)^2) * g k a) * Complex.I_sq
  have t3 : E35P4C.Fs (fun k => d1 k a) y + E35P4C.Fs (fun k => nonlin g k a) y
      = (ν:ℂ) * E35P4C.Fs (E35P4C.lapc fun k => g k a) y - E35P4C.Fs (fun k => dspF a P k 0) y := by
    unfold E35P4C.Fs
    rw [← (Fs_summable h1 a y).tsum_add (Fs_summable hN a y), ← tsum_mul_left,
      ← (sL.mul_left (ν:ℂ)).tsum_sub (Fs_summable (hP a) 0 y)]
    refine tsum_congr fun k => ?_
    have h := E35P4G.coeff_identity ν g hd k a
    have eq1 : d1 k a = E35P3N.dU ν (fun _ => g) 0 k a := by rw [e1]; rfl
    have eq2 : dspF a P k 0 = E35P4C.dsp (E35P4C.ev a) (fun k => E35P3S.pfield g k 0) k := by
      rw [dsp_ev]
      unfold dspF
      congr 1
      rw [eP]
      unfold presF E35P3S.pfield E35P1c.phat
      by_cases hk : k = 0
      · subst hk; simp [modeSq]
      · simp [hk]
    rw [eq1, eq2, ← add_mul, h, sub_mul, mul_assoc]
  have t4 := congrArg Complex.re t3
  rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at t4
  have t5 := congrArg Complex.re t2
  rw [Complex.re_sum] at t5
  rw [t1, t5]
  exact t4

structure Approx (ν θ : ℝ) (c0 : E → E) where
  L : ℕ → ℝ
  c : ℕ → E → E
  one_le : ∀ n, 1 ≤ L n
  tends : Tendsto L atTop atTop
  sdf : ∀ n, SmoothDivFree (c n)
  per : ∀ n, E37P21.PerL (L n) (c n)
  E1 : ℝ
  G1 : ℝ
  I1 : ℝ
  Q : Fin 3 → ℕ → ℝ
  energy : ∀ n, ∫ x in E37P21.cubeL (L n), ‖c n x‖^2 ≤ E1
  gradb : ∀ n, E37P21.physGL (L n) (c n) ≤ G1
  l1 : ∀ n, ∫ x in E37P21.cubeL (L n), ‖c n x‖ ≤ I1
  high : ∀ n j m, ∫ x in E37P21.cubeL (L n), ‖Diter j m (c n) x‖^2 ≤ Q j m
  small : E1 * G1 ≤ θ^4 * (144 * π^2) * ν^4
  lim : ∀ x, Tendsto (fun n => c n (x + E37P21.centre (L n))) atTop (𝓝 (c0 x))

namespace Approx

variable {ν θ : ℝ} {c0 : E → E} (A : Approx ν θ c0)

lemma Lpos (n : ℕ) : 0 < A.L n := lt_of_lt_of_le one_pos (A.one_le n)
lemma E1_nn : 0 ≤ A.E1 := le_trans (integral_nonneg fun _ => sq_nonneg _) (A.energy 0)
lemma G1_nn : 0 ≤ A.G1 :=
  le_trans (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (A.gradb 0)
lemma I1_nn : 0 ≤ A.I1 := le_trans (integral_nonneg fun _ => norm_nonneg _) (A.l1 0)
lemma Q_nn (j : Fin 3) (m : ℕ) : 0 ≤ A.Q j m := le_trans (integral_nonneg fun _ => sq_nonneg _) (A.high 0 j m)

noncomputable def c1 (n : ℕ) : E → E := fun x => A.L n • A.c n (A.L n • x)
noncomputable def a (n : ℕ) : Field := coeff (A.c1 n)

lemma datum (n : ℕ) : (∀ r, InHs r (A.a n)) ∧ DivFree (A.a n) ∧ IsRealField (A.a n) ∧ synth (A.a n) = A.c1 n ∧
    E37P20.eng (A.a n) ≤ (A.L n)⁻¹ * A.E1 ∧ gradSq (A.a n) ≤ A.L n * A.G1 ∧ Af (A.a n) 0 ≤ 3 * A.I1 ∧
    SmoothDivFree (A.c1 n) ∧ Clay.NavierStokes.PeriodicDatum (A.c1 n) := by
  have hL := A.Lpos n
  obtain ⟨u1, u2, uE, uG⟩ := E37P21.unit_quantities hL (A.c n) (A.sdf n) (A.per n)
  change SmoothDivFree (A.c1 n) at u1
  change Clay.NavierStokes.PeriodicDatum (A.c1 n) at u2
  change E37P21.physE (A.c1 n) = (A.L n)⁻¹ * E37P21.physEL (A.L n) (A.c n) at uE
  change E37P21.physG (A.c1 n) = (A.L n) * E37P21.physGL (A.L n) (A.c n) at uG
  obtain ⟨s1, s2, s3, s4⟩ := E34P6.k10_clay E34P6.K10_proved (A.c1 n) u1 u2
  have hnm : noMean (A.a n) = noMean (coeff (E34P4.shiftMean (A.c1 n))) := by
    funext k i
    unfold noMean a
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]
      rw [E34P4.coeff_shiftMean_ne (A.c1 n) k hk i]
  have hE : E37P20.eng (A.a n) = E37P21.physE (A.c1 n) := by
    rw [← E37P21.eng_coeff u1 u2]
    unfold E37P20.eng
    rw [hnm]
  have hG : gradSq (A.a n) = E37P21.physG (A.c1 n) := by
    rw [← E37P21.gradSq_coeff u1 u2, ← gradSq_noMean (A.a n), hnm, gradSq_noMean]
  have hEle : E37P21.physEL (A.L n) (A.c n) ≤ A.E1 :=
    le_trans (E37P21.var_le hL (A.c n) (A.sdf n).1.continuous) (A.energy n)
  refine ⟨s1, s2, s3, s4, ?_, ?_, ?_, u1, u2⟩
  · rw [hE, uE]
    exact mul_le_mul_of_nonneg_left hEle (inv_nonneg.2 hL.le)
  · rw [hG, uG]
    exact mul_le_mul_of_nonneg_left (A.gradb n) hL.le
  · have h : ∀ i : Fin 3, ‖A.a n 0 i‖ ≤ A.I1 := by
      intro i
      have e1 : A.a n 0 i = ((∫ x in E34P4.cube, (A.c1 n x) i : ℝ) : ℂ) := by
        unfold a coeff
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp
      have e2 : ∫ x in E34P4.cube, ‖A.c1 n x‖ = (A.L n)⁻¹ ^ 2 * ∫ x in E37P21.cubeL (A.L n), ‖A.c n x‖ := by
        have e : ∀ x, ‖A.c1 n x‖ = A.L n * (fun y => ‖A.c n y‖) (A.L n • x) := fun x => by
          show ‖A.L n • A.c n (A.L n • x)‖ = A.L n * ‖A.c n (A.L n • x)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
        simp_rw [e]
        rw [integral_const_mul, E37P21.cube_scale_integral hL (fun y => ‖A.c n y‖), smul_eq_mul]
        have hne := hL.ne'
        field_simp
      have hc1 : Continuous (A.c1 n) := u1.1.continuous
      have h3 : ‖∫ x in E34P4.cube, (A.c1 n x) i‖ ≤ ∫ x in E34P4.cube, ‖A.c1 n x‖ := by
        refine norm_integral_le_of_norm_le (E37P21.cube_integrable _ hc1.norm) (Filter.Eventually.of_forall fun x => ?_)
        exact PiLp.norm_apply_le _ i
      rw [e1, Complex.norm_real]
      refine h3.trans (e2.le.trans ?_)
      have h4 : (A.L n)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hL.le) (inv_le_one_of_one_le₀ (A.one_le n))
      exact le_trans (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) h4) (A.l1 n)
    unfold Af
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    simp

noncomputable def Qs (M : ℕ) : ℝ := 3^M * ∑ j, A.Q j M
noncomputable def W (m : ℕ) : ℝ := 3 * (2*π)^(2*m) * (1+π)^3 * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * A.Qs (m+r)

lemma Qs_nn (M : ℕ) : 0 ≤ A.Qs M := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => A.Q_nn j M)

lemma moment (n M : ℕ) (F : Finset Mode) :
    ∑ k ∈ F, modeSq k ^ M * modeE (A.a n) k ≤ A.Qs M * ((A.L n)^(2*M+2) * ((A.L n)^3)⁻¹) := by
  have hL := A.Lpos n
  obtain ⟨_, _, _, _, _, _, _, u1, u2⟩ := A.datum n
  have hSm : E34P6K10.SmP (A.c1 n) := ⟨u1.1, fun x i => u2 i x⟩
  set X : ℝ := (A.L n)^(2*M+2) * ((A.L n)^3)⁻¹ with hX
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg hL.le _) (inv_nonneg.2 (pow_nonneg hL.le _))
  have hj : ∀ j : Fin 3, ∑ k ∈ F, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k ≤ X * A.Q j M := by
    intro j
    have hS := E34P6K10.SmP_Diter j (A.c1 n) hSm M
    have hp : ∀ i : Fin 3, HasSum (fun k : Mode => (2*π)^(2*M) * (((k j : ℤ) : ℝ))^(2*M) * ‖A.a n k i‖^2)
        (∫ x in E34P4.cube, (Diter j M (A.c1 n) x) i ^ 2) := by
      intro i
      have h := E37P21.parseval_comp (Diter j M (A.c1 n)) hS i
      refine h.congr_fun fun k => ?_
      rw [E34P6K10.coeff_Diter j (A.c1 n) hSm k i M, norm_mul, norm_pow, mul_pow, norm_mul, norm_two_pi_I,
        Complex.norm_intCast]
      unfold a
      have e3 : |((k j : ℤ) : ℝ)| ^ (M*2) = (((k j : ℤ) : ℝ)) ^ (2*M) := by
        rw [mul_comm M 2, pow_mul, pow_mul, sq_abs]
      rw [mul_pow ((2 * π * |((k j : ℤ) : ℝ)|) ^ M), ← pow_mul, mul_pow, mul_pow, e3]
      ring
    have hs := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hp i)
    have hcont : Continuous (Diter j M (A.c1 n)) := hS.1.continuous
    have hint : ∑ i : Fin 3, ∫ x in E34P4.cube, (Diter j M (A.c1 n) x) i ^ 2
        = ∫ x in E34P4.cube, ‖Diter j M (A.c1 n) x‖^2 := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [EuclideanSpace.norm_eq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      · intro i _
        exact E37P21.cube_integrable _ (((PiLp.continuous_apply 2 _ i).comp hcont).pow 2)
    have hsc : ∫ x in E34P4.cube, ‖Diter j M (A.c1 n) x‖^2 ≤ X * A.Q j M := by
      have e : ∀ x, ‖Diter j M (A.c1 n) x‖^2
          = (A.L n)^(2*M+2) * (fun y => ‖Diter j M (A.c n) y‖^2) (A.L n • x) := by
        intro x
        have h1 := congrFun (Diter_scale j (A.c n) (A.sdf n).1 (A.L n) M) x
        show ‖Diter j M (fun x => A.L n • A.c n (A.L n • x)) x‖^2 = _
        rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul,
          show (M+1)*2 = 2*M+2 by ring]
      simp_rw [e]
      rw [integral_const_mul, E37P21.cube_scale_integral hL (fun y => ‖Diter j M (A.c n) y‖^2), smul_eq_mul,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.high n j M) hX0
    have h2 := sum_le_hasSum F (fun k _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (by rw [pow_mul]; positivity)) (sq_nonneg _)) hs
    rw [hint] at h2
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h2.trans hsc)
    unfold modeE
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : (1:ℝ) ≤ (2*π)^(2*M) := one_le_pow₀ (by have := Real.pi_gt_three; linarith)
    have h4 : (0:ℝ) ≤ (((k j : ℤ) : ℝ))^(2*M) := by rw [pow_mul]; positivity
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h4 h3) (sq_nonneg _)
  have hpow : ∀ k : Mode, modeSq k ^ M ≤ 3^M * ∑ j : Fin 3, (((k j : ℤ) : ℝ))^(2*M) := by
    intro k
    have h0 : ∀ j : Fin 3, (0:ℝ) ≤ (((k j : ℤ) : ℝ))^2 := fun j => sq_nonneg _
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => (((k j : ℤ) : ℝ))^2)
      Finset.univ_nonempty
    have h1 : modeSq k ≤ 3 * (((k j : ℤ) : ℝ))^2 := by
      unfold modeSq
      refine (Finset.sum_le_sum fun i _ => hj i (Finset.mem_univ i)).trans (le_of_eq ?_)
      simp
    refine (pow_le_pow_left₀ (modeSq_nn k) h1 M).trans ?_
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (f := fun j : Fin 3 => (((k j : ℤ) : ℝ))^(2*M))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ j)
  have hE : ∀ k : Mode, 0 ≤ modeE (A.a n) k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k ∈ F, modeSq k ^ M * modeE (A.a n) k
      ≤ ∑ k ∈ F, 3^M * ∑ j : Fin 3, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_right (hpow k) (hE k)).trans (le_of_eq ?_)
        rw [mul_assoc, Finset.sum_mul]
    _ = 3^M * ∑ j : Fin 3, ∑ k ∈ F, (((k j : ℤ) : ℝ))^(2*M) * modeE (A.a n) k := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3^M * ∑ j : Fin 3, X * A.Q j M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by positivity)
    _ = A.Qs M * X := by
        unfold Qs
        rw [← Finset.mul_sum]
        ring

lemma wiener (n m : ℕ) : nrm m (A.a n) ≤ Real.sqrt (A.W m) * (A.L n)^(m+1) := by
  have hL := A.Lpos n
  set L := A.L n with hLdef
  have hW : 0 ≤ A.W m := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (A.Qs_nn _))
  have key : ∀ F : Finset Mode, (∑ k ∈ F, kap k ^ m * Af (A.a n) k)^2 ≤ A.W m * (L^(m+1))^2 := by
    intro F
    set v : Mode → ℝ := fun k => ∏ j, (1 + (((k j:ℤ):ℝ)/L)^2)⁻¹ with hv
    have vpos : ∀ k, 0 < v k := fun k => Finset.prod_pos fun j _ => by positivity
    set y : Mode → ℝ := fun k => modeSq k / L^2 with hy
    have y0 : ∀ k, 0 ≤ y k := fun k => div_nonneg (modeSq_nn k) (sq_nonneg _)
    have h1 : (∑ k ∈ F, kap k ^ m * Af (A.a n) k)^2
        ≤ (∑ k ∈ F, v k) * ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹ := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun k _ => (vpos k).le)
        (fun k _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (vpos k).le)) (fun k _ => le_of_eq ?_)
      rw [mul_comm ((_ : ℝ)^2), ← mul_assoc, mul_inv_cancel₀ (vpos k).ne', one_mul]
    have h2 : ∑ k ∈ F, v k ≤ ((1+π)*L)^3 := lat3 (A.one_le n) F
    have h3 : ∀ k, (v k)⁻¹ ≤ (1 + y k)^3 := by
      intro k
      have e : (v k)⁻¹ = ∏ j : Fin 3, (1 + (((k j:ℤ):ℝ)/L)^2) := by
        simp only [hv]
        rw [← Finset.prod_inv_distrib]
        simp only [inv_inv]
      rw [e]
      have hb : ∀ j : Fin 3, 1 + (((k j:ℤ):ℝ)/L)^2 ≤ 1 + y k := by
        intro j
        rw [hy, div_pow]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        exact Finset.single_le_sum (f := fun i => (((k i : ℤ) : ℝ))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      refine (Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hb j)).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 : ∀ k, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹
        ≤ 3 * (2*π)^(2*m) * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (L^(2*r))⁻¹ * (modeSq k^(m+r) * modeE (A.a n) k) := by
      intro k
      have hAf : Af (A.a n) k ^ 2 ≤ 3 * modeE (A.a n) k := by
        unfold Af modeE
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖A.a n k 0‖ - ‖A.a n k 1‖), sq_nonneg (‖A.a n k 1‖ - ‖A.a n k 2‖),
          sq_nonneg (‖A.a n k 0‖ - ‖A.a n k 2‖)]
      have hk2 : (kap k ^ m)^2 = (2*π)^(2*m) * modeSq k ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, kap_sq]
        unfold waveSq
        rw [mul_pow, pow_mul]
        congr 1
        rw [show (4:ℝ) * π^2 = (2*π)^2 by ring]
      have hE : 0 ≤ modeE (A.a n) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h5 : (kap k ^ m * Af (A.a n) k)^2 ≤ (2*π)^(2*m) * modeSq k ^ m * (3 * modeE (A.a n) k) := by
        rw [mul_pow, hk2]
        exact mul_le_mul_of_nonneg_left hAf (mul_nonneg (by positivity) (pow_nonneg (modeSq_nn k) _))
      refine (mul_le_mul h5 (h3 k) (inv_nonneg.2 (vpos k).le)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (modeSq_nn k) _)) (mul_nonneg (by norm_num) hE))).trans
        (le_of_eq ?_)
      have e : (1 + y k)^3 = ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (L^(2*r))⁻¹ * modeSq k ^ r := by
        have c0 : Nat.choose 3 0 = 1 := rfl
        have c1' : Nat.choose 3 1 = 3 := rfl
        have c2 : Nat.choose 3 2 = 3 := rfl
        have c3 : Nat.choose 3 3 = 1 := rfl
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1', c2, c3, hy]
        have hne := hL.ne'
        push_cast
        field_simp
        ring
      rw [e, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]
      ring
    have h6 : ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹
        ≤ 3 * (2*π)^(2*m) * ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (A.Qs (m+r) * (L^(2*m+2) * (L^3)⁻¹)) := by
      refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h7 := A.moment n (m+r) F
      rw [← hLdef] at h7
      refine (mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (pow_nonneg hL.le _))).trans (le_of_eq ?_)
      have hne := hL.ne'
      rw [show 2*(m+r)+2 = (2*m+2) + 2*r by ring, pow_add]
      field_simp
    have h8 : 0 ≤ ∑ k ∈ F, (kap k ^ m * Af (A.a n) k)^2 * (v k)⁻¹ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (vpos k).le)
    refine h1.trans ((mul_le_mul h2 h6 h8 (pow_nonneg (mul_nonneg (by positivity) hL.le) _)).trans (le_of_eq ?_))
    unfold W
    have hne := hL.ne'
    have e : ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (A.Qs (m+r) * (L^(2*m+2) * (L^3)⁻¹))
        = (∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * A.Qs (m+r)) * (L^(2*m+2) * (L^3)⁻¹) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, show (L^(m+1))^2 = L^(2*m+2) by rw [← pow_mul]; congr 1; ring]
    field_simp
    try ring
  unfold nrm
  refine Real.tsum_le_of_sum_le (fun k => mul_nonneg (pow_nonneg (kap_nn k) _) (Af_nn _ _)) (fun F => ?_)
  have h := Real.le_sqrt_of_sq_le (key F)
  rwa [Real.sqrt_mul hW, Real.sqrt_sq (pow_nonneg hL.le _)] at h

variable (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
include hν hθ hθ1

lemma fam (n : ℕ) : ∃ w : ℝ → Field, Fam ν (A.a n) (gradSq (A.a n) *
    Real.exp (3 * (E37P20.eng (A.a n) * gradSq (A.a n)) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))) w := by
  obtain ⟨s1, s2, s3, _, hE, hG, _⟩ := A.datum n
  have hL := A.Lpos n
  refine family hν hθ hθ1 (A.a n) s1 s2 s3 (le_trans ?_ A.small)
  have h := mul_le_mul hE hG (tsum_nonneg fun k => mul_nonneg (waveSq_nn k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (inv_nonneg.2 hL.le) A.E1_nn)
  refine h.trans (le_of_eq ?_)
  have hne := hL.ne'
  field_simp

noncomputable def w (n : ℕ) : ℝ → Field := Classical.choose (A.fam hν hθ hθ1 n)

lemma wF (n : ℕ) : Fam ν (A.a n) (gradSq (A.a n) *
    Real.exp (3 * (E37P20.eng (A.a n) * gradSq (A.a n)) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))) (A.w hν hθ hθ1 n) :=
  Classical.choose_spec (A.fam hν hθ hθ1 n)

omit hν hθ hθ1 in
noncomputable def K : ℝ := A.G1 * Real.exp (3 * (A.E1 * A.G1) / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))

omit hν hθ hθ1 in
noncomputable def M (T : ℝ) : ℝ := 18 * A.I1^2 * T
  + 3/(2*π) * ((A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) + A.E1/(2*ν))

omit hν hθ in
lemma K_nn : 0 ≤ A.K := mul_nonneg A.G1_nn (Real.exp_pos _).le

lemma Kw_le (n : ℕ) : gradSq (A.a n) *
    Real.exp (3 * (E37P20.eng (A.a n) * gradSq (A.a n)) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) ≤ A.L n * A.K := by
  obtain ⟨_, _, _, _, hE, hG, _⟩ := A.datum n
  have hL := A.Lpos n
  have h1θ : 0 < 1 - θ := by linarith
  have hP : E37P20.eng (A.a n) * gradSq (A.a n) ≤ A.E1 * A.G1 := by
    have h := mul_le_mul hE hG (tsum_nonneg fun k => mul_nonneg (waveSq_nn k)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (inv_nonneg.2 hL.le) A.E1_nn)
    refine h.trans (le_of_eq ?_)
    have hne := hL.ne'
    field_simp
  unfold K
  rw [← mul_assoc (A.L n)]
  refine mul_le_mul hG (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (Real.exp_pos _).le (mul_nonneg hL.le A.G1_nn)

lemma intN (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0:ℝ)..((A.L n)⁻¹^2 * T), nrm 0 (A.w hν hθ hθ1 n s)^2 ≤ A.M T := by
  have hL := A.Lpos n
  obtain ⟨s1, s2, s3, _, hE, hG, hA0, _⟩ := A.datum n
  set L := A.L n with hLdef
  set S := L⁻¹^2 * T with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) hT
  have F := A.wF hν hθ hθ1 n
  have h := nrm0_int hν hS0 s1 s2 s3 (F.mild S hS0) (lam := L) hL
  have hH := F.intH S hS0
  have hGi := F.intG S hS0
  have hKw := A.Kw_le hν hθ hθ1 n
  rw [← hLdef] at hKw
  have hKw0 : 0 ≤ gradSq (A.a n) *
      Real.exp (3 * (E37P20.eng (A.a n) * gradSq (A.a n)) / (512 * π ^ 2 * ν ^ 4 * (1 - θ))) :=
    mul_nonneg (tsum_nonneg fun k => mul_nonneg (waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Real.exp_pos _).le
  have heng0 : 0 ≤ E37P20.eng (A.a n) := tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE1 := A.E1_nn
  have hK := A.K_nn hθ1
  have hH' : ∫ s in (0:ℝ)..S, lapSq (A.w hν hθ hθ1 n s)
      ≤ L * (A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) := by
    refine hH.trans ?_
    have h1 : gradSq (A.a n) / ν ≤ L * A.G1 / ν := div_le_div_of_nonneg_right hG hν.le
    have h2 := pow_le_pow_left₀ hKw0 hKw 2
    have h3 : 3 * (gradSq (A.a n) * Real.exp (3 * (E37P20.eng (A.a n) * gradSq (A.a n))
          / (512 * π ^ 2 * ν ^ 4 * (1 - θ)))) ^ 2 * E37P20.eng (A.a n)
        ≤ 3 * (L * A.K)^2 * (L⁻¹ * A.E1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hE heng0 (by positivity)
    have h4 := div_le_div_of_nonneg_right h3 (show (0:ℝ) ≤ 32 * π^2 * ν^5 by positivity)
    refine (add_le_add h1 h4).trans (le_of_eq ?_)
    have hne := hL.ne'
    field_simp
  have hG' : ∫ s in (0:ℝ)..S, gradSq (A.w hν hθ hθ1 n s) ≤ L⁻¹ * A.E1 / (2*ν) :=
    hGi.trans (div_le_div_of_nonneg_right hE (by positivity))
  have hA : Af (A.a n) 0 ^2 ≤ (3 * A.I1)^2 := pow_le_pow_left₀ (Af_nn _ _) hA0 2
  have hST : S ≤ T := mul_le_of_le_one_left hT (pow_le_one₀ (inv_nonneg.2 hL.le) (inv_le_one_of_one_le₀ (A.one_le n)))
  have h5 : 2 * Af (A.a n) 0 ^2 * S ≤ 18 * A.I1^2 * T := by
    have h6 := mul_le_mul (mul_le_mul_of_nonneg_left hA (show (0:ℝ) ≤ 2 by norm_num)) hST hS0
      (by positivity)
    refine h6.trans (le_of_eq (by ring))
  have h7 : 3 / (2 * π * L) * ((∫ s in (0:ℝ)..S, lapSq (A.w hν hθ hθ1 n s))
        + L ^ 2 * ∫ s in (0:ℝ)..S, gradSq (A.w hν hθ hθ1 n s))
      ≤ 3/(2*π) * ((A.G1/ν + 3 * A.K^2 * A.E1/(32 * π^2 * ν^5)) + A.E1/(2*ν)) := by
    have h8 := add_le_add hH' (mul_le_mul_of_nonneg_left hG' (sq_nonneg L))
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
    have hne := hL.ne'
    have hp := Real.pi_pos.ne'
    field_simp
  unfold M
  linarith

omit hν hθ hθ1 in
noncomputable def Bw (T : ℝ) (m : ℕ) : ℝ := Real.sqrt (A.W m) * Real.exp (4^(m+2)/ν * A.M T)

lemma base (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Base ν ((A.L n)⁻¹^2 * T) (A.L n) (A.Bw T) (A.w hν hθ hθ1 n) := by
  have hL := A.Lpos n
  obtain ⟨s1, _, _, _, _, _, _⟩ := A.datum n
  set S := (A.L n)⁻¹^2 * T with hS
  have hS0 : 0 < S := mul_pos (pow_pos (inv_pos.2 hL) 2) hT
  have F := A.wF hν hθ hθ1 n
  have hmild := F.mild S hS0.le
  have hD : ∀ m, E35P3R.DiffN S m (A.w hν hθ hθ1 n) := fun m =>
    E35P3S.diffN_u ν S hν hS0.le (A.a n) s1 _ hmild m
  refine ⟨hS0, hL, hD, fun m s hs => ?_⟩
  have hreg : E35P3R.Reg S (A.w hν hθ hθ1 n) := E35P3R.DiffN.reg S 0 (hD 0)
  have h1 := nrm_growth hν hS0.le s1 hmild m s hs
  have h2 : ∫ r in (0:ℝ)..s, nrm 0 (A.w hν hθ hθ1 n r)^2 ≤ A.M T := by
    refine le_trans ?_ (A.intN hν hθ hθ1 n hT.le)
    rw [← hS]
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((cont_nrm hreg 0).pow 2).intervalIntegrable_of_Icc hS0.le)
  have h3 : Real.exp (4^(m+2)/ν * ∫ r in (0:ℝ)..s, nrm 0 (A.w hν hθ hθ1 n r)^2)
      ≤ Real.exp (4^(m+2)/ν * A.M T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (div_nonneg (by positivity) hν.le))
  refine h1.trans ((mul_le_mul (A.wiener n m) h3 (Real.exp_pos _).le
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hL.le _))).trans (le_of_eq ?_))
  unfold Bw
  ring

lemma real_w (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : IsRealField (A.w hν hθ hθ1 n s) := by
  obtain ⟨_, _, s3, _⟩ := A.datum n
  exact Jacobs.Geometry.Preserve.real_preserved 2 ν s _ _ (by norm_num) hν
    ((A.wF hν hθ hθ1 n).mild s hs) s3 s ⟨hs, le_rfl⟩

lemma div_w (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : DivFree (A.w hν hθ hθ1 n s) := by
  obtain ⟨_, s2, _⟩ := A.datum n
  exact mild_divFree hν.le hs ((A.wF hν hθ hθ1 n).mild s hs) s2 s ⟨hs, le_rfl⟩

lemma diff_w (n : ℕ) {S : ℝ} (hS : 0 ≤ S) (m : ℕ) : E35P3R.DiffN S m (A.w hν hθ hθ1 n) := by
  obtain ⟨s1, _⟩ := A.datum n
  exact E35P3S.diffN_u ν S hν hS (A.a n) s1 _ ((A.wF hν hθ hθ1 n).mild S hS) m

lemma rdf_src (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (b : Idx) : E35P4D.RDF (src ν (A.w hν hθ hθ1 n) b s) := by
  have hS : 0 ≤ s + 1 := by linarith
  exact E35P4F.rdf_of_reg (E35P3R.DiffN.reg (s+1) 0 (diffN_src hS (A.diff_w hν hθ hθ1 n hS) b 0))
    ⟨hs, by linarith⟩

noncomputable def F (n : ℕ) (b : Idx) (z : ℝ × E) : E :=
  ((A.L n)⁻¹)^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b ((A.L n)⁻¹^2 * z.1))
    ((A.L n)⁻¹ • (z.2 + E37P21.centre (A.L n)))

lemma jetsF (n : ℕ) : Jets Idx tdI sdI (A.F hν hθ hθ1 n) := by
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  refine ⟨fun b t ht x => ?_, fun b t ht x => ?_⟩
  · set s0 := c^2 * t with hs0
    have s00 : 0 ≤ s0 := mul_nonneg (sq_nonneg _) ht
    set S := s0 + 1 with hS
    have hS0 : 0 < S := by linarith
    have hD := A.diff_w hν hθ hθ1 n hS0.le
    have h1 : E35P3R.DerivOK S (A.w hν hθ hθ1 n) (D ν (A.w hν hθ hθ1 n) 1) :=
      derivOK_one hS0.le ((A.wF hν hθ hθ1 n).mild S hS0.le)
    set y := c • (x + E37P21.centre (A.L n)) with hy
    have h := hasDeriv_synth hS0.le (E35P3R.DiffN.reg S 0 (diffN_src (ν := ν) hS0.le hD b 0))
      (E35P3R.DiffN.reg S 0 (diffN_src (ν := ν) hS0.le hD (tdI b) 0)) (derivOK_src hS0 hD h1 b) y
      (t := s0) ⟨s00, by linarith⟩
    have h' := h.mono_of_mem_nhdsWithin (s := Ici 0)
      (mem_nhdsWithin.2 ⟨Iio S, isOpen_Iio, show s0 < S by linarith, fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩)
    have hm : HasDerivWithinAt (fun s : ℝ => c^2 * s) (c^2) (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici (0:ℝ))).const_mul (c^2)
    have hmaps : MapsTo (fun s : ℝ => c^2 * s) (Ici 0) (Ici 0) := fun s hs => mem_Ici.2 (mul_nonneg (sq_nonneg c) (mem_Ici.1 hs))
    have h2 := (h'.scomp t hm hmaps).const_smul (c^(ex b))
    refine h2.congr_deriv ?_
    show c^(ex b) • (c^2 • synth (src ν (A.w hν hθ hθ1 n) (tdI b) s0) y)
      = c^(ex (tdI b)) • synth (src ν (A.w hν hθ hθ1 n) (tdI b) s0) y
    rw [ex_td, pow_add, mul_smul]
  · have s00 : 0 ≤ c^2 * t := mul_nonneg (sq_nonneg _) ht
    have h := hasFDerivAt_synthF (A.rdf_src hν hθ hθ1 n s00 b) (c^(ex b)) c (E37P21.centre (A.L n)) x
    refine h.congr_fderiv ?_
    congr 1
    funext i
    show (c^(ex b) * c) • synth (dspF i (src ν (A.w hν hθ hθ1 n) b (c^2 * t))) (c • (x + E37P21.centre (A.L n)))
      = c^(ex (sdI i b)) • synth (src ν (A.w hν hθ hθ1 n) (sdI i b) (c^2 * t)) (c • (x + E37P21.centre (A.L n)))
    rw [src_sd, ex_sd, pow_succ c (ex b)]

lemma Fbound (b : Idx) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ∀ x, ‖A.F hν hθ hθ1 n b (t,x)‖ ≤ C := by
  have hT1 : 0 < T + 1 := by linarith
  have hB : ∀ m, 0 ≤ A.Bw (T+1) m := fun m => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  set N := b.2.2 0 + b.2.2 1 + b.2.2 2 with hN
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ s ∈ Icc 0 ((A.L n)⁻¹^2 * (T+1)),
      nrm N (if b.1 then Dp ν (A.w hν hθ hθ1 n) b.2.1 s else D ν (A.w hν hθ hθ1 n) b.2.1 s)
        ≤ C * (A.L n)^(ex b) := by
    cases hb : b.1
    · obtain ⟨C, hC, h⟩ := tower_bound ν (A.Bw (T+1)) hB b.2.1 N
      refine ⟨C, hC, fun n s hs => ?_⟩
      have h1 := h _ _ _ (A.base hν hθ hθ1 n hT1) s hs
      have e : ex b = N + 2 * b.2.1 + 1 := by
        unfold ex; rw [hb, hN]; simp; omega
      rw [e]
      simpa using h1
    · obtain ⟨C, hC, h⟩ := pressure_bound ν (A.Bw (T+1)) hB b.2.1 N
      refine ⟨C, hC, fun n s hs => ?_⟩
      have h1 := h _ _ _ (A.base hν hθ hθ1 n hT1) (fun r hr => A.div_w hν hθ hθ1 n hr.1) s hs
      have e : ex b = N + 2 * b.2.1 + 2 := by
        unfold ex; rw [hb, hN]; simp; omega
      rw [e]
      simpa using h1
  obtain ⟨C, hC, h⟩ := key
  refine ⟨C, fun n t ht x => ?_⟩
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  have s00 : 0 ≤ c^2 * t := mul_nonneg (sq_nonneg _) ht.1
  have hs : c^2 * t ∈ Icc 0 (c^2 * (T+1)) :=
    ⟨s00, mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sq_nonneg _)⟩
  have h1 := h n _ hs
  have hr1 := A.rdf_src hν hθ hθ1 n s00 b
  have hr2 : E35P4D.RDF (if b.1 then Dp ν (A.w hν hθ hθ1 n) b.2.1 (c^2*t)
      else D ν (A.w hν hθ hθ1 n) b.2.1 (c^2*t)) := by
    have h := A.rdf_src hν hθ hθ1 n s00 (b.1, b.2.1, 0)
    unfold src at h
    rwa [Dsp_zero] at h
  show ‖c^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b (c^2*t)) (c • (x + E37P21.centre (A.L n)))‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hL.le) _)]
  have h2 := (norm_synth_le hr1 (c • (x + E37P21.centre (A.L n)))).trans ((nrm_Dsp b.2.2 hr2 hr1).trans h1)
  refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 hL.le) _)).trans (le_of_eq ?_)
  rw [inv_pow]
  field_simp

noncomputable def Bnd (b : Idx) (T : ℝ) : ℝ :=
  if h : 0 ≤ T then Classical.choose (A.Fbound hν hθ hθ1 b T h) else 0

lemma hBnd (n : ℕ) (b : Idx) (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖A.F hν hθ hθ1 n b (t,x)‖ ≤ A.Bnd hν hθ hθ1 b T := by
  unfold Bnd
  rw [dif_pos hT]
  exact Classical.choose_spec (A.Fbound hν hθ hθ1 b T hT) n

lemma smoothF (n : ℕ) (b : Idx) : ContDiffOn ℝ (⊤ : ℕ∞) (A.F hν hθ hθ1 n b) hsp := by
  obtain ⟨φ, G, _, hlim, hsm, _⟩ := compactness (td := tdI) (sd := sdI) (fun _ => A.F hν hθ hθ1 n)
    (fun _ => A.jetsF hν hθ hθ1 n) (A.Bnd hν hθ hθ1) (fun _ b T hT => A.hBnd hν hθ hθ1 n b T hT)
  refine (hsm b).congr fun z hz => ?_
  exact tendsto_nhds_unique tendsto_const_nhds (hlim b z hz)

lemma F_eq (n : ℕ) (b : Idx) (t : ℝ) (x : E) : A.F hν hθ hθ1 n b (t,x)
    = ((A.L n)⁻¹)^(ex b) • synth (src ν (A.w hν hθ hθ1 n) b ((A.L n)⁻¹^2 * t))
      ((A.L n)⁻¹ • (x + E37P21.centre (A.L n))) := rfl

lemma njF (n : ℕ) : NSJets ν (A.F hν hθ hθ1 n) := by
  have hL := A.Lpos n
  set c := (A.L n)⁻¹ with hc
  refine ⟨A.jetsF hν hθ hθ1 n, fun t x ht => ?_, fun t x ht => ?_⟩
  all_goals
    set s := c^2 * t with hs
    have s00 : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
    set y := c • (x + E37P21.centre (A.L n)) with hy
    set g := A.w hν hθ hθ1 n s with hg
    have e0 : src ν (A.w hν hθ hθ1 n) b0 s = g := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    have e2 : ∀ j, src ν (A.w hν hθ hθ1 n) (sdI j b0) s = dspF j g := fun j => by rw [src_sd, e0]
    have r0 : E35P4D.RDF g := e0 ▸ A.rdf_src hν hθ hθ1 n s00 b0
    have r2 : ∀ j, E35P4D.RDF (dspF j g) := fun j => e2 j ▸ A.rdf_src hν hθ hθ1 n s00 (sdI j b0)
    have F2 : ∀ j, A.F hν hθ hθ1 n (sdI j b0) (t,x) = c^2 • synth (dspF j g) y := fun j => by
      rw [F_eq, ← hc, ← hs, ← hy, e2, ex_sd]
      rfl
  · have e1 : src ν (A.w hν hθ hθ1 n) (tdI b0) s = D ν (A.w hν hθ hθ1 n) 1 s := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 1 s) = _
      rw [Dsp_zero]
    have e3 : ∀ j, src ν (A.w hν hθ hθ1 n) (sdI j (sdI j b0)) s = dspF j (dspF j g) := fun j => by
      rw [src_sd, e2]
    have ep : src ν (A.w hν hθ hθ1 n) pb s = Dp ν (A.w hν hθ hθ1 n) 0 s := by
      show Dsp 0 (Dp ν (A.w hν hθ hθ1 n) 0 s) = _
      rw [Dsp_zero]
    have e4 : ∀ i, src ν (A.w hν hθ hθ1 n) (sdI i pb) s = dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s) := fun i => by
      rw [src_sd, ep]
    have F0 : A.F hν hθ hθ1 n b0 (t,x) = c • synth g y := by
      rw [F_eq, ← hc, ← hs, ← hy, e0, show ex b0 = 1 from rfl, pow_one]
    have F1 : A.F hν hθ hθ1 n (tdI b0) (t,x) = c^3 • synth (D ν (A.w hν hθ hθ1 n) 1 s) y := by
      rw [F_eq, ← hc, ← hs, ← hy, e1, ex_td]
      rfl
    have F3 : ∀ j, A.F hν hθ hθ1 n (sdI j (sdI j b0)) (t,x) = c^3 • synth (dspF j (dspF j g)) y := fun j => by
      rw [F_eq, ← hc, ← hs, ← hy, e3, ex_sd, ex_sd]
      rfl
    have F4 : ∀ i, A.F hν hθ hθ1 n (sdI i pb) (t,x)
        = c^3 • synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y := fun i => by
      rw [F_eq, ← hc, ← hs, ← hy, e4, ex_sd]
      rfl
    have eP : Dp ν (A.w hν hθ hθ1 n) 0 s = presF (nonlin g) := by
      unfold Dp
      congr 1
      rw [hg, ← nonlin2_self]
      funext k i
      unfold NL
      simp [D_zero]
    have core := core_pde (ν := ν) (d1 := D ν (A.w hν hθ hθ1 n) 1 s) (P := Dp ν (A.w hν hθ hθ1 n) 0 s)
      r0 (A.real_w hν hθ hθ1 n s00) (A.div_w hν hθ hθ1 n s00) r2
      (fun j => e3 j ▸ A.rdf_src hν hθ hθ1 n s00 (sdI j (sdI j b0)))
      (e1 ▸ A.rdf_src hν hθ hθ1 n s00 (tdI b0))
      (fun i => e4 i ▸ A.rdf_src hν hθ hθ1 n s00 (sdI i pb))
      (D_one ν (A.w hν hθ hθ1 n) s) eP y
    have h1 : ∀ j : Fin 3, (c • synth g y) j • (c^2 • synth (dspF j g) y)
        = c^3 • ((synth g y) j • synth (dspF j g) y) := fun j => by
      rw [PiLp.smul_apply, smul_eq_mul, smul_smul, smul_smul]
      congr 1
      ring
    have h2 : ∀ i : Fin 3, (c^3 • synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y) 0 • Clay.NavierStokes.e i
        = c^3 • ((synth (dspF i (Dp ν (A.w hν hθ hθ1 n) 0 s)) y) 0 • Clay.NavierStokes.e i) := fun i => by
      rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
    rw [F0, F1]
    simp only [F2, F3, F4, h1, h2, ← Finset.smul_sum]
    rw [← smul_add, core, smul_sub, smul_comm]
  · have h := core_div r0 (A.div_w hν hθ hθ1 n s00) r2 y
    have e : ∀ j : Fin 3, (A.F hν hθ hθ1 n (sdI j b0) (t,x)) j = c^2 * (synth (dspF j g) y) j := fun j => by
      rw [F2, PiLp.smul_apply, smul_eq_mul]
    simp only [e, ← Finset.mul_sum, h, mul_zero]

lemma U_eq (n : ℕ) (t : ℝ) (x : E) : A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))
    = (A.L n)⁻¹ • synth (A.w hν hθ hθ1 n ((A.L n)⁻¹^2 * t)) ((A.L n)⁻¹ • x) := by
  rw [F_eq, neg_add_cancel_right, show ex b0 = 1 from rfl, pow_one]
  congr 2
  show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 _) = _
  rw [Dsp_zero, D_zero]

lemma U_zero (n : ℕ) (x : E) : A.F hν hθ hθ1 n b0 (0, x + -E37P21.centre (A.L n)) = A.c n x := by
  have hL := A.Lpos n
  obtain ⟨_, _, _, s4, _⟩ := A.datum n
  rw [U_eq, mul_zero, ((A.wF hν hθ hθ1 n).mild 0 le_rfl).initial, s4]
  show (A.L n)⁻¹ • (A.L n • A.c n (A.L n • ((A.L n)⁻¹ • x))) = A.c n x
  rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

lemma energy_n (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in E37P21.cubeL (A.L n), ‖A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))‖^2 ≤ A.E1 := by
  have hL := A.Lpos n
  have sol := sol_of_jets (A.njF hν hθ hθ1 n) (-E37P21.centre (A.L n))
  have per : ∀ t : ℝ, ∀ (j : Fin 3) (x : E),
      A.F hν hθ hθ1 n b0 (t, x + A.L n • Clay.NavierStokes.e j + -E37P21.centre (A.L n))
        = A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n)) := by
    intro t j x
    rw [U_eq, U_eq]
    congr 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    exact E35P4F.synth_period _ _ j
  have perP : ∀ t : ℝ, ∀ (j : Fin 3) (x : E),
      A.F hν hθ hθ1 n pb (t, x + A.L n • Clay.NavierStokes.e j + -E37P21.centre (A.L n))
        = A.F hν hθ hθ1 n pb (t, x + -E37P21.centre (A.L n)) := by
    intro t j x
    rw [F_eq, F_eq, neg_add_cancel_right, neg_add_cancel_right]
    congr 1
    rw [smul_add, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    exact E35P4F.synth_period _ _ j
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E => (z.1, z.2 + -E37P21.centre (A.L n))) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have smU : SmoothHalf (fun t x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))) :=
    (A.smoothF hν hθ hθ1 n b0).comp hmap.contDiffOn (fun z hz => hz)
  have smP : SmoothHalf (fun t x => A.F hν hθ hθ1 n pb (t, x + -E37P21.centre (A.L n)) 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((A.smoothF hν hθ hθ1 n pb).comp hmap.contDiffOn (fun z hz => hz))
  have h := E37P21.energy_equality hL _ _ sol.1 sol.2 (fun t _ j x => per t j x)
    (fun t _ j x => congrArg (fun v : E => v 0) (perP t j x)) smU smP ht
  unfold E37P21.eL at h
  have h0 : (fun x => ‖A.F hν hθ hθ1 n b0 (0, x + -E37P21.centre (A.L n))‖^2) = fun x => ‖A.c n x‖^2 := by
    funext x; rw [U_zero]
  rw [h0] at h
  have hd : 0 ≤ ∫ s in (0:ℝ)..t, E37P21.dL (A.L n) (fun x => A.F hν hθ hθ1 n b0 (s, x + -E37P21.centre (A.L n))) :=
    intervalIntegral.integral_nonneg ht fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have := A.energy n
  have : 0 ≤ 2 * ν * ∫ s in (0:ℝ)..t, E37P21.dL (A.L n)
      (fun x => A.F hν hθ hθ1 n b0 (s, x + -E37P21.centre (A.L n))) := mul_nonneg (by positivity) hd
  linarith

lemma grad_n (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E37P21.dL (A.L n) (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))) ≤ A.K := by
  have hL := A.Lpos n
  set L := A.L n with hLdef
  set s := L⁻¹^2 * t with hs
  have s00 : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
  set g := A.w hν hθ hθ1 n s with hg
  have r0 : E35P4D.RDF g := by
    have h := A.rdf_src hν hθ hθ1 n s00 b0
    have e : src ν (A.w hν hθ hθ1 n) b0 s = g := by
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    rwa [e] at h
  have r2 : ∀ j, E35P4D.RDF (dspF j g) := fun j => by
    have h := A.rdf_src hν hθ hθ1 n s00 (sdI j b0)
    have e : src ν (A.w hν hθ hθ1 n) (sdI j b0) s = dspF j g := by
      rw [src_sd]
      congr 1
      show Dsp 0 (D ν (A.w hν hθ hθ1 n) 0 s) = g
      rw [Dsp_zero, D_zero]
    rwa [e] at h
  set Wv : E → E := synth g with hWv
  have hWs : ContDiff ℝ (⊤ : ℕ∞) Wv := smooth_synth r0
  have hsdf : SmoothDivFree Wv := by
    refine ⟨hWs, fun x => ?_⟩
    unfold Clay.NavierStokes.div
    rw [← core_div r0 (A.div_w hν hθ hθ1 n s00) r2 x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_eq]
    unfold Clay.NavierStokes.dx
    rw [show Clay.NavierStokes.e j = E35P4C.ev j from rfl, hWv, fderiv_synth_ev r0]
  have hper : Clay.NavierStokes.PeriodicDatum Wv := fun j x => E35P4F.synth_period _ _ j
  have hgw : gradSq g = E37P21.physG Wv := by
    rw [← E37P21.gradSq_coeff hsdf hper]
    have hnm : noMean (coeff (E34P4.shiftMean Wv)) = noMean g := by
      funext k i
      unfold noMean
      by_cases hk : k = 0
      · simp [hk]
      · simp only [if_neg hk]
        rw [E34P4.coeff_shiftMean_ne Wv k hk i]
        have hsum : ∀ a, Summable (fun k : Mode => ‖g k a‖) := fun a =>
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_Af g k a) (summable_A r0)
        have h := E37P21.coeff_synth_shift (A.real_w hν hθ hθ1 n s00) hsum 0 0 k hk i
        simp only [sub_zero, add_zero] at h
        rw [hWv, h]
        have : E34P4.ch k (0 : E) = 1 := by
          unfold E34P4.ch
          simp
        rw [this, one_mul]
    rw [← gradSq_noMean g, ← hnm, gradSq_noMean]
  have hd : E37P21.dL L (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre L)) = L⁻¹ * E37P21.physG Wv := by
    have eU : (fun x => A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre L)) = fun x => L⁻¹ • Wv (L⁻¹ • x) := by
      funext x
      rw [hLdef, U_eq]
    rw [eU]
    unfold E37P21.dL E37P21.physG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ x, ‖dx (fun y => L⁻¹ • Wv (L⁻¹ • y)) j x‖ ^ 2
        = (L⁻¹) ^ 4 * (fun y => ‖dx Wv j (L⁻¹ • y)‖ ^ 2) x := by
      intro x
      rw [E37P21.dx_scale Wv (E37P21.smooth_diff hWs), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      show (L⁻¹ * L⁻¹) ^ 2 * ‖dx Wv j (L⁻¹ • x)‖ ^ 2 = (L⁻¹) ^ 4 * ‖dx Wv j (L⁻¹ • x)‖ ^ 2
      ring
    simp_rw [e]
    have hcs := E37P21.cube_scale_integral hL (fun y => ‖dx Wv j (L⁻¹ • y)‖ ^ 2)
    simp only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul, smul_eq_mul] at hcs
    have hback : ∫ y in E37P21.cubeL L, ‖dx Wv j (L⁻¹ • y)‖ ^ 2 = L ^ 3 * ∫ x in E34P4.cube, ‖dx Wv j x‖ ^ 2 := by
      rw [hcs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]
    rw [integral_const_mul, hback]
    have hne := hL.ne'
    field_simp
  have hb := (A.wF hν hθ hθ1 n).grad s s00
  have hKw := A.Kw_le hν hθ hθ1 n
  rw [← hLdef] at hKw
  rw [hd, ← hgw]
  refine (mul_le_mul_of_nonneg_left (hb.trans hKw) (inv_nonneg.2 hL.le)).trans (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

omit hν hθ hθ1 in
lemma ball_le (n : ℕ) (f : E → ℝ) (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, f (x + E37P21.centre (A.L n)) ≤ ∫ y in E37P21.cubeL (A.L n), f y := by
  set ce := E37P21.centre (A.L n) with hce
  have e1 : (fun x : E => x + ce) ⁻¹' closedBall ce r = closedBall 0 r := by
    ext x
    simp [dist_eq_norm]
  have h1 := (measurePreserving_add_right (volume : Measure E) ce).setIntegral_preimage_emb
    (MeasurableEquiv.addRight ce).measurableEmbedding f (closedBall ce r)
  rw [e1] at h1
  rw [h1]
  refine setIntegral_mono_set (E37P21.cubeL_integrable f hf) (Filter.Eventually.of_forall f0)
    (Filter.Eventually.of_forall fun x hx => ?_)
  intro i
  have h2 : |x i - A.L n / 2| ≤ r := by
    have h3 := E37P21.coord_le (x - ce) i
    have e : (x - ce) i = x i - A.L n / 2 := by
      rw [PiLp.sub_apply, hce, E37P21.centre_apply]
    rw [e] at h3
    exact h3.trans (by simpa [dist_eq_norm] using mem_closedBall.1 hx)
  obtain ⟨a, b⟩ := abs_le.1 h2
  exact ⟨by linarith, by linarith⟩

lemma ball_energy (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, ‖A.F hν hθ hθ1 n b0 (t,x)‖^2 ≤ A.E1 := by
  have hc : Continuous (fun x => ‖A.F hν hθ hθ1 n b0 (t, x + -E37P21.centre (A.L n))‖^2) :=
    (((cont_slice (A.jetsF hν hθ hθ1 n) b0 ht).comp (continuous_id.add continuous_const)).norm).pow 2
  have h := A.ball_le n _ hc (fun _ => sq_nonneg _) hr
  simp only [add_neg_cancel_right] at h
  exact h.trans (A.energy_n hν hθ hθ1 n ht)

lemma ball_grad (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r < A.L n / 2) :
    ∫ x in closedBall (0:E) r, ∑ j, ‖A.F hν hθ hθ1 n (sdI j b0) (t,x)‖^2 ≤ A.K := by
  have hc : ∀ j, Continuous (fun x => ‖A.F hν hθ hθ1 n (sdI j b0) (t, x)‖^2) := fun j =>
    ((cont_slice (A.jetsF hν hθ hθ1 n) _ ht).norm).pow 2
  rw [integral_finsetSum]
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (A.grad_n hν hθ hθ1 n ht)
    have hc' : Continuous (fun x => ‖A.F hν hθ hθ1 n (sdI j b0) (t, x + -E37P21.centre (A.L n))‖^2) :=
      (hc j).comp (continuous_id.add continuous_const)
    have h := A.ball_le n _ hc' (fun _ => sq_nonneg _) hr
    simp only [add_neg_cancel_right] at h
    refine h.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    simp only
    rw [dx_jet (A.jetsF hν hθ hθ1 n) b0 ht]
  · intro j _
    exact (hc j).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

omit hν hθ hθ1 in
lemma whole_of_balls (f : E → ℝ) (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x) (C : ℝ)
    (h : ∀ m : ℕ, ∫ x in closedBall (0:E) (m:ℝ), f x ≤ C) : Integrable f ∧ ∫ x, f x ≤ C := by
  have hcov : AECover (volume : Measure E) atTop (fun m : ℕ => closedBall (0:E) (m:ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hi : Integrable f := by
    refine hcov.integrable_of_integral_norm_bounded C
      (fun m => hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall fun m => ?_)
    have e : (fun x => ‖f x‖) = f := funext fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (f0 x)]
    rw [e]
    exact h m
  exact ⟨hi, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hi) h⟩

theorem solution : ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
    NSEq ν u p zeroForce ∧ Clay.NavierStokes.DivFree u ∧ Initial u c0 ∧ SmoothHalf u ∧ SmoothHalf p ∧
      Clay.NavierStokes.FiniteEnergy u ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖u t x‖^2) ∧ ∫ x, ‖u t x‖^2 ≤ A.E1) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖dx (u t) j x‖^2) ∧ ∫ x, ∑ j, ‖dx (u t) j x‖^2 ≤ A.K) := by
  obtain ⟨φ, G, hφ, hlim, hsm, hG⟩ := compactness (td := tdI) (sd := sdI) (A.F hν hθ hθ1)
    (A.jetsF hν hθ hθ1) (A.Bnd hν hθ hθ1) (fun n b T hT => A.hBnd hν hθ hθ1 n b T hT)
  have NS : NSJets ν G := by
    refine ⟨hG, fun t x ht => ?_, fun t x ht => ?_⟩
    · have h1 : Tendsto (fun n => A.F hν hθ hθ1 (φ n) (tdI b0) (t,x)
            + ∑ j, (A.F hν hθ hθ1 (φ n) b0 (t,x)) j • A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)) atTop
          (𝓝 (G (tdI b0) (t,x) + ∑ j, (G b0 (t,x)) j • G (sdI j b0) (t,x))) :=
        (hlim _ (t,x) ht).add (tendsto_finsetSum _ fun j _ =>
          (((PiLp.continuous_apply 2 _ j).tendsto _).comp (hlim b0 (t,x) ht)).smul (hlim _ (t,x) ht))
      have h2 : Tendsto (fun n => ν • ∑ j, A.F hν hθ hθ1 (φ n) (sdI j (sdI j b0)) (t,x)
            - ∑ i, (A.F hν hθ hθ1 (φ n) (sdI i pb) (t,x)) 0 • Clay.NavierStokes.e i) atTop
          (𝓝 (ν • ∑ j, G (sdI j (sdI j b0)) (t,x) - ∑ i, (G (sdI i pb) (t,x)) 0 • Clay.NavierStokes.e i)) :=
        ((tendsto_finsetSum _ fun j _ => hlim _ (t,x) ht).const_smul ν).sub
          (tendsto_finsetSum _ fun i _ =>
            (((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hlim (sdI i pb) (t,x) ht)).smul_const _)
      exact tendsto_nhds_unique h1 (h2.congr fun n => ((A.njF hν hθ hθ1 (φ n)).pde t x ht).symm)
    · have h1 : Tendsto (fun n => ∑ j, (A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)) j) atTop
          (𝓝 (∑ j, (G (sdI j b0) (t,x)) j)) :=
        tendsto_finsetSum _ fun j _ => ((PiLp.continuous_apply 2 _ j).tendsto _).comp (hlim _ (t,x) ht)
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ((A.njF hν hθ hθ1 (φ n)).dvg t x ht).symm)
  have sol := sol_of_jets NS 0
  simp only [add_zero] at sol
  have hsmU : SmoothHalf (fun t x => G b0 (t,x)) := hsm b0
  have hsmP : SmoothHalf (fun t x => G pb (t,x) 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).contDiff.comp_contDiffOn (hsm pb)
  have hLt : Tendsto (fun n => A.L (φ n)) atTop atTop := A.tends.comp hφ.tendsto_atTop
  have hfar : ∀ r : ℝ, ∀ᶠ n in atTop, r < A.L (φ n) / 2 := fun r => by
    filter_upwards [hLt.eventually_gt_atTop (2*r)] with n hn
    linarith
  have hE : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖G b0 (t,x)‖^2) ∧ ∫ x, ‖G b0 (t,x)‖^2 ≤ A.E1 := by
    intro t ht
    refine whole_of_balls _ (((cont_slice hG b0 ht).norm).pow 2) (fun _ => sq_nonneg _) _ fun m => ?_
    have : IsFiniteMeasure (volume.restrict (closedBall (0:E) (m:ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hconv : Tendsto (fun n => ∫ x in closedBall (0:E) (m:ℝ), ‖A.F hν hθ hθ1 (φ n) b0 (t,x)‖^2) atTop
        (𝓝 (∫ x in closedBall (0:E) (m:ℝ), ‖G b0 (t,x)‖^2)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (A.Bnd hν hθ hθ1 b0 t)^2)
        (fun n => ((((cont_slice (A.jetsF hν hθ hθ1 (φ n)) b0 ht).norm).pow 2).aestronglyMeasurable))
        (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ((hlim b0 (t,x) ht).norm).pow 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.hBnd hν hθ hθ1 (φ n) b0 t ht t ⟨ht, le_rfl⟩ x) 2
    refine le_of_tendsto hconv ?_
    filter_upwards [hfar m] with n hn using A.ball_energy hν hθ hθ1 (φ n) ht hn
  have hGr : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ j, ‖G (sdI j b0) (t,x)‖^2) ∧
      ∫ x, ∑ j, ‖G (sdI j b0) (t,x)‖^2 ≤ A.K := by
    intro t ht
    refine whole_of_balls _ (continuous_finsetSum _ fun j _ => ((cont_slice hG _ ht).norm).pow 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _ fun m => ?_
    have : IsFiniteMeasure (volume.restrict (closedBall (0:E) (m:ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hconv : Tendsto (fun n => ∫ x in closedBall (0:E) (m:ℝ), ∑ j, ‖A.F hν hθ hθ1 (φ n) (sdI j b0) (t,x)‖^2)
        atTop (𝓝 (∫ x in closedBall (0:E) (m:ℝ), ∑ j, ‖G (sdI j b0) (t,x)‖^2)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ∑ j, (A.Bnd hν hθ hθ1 (sdI j b0) t)^2)
        (fun n => (continuous_finsetSum _ fun j _ =>
          ((cont_slice (A.jetsF hν hθ hθ1 (φ n)) _ ht).norm).pow 2).aestronglyMeasurable)
        (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => tendsto_finsetSum _ fun j _ => ((hlim _ (t,x) ht).norm).pow 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (A.hBnd hν hθ hθ1 (φ n) (sdI j b0) t ht t ⟨ht, le_rfl⟩ x) 2
    refine le_of_tendsto hconv ?_
    filter_upwards [hfar m] with n hn using A.ball_grad hν hθ hθ1 (φ n) ht hn
  refine ⟨fun t x => G b0 (t,x), fun t x => G pb (t,x) 0, sol.1, sol.2, fun x => ?_, hsmU, hsmP,
    ⟨A.E1 + 1, fun t ht => ⟨(hE t ht).1, lt_of_le_of_lt (hE t ht).2 (lt_add_one _)⟩⟩, hE, fun t ht => ?_⟩
  · have h1 := hlim b0 (0,x) (show (0:ℝ) ≤ 0 from le_rfl)
    have h2 : Tendsto (fun n => A.F hν hθ hθ1 (φ n) b0 (0,x)) atTop (𝓝 (c0 x)) := by
      refine ((A.lim x).comp hφ.tendsto_atTop).congr fun n => ?_
      show A.c (φ n) (x + E37P21.centre (A.L (φ n))) = _
      rw [← A.U_zero hν hθ hθ1, add_neg_cancel_right]
    exact tendsto_nhds_unique h1 h2
  · have e : (fun x => ∑ j, ‖dx (fun y => G b0 (t,y)) j x‖^2) = fun x => ∑ j, ‖G (sdI j b0) (t,x)‖^2 := by
      funext x
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := dx_jet hG b0 ht 0 x j
      simp only [add_zero] at h
      rw [h]
    rw [e]
    exact hGr t ht

end Approx

end E37P22

#print axioms E37P22.sol_of_jets
#print axioms E37P22.Approx.wiener
#print axioms E37P22.Approx.solution
