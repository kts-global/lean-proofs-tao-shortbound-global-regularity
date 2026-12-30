import E37P32_Model_v2

open Set MeasureTheory
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic (dF sco)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Discrim

variable {f g : Field} {ν : ℝ}

def Parallel (f : Field) : Prop := (∀ k : Mode, f k 0 = 0 ∧ f k 1 = 0) ∧ ∀ k : Mode, k 2 ≠ 0 → f k = 0

lemma nonlin_parallel (h : Parallel f) : nonlin f = 0 := by
  funext k a
  have z : ∀ j : Mode, (∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a = 0 := by
    intro j
    by_cases hl : (k - j) 2 = 0
    · rw [Fin.sum_univ_three, (h.1 j).1, (h.1 j).2, hl]; simp
    · rw [h.2 _ hl]; simp
  unfold nonlin
  rw [tsum_congr z, tsum_zero, mul_zero]
  rfl

lemma tri3_parallel (a : Field) (hb : Parallel f) (hc : Parallel g) (p : Mode × Mode) :
    tri3 (vort a) f (vort g) p = 0 := by
  unfold tri3
  refine Finset.sum_eq_zero fun i _ => ?_
  have v2 : vort g p.1 2 = 0 := by
    show Complex.I * (((p.1 0 : ℤ) : ℂ) * g p.1 1 - ((p.1 1 : ℤ) : ℂ) * g p.1 0) = 0
    rw [(hc.1 _).1, (hc.1 _).2]; simp
  fin_cases i
  · show _ * (_ * f (p.1 - p.2) 0) = 0
    rw [(hb.1 _).1]; simp
  · show _ * (_ * f (p.1 - p.2) 1) = 0
    rw [(hb.1 _).2]; simp
  · show star (vort g p.1 2) * _ = 0
    rw [v2, star_zero, zero_mul]

lemma stretching_parallel (h : Parallel f) : stretching f = 0 := by
  unfold stretching
  rw [tsum_congr fun p => tri3_parallel f h h p, tsum_zero]
  simp

lemma stretchD_parallel (hf : Parallel f) (hg : Parallel g) : stretchD f g = 0 := by
  unfold stretchD cub
  rw [tsum_congr fun p => tri3_parallel g hf hf p, tsum_congr fun p => tri3_parallel f hg hf p,
    tsum_congr fun p => tri3_parallel f hf hg p, tsum_zero]
  simp

lemma leray_zero_vec (k : Mode) : leray k (0 : Vec) = 0 := by
  unfold leray
  split_ifs
  · rfl
  · funext a; simp

lemma vel_parallel (h : Parallel f) (ν : ℝ) : vel ν f = gD ν f := by
  funext k a
  unfold vel gD lerayField
  rw [nonlin_parallel h]
  show _ - leray k (0 : Vec) a = _
  rw [leray_zero_vec]; simp

lemma gB_parallel (h : Parallel f) (ν : ℝ) : gB ν f = -gM f := by
  unfold gB; rw [vel_parallel h]; abel

lemma gD_parallel (h : Parallel f) (ν : ℝ) : Parallel (gD ν f) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · unfold gD; rw [(h.1 k).1, (h.1 k).2]; simp
  · funext a; unfold gD; rw [h.2 k hk]; simp

theorem parallel_split (h : Parallel f) (hf : RapidF f) (df : DivFree f) (rf : IsRealField f) (hν : 0 ≤ ν) :
    stretching f = 0 ∧ stretchD f (gB ν f) = -Mpart f ∧ stretchD f (gD ν f) = 0
      ∧ stretchD f (vel ν f) = 0 := by
  have d0 : stretchD f (gD ν f) = 0 := stretchD_parallel h (gD_parallel h ν)
  have v0 : stretchD f (vel ν f) = 0 := by rw [vel_parallel h]; exact d0
  have s := production_split (ν := ν) hf df rf hν
  rw [v0, d0] at s
  exact ⟨stretching_parallel h, by linarith, d0, v0⟩

def heatF (ν : ℝ) (f : Field) (t : ℝ) : Field := fun k a => ((heatMult ν t k : ℝ) : ℂ) * f k a

lemma heatF_parallel (h : Parallel f) (ν t : ℝ) : Parallel (heatF ν f t) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · unfold heatF; rw [(h.1 k).1, (h.1 k).2]; simp
  · funext a; unfold heatF; rw [h.2 k hk]; simp

lemma heatF_mild {T : ℝ} (h : Parallel f) (S : Finset Mode) (off : ∀ k ∉ S, f k = 0) (hν : 0 ≤ ν) :
    MildSolution 2 ν T f (heatF ν f) := by
  have rap : ∀ i : Fin 3, Rapid (fun k => f k i) := fun i =>
    rapid_of_support S fun k hk => by rw [off k hk]; rfl
  refine ⟨?_, fun t ht => ?_, fun t _ ε hε => ?_, fun t _ k => ?_⟩
  · funext k a; simp [heatF, heatMult]
  · intro i
    refine Rapid.inHsS ?_ 2
    refine (rap i).of_le (c := 1) zero_le_one fun k => ?_
    have w0 : 0 ≤ waveSq k := by unfold waveSq; have := modeSq_nn0 k; positivity
    have le1 : heatMult ν t k ≤ 1 := by
      unfold heatMult
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (mul_nonneg hν w0) ht.1
    show ‖((heatMult ν t k : ℝ) : ℂ) * f k i‖ ≤ 1 * ‖f k i‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold heatMult; positivity)]
    exact mul_le_mul_of_nonneg_right le1 (norm_nonneg _)
  · set φ : ℝ → ℝ := fun t' => ∑ i : Fin 3, ∑ k ∈ S,
      weight 2 k ^ 2 * ‖((heatMult ν t' k : ℝ) : ℂ) * f k i - ((heatMult ν t k : ℝ) : ℂ) * f k i‖ ^ 2 with hφ
    have e : ∀ t', hsNormSq 2 (heatF ν f t' - heatF ν f t) = φ t' := by
      intro t'
      unfold hsNormSq hsNormSqS
      refine Finset.sum_congr rfl fun i _ => ?_
      refine tsum_eq_sum fun k hk => ?_
      have z : (heatF ν f t' - heatF ν f t) k i = 0 := by
        show ((heatMult ν t' k : ℝ) : ℂ) * f k i - ((heatMult ν t k : ℝ) : ℂ) * f k i = 0
        rw [off k hk]; simp
      show weight 2 k ^ 2 * ‖(heatF ν f t' - heatF ν f t) k i‖ ^ 2 = 0
      rw [z]; simp
    have c : Continuous φ := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => continuous_const.mul ?_
      refine ((((Complex.continuous_ofReal.comp ?_).mul continuous_const).sub continuous_const).norm).pow 2
      unfold heatMult; fun_prop
    have z : φ t = 0 := by simp [hφ]
    obtain ⟨δ, δ0, H⟩ := Metric.continuousAt_iff.1 (c.continuousAt (x := t)) ε hε
    refine ⟨δ, δ0, fun t' _ d => ?_⟩
    have h1 := H (show dist t' t < δ by rwa [Real.dist_eq])
    rw [Real.dist_eq, z, sub_zero] at h1
    rw [e]
    exact lt_of_le_of_lt (le_abs_self _) h1
  · have integrand : (fun τ : ℝ => fun a => ((heatMult ν (t - τ) k : ℝ) : ℂ) * lerayField (nonlin (heatF ν f τ)) k a)
        = fun _ => 0 := by
      funext τ a
      unfold lerayField
      rw [nonlin_parallel (heatF_parallel h ν τ)]
      show _ * leray k (0 : Vec) a = 0
      rw [leray_zero_vec]; simp
    rw [integrand, intervalIntegral.integral_zero, sub_zero]
    rfl

lemma ofI_sq (r : ℝ) : (r:ℂ) * Complex.I * star ((r:ℂ) * Complex.I) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_pow]
  linear_combination (-(r:ℂ) ^ 2) * Complex.I_sq

def par : Field := fun k a =>
  if a = 2 ∧ k 2 = 0 ∧ ((k 1 = 0 ∧ (k 0 = 1 ∨ k 0 = -1)) ∨ (k 0 = 0 ∧ (k 1 = 2 ∨ k 1 = -2))) then 1/2 else 0

def parS : Finset Mode := {![1, 0, 0], ![-1, 0, 0], ![0, 2, 0], ![0, -2, 0]}

lemma par_supp {k : Mode} {a : Fin 3} (h : par k a ≠ 0) :
    a = 2 ∧ k 2 = 0 ∧ ((k 1 = 0 ∧ (k 0 = 1 ∨ k 0 = -1)) ∨ (k 0 = 0 ∧ (k 1 = 2 ∨ k 1 = -2))) := by
  by_contra hn
  exact h (by unfold par; rw [ite_eq_right_iff]; exact fun h' => absurd h' hn)

lemma mode_ext3 {k l : Mode} (h0 : k 0 = l 0) (h1 : k 1 = l 1) (h2 : k 2 = l 2) : k = l := by
  funext i; fin_cases i <;> assumption

lemma par_off (k : Mode) (hk : k ∉ parS) : par k = 0 := by
  funext a
  by_contra h
  obtain ⟨-, h2, h3⟩ := par_supp h
  refine hk ?_
  simp only [parS, Finset.mem_insert, Finset.mem_singleton]
  rcases h3 with ⟨h1, h0 | h0⟩ | ⟨h0, h1 | h1⟩
  · exact Or.inl (mode_ext3 (by simp [h0]) (by simp [h1]) (by simp [h2]))
  · exact Or.inr (Or.inl (mode_ext3 (by simp [h0]) (by simp [h1]) (by simp [h2])))
  · exact Or.inr (Or.inr (Or.inl (mode_ext3 (by simp [h0]) (by simp [h1]) (by simp [h2]))))
  · exact Or.inr (Or.inr (Or.inr (mode_ext3 (by simp [h0]) (by simp [h1]) (by simp [h2]))))

lemma par_parallel : Parallel par := by
  refine ⟨fun k => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · unfold par; simp
  · unfold par; simp
  · funext a; unfold par; simp [hk]

lemma par_rapid : RapidF par := fun i => rapid_of_support parS fun k hk => by rw [par_off k hk]; rfl

lemma par_div : DivFree par := fun k => by
  rw [Fin.sum_univ_three, (par_parallel.1 k).1, (par_parallel.1 k).2]
  by_cases h : k 2 = 0
  · simp [h]
  · rw [par_parallel.2 k h]; simp

lemma par_real : IsRealField par := fun k a => by
  have e : par (-k) a = par k a := by
    unfold par
    refine if_congr ?_ rfl rfl
    simp only [Pi.neg_apply]
    omega
  rw [e]
  unfold par
  split_ifs
  · rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  · rw [star_zero]

lemma sco_off (f : Field) {m : Mode} (h : f m = 0) (i j : Fin 3) : sco f i j m = 0 := by
  unfold sco dF; rw [h]; simp

lemma par_x : par ![1, 0, 0] = fun a => if a = 2 then (1/2 : ℂ) else 0 := by
  funext a; simp [par]

lemma par_y : par ![0, 2, 0] = fun a => if a = 2 then (1/2 : ℂ) else 0 := by
  funext a; simp [par]

lemma par_conv (i b j : Fin 3) : conv (sco par i b) (sco par b j) ![1, 2, 0]
    = sco par i b ![1, 0, 0] * sco par b j ![0, 2, 0] + sco par i b ![0, 2, 0] * sco par b j ![1, 0, 0] := by
  unfold conv
  rw [tsum_eq_sum (s := ({![1, 0, 0], ![0, 2, 0]} : Finset Mode)) (fun l hl => ?_)]
  · rw [Finset.sum_pair (by decide)]
    rw [show (![1, 2, 0] : Mode) - ![1, 0, 0] = ![0, 2, 0] by decide,
      show (![1, 2, 0] : Mode) - ![0, 2, 0] = ![1, 0, 0] by decide]
  · by_cases h1 : par l = 0
    · rw [sco_off par h1, zero_mul]
    by_cases h2 : par (![1, 2, 0] - l) = 0
    · rw [sco_off par h2, mul_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h2
    obtain ⟨-, l2, L⟩ := par_supp ha
    obtain ⟨-, -, M⟩ := par_supp hc
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at M
    refine absurd ?_ hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have m0 : (![1, 2, 0] : Mode) 0 = 1 := rfl
    have m1 : (![1, 2, 0] : Mode) 1 = 2 := rfl
    rcases L with ⟨l1, l0⟩ | ⟨l0, l1⟩
    · have x : l 0 = 1 := by omega
      exact Or.inl (mode_ext3 (by simp [x]) (by simp [l1]) (by simp [l2]))
    · have y : l 1 = 2 := by omega
      exact Or.inr (mode_ext3 (by simp [l0]) (by simp [y]) (by simp [l2]))

lemma par_Fm : Fm par ![1, 2, 0] = ![-(2 * (π:ℂ) ^ 3 * Complex.I), -((π:ℂ) ^ 3 * Complex.I), 0] := by
  have k0 : ((![1, 2, 0] : Mode) 0) = 1 := rfl
  have k1 : ((![1, 2, 0] : Mode) 1) = 2 := rfl
  have k2 : ((![1, 2, 0] : Mode) 2) = 0 := rfl
  have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  funext j
  fin_cases j <;>
    (simp [Fm, sqS, par_conv, Fin.sum_univ_three, k0, k1, k2, sco, dF, par_x, par_y]) <;>
    (ring_nf) <;> (try rw [I3]) <;> (try ring)

lemma par_PF : leray ![1, 2, 0] (Fm par ![1, 2, 0])
    = ![-(6/5 * (π:ℂ) ^ 3 * Complex.I), 3/5 * (π:ℂ) ^ 3 * Complex.I, 0] := by
  have nz : (![1, 2, 0] : Mode) ≠ 0 := by decide
  have m : modeSq ![1, 2, 0] = 5 := by
    unfold modeSq; rw [Fin.sum_univ_three]
    rw [show ((![1, 2, 0] : Mode) 0) = 1 from rfl, show ((![1, 2, 0] : Mode) 1) = 2 from rfl,
      show ((![1, 2, 0] : Mode) 2) = 0 from rfl]
    norm_num
  unfold leray
  rw [if_neg nz, par_Fm, m]
  funext a
  have k0 : ((![1, 2, 0] : Mode) 0) = 1 := rfl
  have k1 : ((![1, 2, 0] : Mode) 1) = 2 := rfl
  have k2 : ((![1, 2, 0] : Mode) 2) = 0 := rfl
  fin_cases a <;> simp [Fin.sum_univ_three, k0, k1, k2] <;> ring

theorem par_Mpart : 12 * π ^ 4 / 25 ≤ Mpart par := by
  have s := summ_ip (rapid_gM par_rapid) (rapid_gM par_rapid)
  have w : waveSq ![1, 2, 0] = 20 * π ^ 2 := by
    unfold waveSq modeSq; rw [Fin.sum_univ_three]
    rw [show ((![1, 2, 0] : Mode) 0) = 1 from rfl, show ((![1, 2, 0] : Mode) 1) = 2 from rfl,
      show ((![1, 2, 0] : Mode) 2) = 0 from rfl]
    push_cast; ring
  have nn : ∀ k, 0 ≤ waveSq k * pr (gM par) (gM par) k := by
    intro k
    refine mul_nonneg (by unfold waveSq; have := modeSq_nn0 k; positivity) ?_
    unfold pr
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast; positivity
  have one : waveSq ![1, 2, 0] * pr (gM par) (gM par) ![1, 2, 0] = 4 * π ^ 4 / 25 := by
    have pi0 : π ≠ 0 := Real.pi_ne_zero
    set v : Fin 3 → ℝ := ![-(2/25 * π), 1/25 * π, 0] with hv
    have g : ∀ j, gM par ![1, 2, 0] j = ((v j : ℝ) : ℂ) * Complex.I := fun j => by
      have pc : (π:ℂ) ≠ 0 := by exact_mod_cast pi0
      unfold gM; rw [par_PF, w]
      fin_cases j <;> simp [hv] <;> push_cast <;> field_simp <;> ring
    have h : pr (gM par) (gM par) ![1, 2, 0] = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      unfold pr
      rw [Fin.sum_univ_three, g 0, g 1, g 2, ofI_sq, ofI_sq, ofI_sq, ← Complex.ofReal_add, ← Complex.ofReal_add,
        Complex.ofReal_re]
    have v0 : v 0 = -(2/25 * π) := rfl
    have v1 : v 1 = 1/25 * π := rfl
    have v2 : v 2 = 0 := rfl
    rw [w, h, v0, v1, v2]; ring
  have le := s.le_tsum ![1, 2, 0] (fun k _ => nn k)
  unfold Mpart ip
  rw [one] at le
  linarith

theorem par_separates {ν T : ℝ} (hν : 0 ≤ ν) :
    MildSolution 2 ν T par (heatF ν par) ∧ (∀ t, stretching (heatF ν par t) = 0)
      ∧ 0 < stretchD par (gM par) ∧ stretchD par (gB ν par) = -stretchD par (gM par) := by
  have m : 0 < Mpart par := lt_of_lt_of_le (by positivity) par_Mpart
  have eq := stretchD_model par_rapid par_div par_real
  have s := parallel_split par_parallel par_rapid par_div par_real hν
  exact ⟨heatF_mild par_parallel parS par_off hν, fun t => stretching_parallel (heatF_parallel par_parallel ν t),
    eq ▸ m, by rw [eq]; exact s.2.1⟩

theorem no_lower_bound (c : ℝ) (hc : c < 1) :
    ∃ f : Field, RapidF f ∧ DivFree f ∧ IsRealField f ∧ stretchD f (gB 1 f) < -c * Mpart f := by
  refine ⟨par, par_rapid, par_div, par_real, ?_⟩
  have m : 0 < Mpart par := lt_of_lt_of_le (by positivity) par_Mpart
  rw [(parallel_split par_parallel par_rapid par_div par_real zero_le_one).2.1]
  nlinarith

end Jacobs.Geometry.Discrim

end
