import E37P22_Flow_v4

set_option autoImplicit false

open Set Filter Asymptotics Metric TopologicalSpace
open scoped BigOperators Real Topology NNReal

namespace E37P22

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def hsp : Set (ℝ × E) := {z | 0 ≤ z.1}

lemma hsp_eq : hsp = Ici (0:ℝ) ×ˢ (univ : Set E) := by
  ext z; simp [hsp]

lemma hsp_unique : UniqueDiffOn ℝ hsp := by
  rw [hsp_eq]; exact (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ

noncomputable def grad3 (V : Fin 3 → E) : E →L[ℝ] E := ∑ i, (EuclideanSpace.proj i).smulRight (V i)

lemma grad3_apply (V : Fin 3 → E) (v : E) : grad3 V v = ∑ i, v i • V i := by
  unfold grad3
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

lemma coord_le_norm (v : E) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

lemma norm_grad3_le (V : Fin 3 → E) : ‖grad3 V‖ ≤ ∑ i, ‖V i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [grad3_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (coord_le_norm v i) (norm_nonneg _)

structure Jets (β : Type*) (td : β → β) (sd : Fin 3 → β → β) (F : β → ℝ × E → E) : Prop where
  time : ∀ (b : β) (t : ℝ), 0 ≤ t → ∀ x : E,
    HasDerivWithinAt (fun s => F b (s, x)) (F (td b) (t, x)) (Ici 0) t
  space : ∀ (b : β) (t : ℝ), 0 ≤ t → ∀ x : E,
    HasFDerivAt (fun y => F b (t, y)) (grad3 fun i => F (sd i b) (t, x)) x

variable {β : Type*} {td : β → β} {sd : Fin 3 → β → β}

noncomputable def rem (td : β → β) (sd : Fin 3 → β → β) (F : β → ℝ × E → E) (b : β) (z z' : ℝ × E) : E :=
  F b z' - F b z - ((z'.1 - z.1) • F (td b) z + ∑ i, (z'.2 - z.2) i • F (sd i b) z)

lemma jet_estimates (B : β → ℝ → ℝ) (T : ℝ) : ∃ (K C : β → ℝ), (∀ b, 0 ≤ K b ∧ 0 ≤ C b) ∧
    ∀ F : β → ℝ × E → E, Jets β td sd F → (∀ b, ∀ t ∈ Icc 0 T, ∀ x, ‖F b (t, x)‖ ≤ B b T) →
      ∀ b, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x' : E,
        ‖F b (t', x') - F b (t, x)‖ ≤ K b * ‖((t', x') : ℝ × E) - (t, x)‖ ∧
        ‖rem td sd F b (t, x) (t', x')‖ ≤ C b * ‖((t', x') : ℝ × E) - (t, x)‖ ^ 2 := by
  set M : β → ℝ := fun b => max (B b T) 0 with hM
  set K : β → ℝ := fun b => M (td b) + ∑ i, M (sd i b) with hK
  have M0 : ∀ b, 0 ≤ M b := fun b => le_max_right _ _
  have K0 : ∀ b, 0 ≤ K b := fun b => add_nonneg (M0 _) (Finset.sum_nonneg fun _ _ => M0 _)
  refine ⟨K, fun b => K (td b) + K (td b) + ∑ i, K (sd i b),
    fun b => ⟨K0 b, add_nonneg (add_nonneg (K0 _) (K0 _)) (Finset.sum_nonneg fun _ _ => K0 _)⟩,
    fun F hF hb => ?_⟩
  have hbM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, ‖F b (t, x)‖ ≤ M b := fun b t ht x => (hb b t ht x).trans (le_max_left _ _)

  have lt : ∀ b, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x : E, ‖F b (t', x) - F b (t, x)‖ ≤ M (td b) * |t' - t| := by
    intro b t ht t' ht' x
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Icc 0 T)
      (f := fun s => F b (s, x)) (f' := fun s => F (td b) (s, x)) (C := M (td b))
      (fun s hs => (hF.time b s hs.1 x).mono fun y hy => hy.1) (fun s hs => hbM _ s hs x)
      (convex_Icc _ _) ht ht'
    simpa [Real.norm_eq_abs] using h
  have lx : ∀ b, ∀ t ∈ Icc 0 T, ∀ x x' : E, ‖F b (t, x') - F b (t, x)‖ ≤ (∑ i, M (sd i b)) * ‖x' - x‖ := by
    intro b t ht x x'
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := univ)
      (f := fun y => F b (t, y)) (f' := fun y => grad3 fun i => F (sd i b) (t, y))
      (fun y _ => (hF.space b t ht.1 y).hasFDerivWithinAt)
      (fun y _ => (norm_grad3_le _).trans (Finset.sum_le_sum fun i _ => hbM _ t ht y))
      convex_univ (mem_univ x) (mem_univ x')
  have lip : ∀ b, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x' : E,
      ‖F b (t', x') - F b (t, x)‖ ≤ K b * ‖((t', x') : ℝ × E) - (t, x)‖ := by
    intro b t ht t' ht' x x'
    have n1 : |t' - t| ≤ ‖((t', x') : ℝ × E) - (t, x)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le (((t', x') : ℝ × E) - (t, x))
    have n2 : ‖x' - x‖ ≤ ‖((t', x') : ℝ × E) - (t, x)‖ := norm_snd_le (((t', x') : ℝ × E) - (t, x))
    have e : F b (t', x') - F b (t, x) = (F b (t', x') - F b (t, x')) + (F b (t, x') - F b (t, x)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((lt b t ht t' ht' x').trans (mul_le_mul_of_nonneg_left n1 (M0 _)))
      ((lx b t ht x x').trans (mul_le_mul_of_nonneg_left n2 (Finset.sum_nonneg fun _ _ => M0 _)))).trans
      (le_of_eq ?_)
    rw [hK]; ring
  intro b t ht t' ht' x x'
  refine ⟨lip b t ht t' ht' x x', ?_⟩
  set N := ‖((t', x') : ℝ × E) - (t, x)‖ with hN
  have N0 : 0 ≤ N := norm_nonneg _
  have n1 : |t' - t| ≤ N := by
    rw [← Real.norm_eq_abs]; exact norm_fst_le (((t', x') : ℝ × E) - (t, x))
  have n2 : ‖x' - x‖ ≤ N := norm_snd_le (((t', x') : ℝ × E) - (t, x))

  have h1 : ‖F b (t', x') - F b (t, x') - (t' - t) • F (td b) (t, x')‖ ≤ K (td b) * N ^ 2 := by
    have hsub : uIcc t t' ⊆ Icc 0 T := ordConnected_Icc.uIcc_subset ht ht'
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := uIcc t t')
      (f := fun s => F b (s, x') - (s - t) • F (td b) (t, x'))
      (f' := fun s => F (td b) (s, x') - F (td b) (t, x')) (C := K (td b) * |t' - t|)
      (fun s hs => by
        have d1 : HasDerivWithinAt (fun r => F b (r, x')) (F (td b) (s, x')) (uIcc t t') s :=
          (hF.time b s (hsub hs).1 x').mono fun y hy => (hsub hy).1
        have d2 : HasDerivWithinAt (fun r : ℝ => (r - t) • F (td b) (t, x')) (F (td b) (t, x')) (uIcc t t') s := by
          simpa using (((hasDerivAt_id s).sub_const t).smul_const (F (td b) (t, x'))).hasDerivWithinAt
        exact d1.sub d2)
      (fun s hs => by
        have h3 := lip (td b) t ht s (hsub hs) x' x'
        have e : ‖((s, x') : ℝ × E) - (t, x')‖ = |s - t| := by
          rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
        rw [e] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) (K0 _)))
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    have e : (F b (t', x') - (t' - t) • F (td b) (t, x')) - (F b (t, x') - (t - t) • F (td b) (t, x'))
        = F b (t', x') - F b (t, x') - (t' - t) • F (td b) (t, x') := by
      rw [sub_self, zero_smul, sub_zero]; abel
    rw [e, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) n1 2) (K0 _)

  have h2 : ‖(t' - t) • (F (td b) (t, x') - F (td b) (t, x))‖ ≤ K (td b) * N ^ 2 := by
    have h3 := lip (td b) t ht t ht x x'
    have e : ‖((t, x') : ℝ × E) - (t, x)‖ = ‖x' - x‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    rw [e] at h3
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul n1 (h3.trans (mul_le_mul_of_nonneg_left n2 (K0 _))) (norm_nonneg _) N0).trans
      (le_of_eq (by ring))

  have h3 : ‖F b (t, x') - F b (t, x) - ∑ i, (x' - x) i • F (sd i b) (t, x)‖ ≤ (∑ i, K (sd i b)) * N ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := segment ℝ x x')
      (f := fun y => F b (t, y) - grad3 (fun i => F (sd i b) (t, x)) y)
      (f' := fun y => (grad3 fun i => F (sd i b) (t, y)) - grad3 fun i => F (sd i b) (t, x))
      (C := (∑ i, K (sd i b)) * ‖x' - x‖)
      (fun y _ => (((hF.space b t ht.1 y).sub (grad3 fun i => F (sd i b) (t, x)).hasFDerivAt)).hasFDerivWithinAt)
      (fun y hy => by
        have e : (grad3 fun i => F (sd i b) (t, y)) - grad3 (fun i => F (sd i b) (t, x))
            = grad3 fun i => F (sd i b) (t, y) - F (sd i b) (t, x) := by
          unfold grad3
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ext v
          simp [smul_sub]
        rw [e, Finset.sum_mul]
        refine (norm_grad3_le _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h4 := lip (sd i b) t ht t ht x y
        have e2 : ‖((t, y) : ℝ × E) - (t, x)‖ = ‖y - x‖ := by
          rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
        rw [e2] at h4
        refine h4.trans (mul_le_mul_of_nonneg_left ?_ (K0 _))
        obtain ⟨p, q, hp, hq, hpq, hy'⟩ := hy
        have e3 : y - x = q • (x' - x) := by
          rw [← hy', show p = 1 - q by linarith, smul_sub, sub_smul, one_smul]
          abel
        rw [e3, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith))
      (convex_segment _ _) (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
    have e : (F b (t, x') - grad3 (fun i => F (sd i b) (t, x)) x') - (F b (t, x) - grad3 (fun i => F (sd i b) (t, x)) x)
        = F b (t, x') - F b (t, x) - ∑ i, (x' - x) i • F (sd i b) (t, x) := by
      rw [← grad3_apply (fun i => F (sd i b) (t, x)) (x' - x), map_sub]
      abel
    rw [e] at h
    refine h.trans ?_
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n2 2)
      (Finset.sum_nonneg fun _ _ => K0 _)
  have e : rem td sd F b (t, x) (t', x')
      = (F b (t', x') - F b (t, x') - (t' - t) • F (td b) (t, x'))
        + (t' - t) • (F (td b) (t, x') - F (td b) (t, x))
        + (F b (t, x') - F b (t, x) - ∑ i, (x' - x) i • F (sd i b) (t, x)) := by
    unfold rem
    simp only [Prod.snd, Prod.fst, smul_sub]
    abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

noncomputable def dG (td : β → β) (sd : Fin 3 → β → β) (G : β → ℝ × E → E) (b : β) (z : ℝ × E) :
    ℝ × E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (G (td b) z)
    + (grad3 fun i => G (sd i b) z).comp (ContinuousLinearMap.snd ℝ ℝ E)

lemma dG_apply (G : β → ℝ × E → E) (b : β) (z v : ℝ × E) :
    dG td sd G b z v = v.1 • G (td b) z + ∑ i, v.2 i • G (sd i b) z := by
  unfold dG
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, grad3_apply]
  rfl

theorem compactness [Countable β] (F : ℕ → β → ℝ × E → E) (hF : ∀ n, Jets β td sd (F n))
    (B : β → ℝ → ℝ) (hB : ∀ n b T, 0 ≤ T → ∀ t ∈ Icc 0 T, ∀ x, ‖F n b (t, x)‖ ≤ B b T) :
    ∃ (φ : ℕ → ℕ) (G : β → ℝ × E → E), StrictMono φ ∧
      (∀ b, ∀ z ∈ hsp, Tendsto (fun n => F (φ n) b z) atTop (𝓝 (G b z))) ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (G b) hsp) ∧ Jets β td sd G := by

  set d : ℕ → ℝ × E := fun k => (((denseSeq (ℝ≥0 × E) k).1 : ℝ), (denseSeq (ℝ≥0 × E) k).2) with hd
  have d0 : ∀ k, 0 ≤ (d k).1 := fun k => NNReal.coe_nonneg _
  set f : ℕ → (β × ℕ → E) := fun n i => F n i.1 (d i.2) with hf
  set S : Set (β × ℕ → E) := Set.pi univ fun i => closedBall (0 : E) (B i.1 (d i.2).1) with hS
  have hSc : IsCompact S := isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hfS : ∀ n, f n ∈ S := by
    intro n i _
    rw [mem_closedBall_zero_iff]
    exact hB n i.1 (d i.2).1 (d0 _) (d i.2).1 ⟨d0 _, le_rfl⟩ (d i.2).2
  obtain ⟨g, _, φ, hφ, hlim⟩ := hSc.tendsto_subseq hfS
  have hlimk : ∀ b k, Tendsto (fun n => F (φ n) b (d k)) atTop (𝓝 (g (b, k))) := fun b k =>
    (tendsto_pi_nhds.1 hlim) (b, k)

  have hcau : ∀ b, ∀ z ∈ hsp, CauchySeq (fun n => F (φ n) b z) := by
    intro b z hz
    obtain ⟨t, x⟩ := z
    have ht : 0 ≤ t := hz
    set T := t + 1 with hT
    have hT0 : 0 ≤ T := by linarith
    obtain ⟨K, _, hKC, hest⟩ := jet_estimates (td := td) (sd := sd) B T
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ := min (ε / (3 * (K b + 1))) (1/2) with hδ
    have hK1 : 0 < 3 * (K b + 1) := by have := (hKC b).1; positivity
    have hδ0 : 0 < δ := lt_min (div_pos hε hK1) (by norm_num)
    set t0 : ℝ≥0 := ⟨t, ht⟩ with ht0
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (ℝ≥0 × E)).exists_dist_lt (t0, x) hδ0
    have hk1 : dist t (d k).1 < δ := by
      have h := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hk)
      exact h
    have hk2 : dist x (d k).2 < δ := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hk)
    have htk : (d k).1 ∈ Icc 0 T := by
      refine ⟨d0 k, ?_⟩
      rw [Real.dist_eq] at hk1
      have := (abs_lt.1 hk1).1
      have : δ ≤ 1/2 := min_le_right _ _
      linarith
    have htt : t ∈ Icc 0 T := ⟨ht, by linarith⟩
    have hdist : ‖((t, x) : ℝ × E) - ((d k).1, (d k).2)‖ ≤ δ := by
      rw [Prod.mk_sub_mk, Prod.norm_mk, ← dist_eq_norm, ← dist_eq_norm]
      exact max_le hk1.le hk2.le
    have hclose : ∀ n, dist (F (φ n) b (t, x)) (F (φ n) b (d k)) ≤ ε / 3 := by
      intro n
      have h := (hest (F (φ n)) (hF _) (fun b s hs y => hB (φ n) b T hT0 s hs y) b (d k).1 htk t htt
        (d k).2 x).1
      rw [dist_eq_norm]
      refine h.trans ((mul_le_mul_of_nonneg_left hdist (hKC b).1).trans ?_)
      have h2 : δ ≤ ε / (3 * (K b + 1)) := min_le_left _ _
      refine (mul_le_mul_of_nonneg_left h2 (hKC b).1).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hK1]
      have := (hKC b).1
      nlinarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hlimk b k).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := dist_triangle4 (F (φ m) b (t, x)) (F (φ m) b (d k)) (F (φ n) b (d k)) (F (φ n) b (t, x))
    have h2 := hN m hm n hn
    have h3 := hclose m
    have h4 := hclose n
    rw [dist_comm (F (φ n) b (d k))] at h1
    linarith
  set G : β → ℝ × E → E := fun b z => limUnder atTop (fun n => F (φ n) b z) with hG
  have hGlim : ∀ b, ∀ z ∈ hsp, Tendsto (fun n => F (φ n) b z) atTop (𝓝 (G b z)) := fun b z hz =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcau b z hz))

  have hbG : ∀ b T, 0 ≤ T → ∀ t ∈ Icc 0 T, ∀ x, ‖G b (t, x)‖ ≤ B b T := fun b T hT t ht x =>
    le_of_tendsto' (hGlim b (t, x) ht.1).norm fun n => hB (φ n) b T hT t ht x
  have hestG : ∀ T, 0 ≤ T → ∃ C : β → ℝ, (∀ b, 0 ≤ C b) ∧ ∀ b, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x' : E,
      ‖rem td sd G b (t, x) (t', x')‖ ≤ C b * ‖((t', x') : ℝ × E) - (t, x)‖ ^ 2 := by
    intro T hT
    obtain ⟨_, C, hKC, hest⟩ := jet_estimates (td := td) (sd := sd) B T
    refine ⟨C, fun b => (hKC b).2, fun b t ht t' ht' x x' => ?_⟩
    have hlimr : Tendsto (fun n => rem td sd (F (φ n)) b (t, x) (t', x')) atTop
        (𝓝 (rem td sd G b (t, x) (t', x'))) := by
      unfold rem
      refine ((hGlim b (t', x') ht'.1).sub (hGlim b (t, x) ht.1)).sub (Tendsto.add ?_ ?_)
      · exact (hGlim (td b) (t, x) ht.1).const_smul _
      · exact tendsto_finsetSum _ fun i _ => (hGlim (sd i b) (t, x) ht.1).const_smul _
    exact le_of_tendsto' hlimr.norm fun n =>
      (hest (F (φ n)) (hF _) (fun b s hs y => hB (φ n) b T hT s hs y) b t ht t' ht' x x').2
  have hder : ∀ b, ∀ z ∈ hsp, HasFDerivWithinAt (G b) (dG td sd G b z) hsp z := by
    intro b z hz
    obtain ⟨t, x⟩ := z
    have ht : 0 ≤ t := hz
    obtain ⟨C, C0, hC⟩ := hestG (t + 1) (by linarith)
    rw [hasFDerivWithinAt_iff_isLittleO]
    have hbig : (fun z' => G b z' - G b (t, x) - dG td sd G b (t, x) (z' - (t, x))) =O[𝓝[hsp] (t, x)]
        fun z' => ‖z' - (t, x)‖ ^ 2 := by
      refine IsBigO.of_bound (C b) ?_
      have h1 : ∀ᶠ z' in 𝓝[hsp] ((t, x) : ℝ × E), z'.1 < t + 1 :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds (by simp))
      filter_upwards [h1, self_mem_nhdsWithin] with z' hz1 hz2
      obtain ⟨t', x'⟩ := z'
      have h := hC b t ⟨ht, by linarith⟩ t' ⟨hz2, hz1.le⟩ x x'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine le_trans (le_of_eq ?_) h
      rw [dG_apply]
      rfl
    refine hbig.trans_isLittleO ?_
    have h0 : Tendsto (fun z' : ℝ × E => z' - (t, x)) (𝓝[hsp] (t, x)) (𝓝 0) := by
      have : Tendsto (fun z' : ℝ × E => z' - (t, x)) (𝓝 (t, x)) (𝓝 ((t, x) - (t, x))) :=
        tendsto_id.sub_const _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : (fun w : ℝ × E => ‖w‖ ^ 2) =o[𝓝 0] fun w => w :=
      isLittleO_norm_pow_id one_lt_two
    exact h2.comp_tendsto h0
  have hsmooth : ∀ n : ℕ, ∀ b, ContDiffOn ℝ n (G b) hsp := by
    intro n
    induction n with
    | zero =>
      intro b
      exact contDiffOn_zero.2 fun z hz => (hder b z hz).continuousWithinAt
    | succ n ih =>
      intro b
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderivWithin hsp_unique]
      refine ⟨fun z hz => (hder b z hz).differentiableWithinAt, by simp, ?_⟩
      have h : ContDiffOn ℝ n (dG td sd G b) hsp := by
        unfold dG grad3
        refine ContDiffOn.add ?_ ?_
        · exact contDiffOn_const.smulRight (ih (td b))
        · refine ContDiffOn.clm_comp (ContDiffOn.sum fun i _ => ?_) contDiffOn_const
          exact contDiffOn_const.smulRight (ih (sd i b))
      exact h.congr fun z hz => (hder b z hz).fderivWithin (hsp_unique z hz)
  refine ⟨φ, G, hφ, hGlim, fun b => contDiffOn_infty.2 fun n => hsmooth n b, ?_, ?_⟩
  · intro b t ht x
    have h := hder b (t, x) ht
    have hm : MapsTo (fun s : ℝ => ((s, x) : ℝ × E)) (Ici 0) hsp := fun s hs => hs
    have h2 := h.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Ici (0:ℝ))).prodMk (hasDerivWithinAt_const t (Ici (0:ℝ)) x)) hm
    refine h2.congr_deriv ?_
    rw [dG_apply]
    simp
  · intro b t ht x
    have h := hder b (t, x) ht
    have hm : MapsTo (fun y : E => ((t, y) : ℝ × E)) univ hsp := fun y _ => ht
    have h1 : HasFDerivAt (fun y : E => ((t, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h2 := h.comp x h1.hasFDerivWithinAt hm
    rw [hasFDerivWithinAt_univ] at h2
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, dG_apply, grad3_apply]
    simp

end E37P22

#print axioms E37P22.compactness
