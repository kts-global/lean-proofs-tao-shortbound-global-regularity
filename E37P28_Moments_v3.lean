import E37P29_Preserve_v2
import E37P27_Hidden_v1
import E37P27_Escape_v2

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real Topology

noncomputable section

namespace Jacobs.Geometry.Moments

def mom (n : ℕ) (f : Field) : ℝ := ∑' k, waveSq k ^ n * modeE f k

def tmom (n : ℕ) (f : Field) : ℝ := ∑' k, waveSq k ^ n * transfer f k

def Uu (f : Field) : ℝ := -tmom 2 f

lemma modeSq_nn' (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma base_pos (k : Mode) : 0 < 1 + modeSq k := by
  have := modeSq_nn' k; linarith

lemma waveSq_nn'' (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq
  exact mul_nonneg (by positivity) (modeSq_nn' k)

lemma modeE_nn' (f : Field) (k : Mode) : 0 ≤ modeE f k := Finset.sum_nonneg fun a _ => sq_nonneg _

lemma weight_nn (σ : ℝ) (k : Mode) : 0 ≤ weight σ k := by
  unfold weight
  exact Real.rpow_nonneg (base_pos k).le _

lemma weight_sq (σ : ℝ) (k : Mode) : weight σ k ^ 2 = (1 + modeSq k) ^ σ := by
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (base_pos k).le]
  congr 1
  push_cast
  ring

lemma inHs_sub {σ : ℝ} {f g : Field} (hf : InHs σ f) (hg : InHs σ g) : InHs σ (f - g) := fun i => by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_)
    (((hf i).mul_left 2).add ((hg i).mul_left 2))
  show weight σ k ^ 2 * ‖f k i - g k i‖ ^ 2
    ≤ 2 * (weight σ k ^ 2 * ‖f k i‖ ^ 2) + 2 * (weight σ k ^ 2 * ‖g k i‖ ^ 2)
  have h : ‖f k i - g k i‖ ^ 2 ≤ 2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
    have t := norm_sub_le (f k i) (g k i)
    nlinarith [norm_nonneg (f k i - g k i), sq_nonneg (‖f k i‖ - ‖g k i‖)]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (weight σ k))
  linarith

lemma hsNormSq_mono {r σ : ℝ} (h : r ≤ σ) {f : Field} (hf : InHs σ f) : hsNormSq r f ≤ hsNormSq σ f := by
  have hr := OpenObligations.Torus.Smooth.inHs_mono h hf
  unfold hsNormSq hsNormSqS
  refine Finset.sum_le_sum fun i _ => ?_
  refine (hr i).tsum_le_tsum (fun k => ?_) (hf i)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (weight_nn r k) (OpenObligations.Torus.Smooth.weight_mono h k) 2) (sq_nonneg _)

lemma hsNormSq_le_sub {σ : ℝ} {f g : Field} (hf : InHs σ f) (hg : InHs σ g) :
    hsNormSq σ f ≤ 2 * hsNormSq σ (f - g) + 2 * hsNormSq σ g := by
  unfold hsNormSq hsNormSqS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have d := inHs_sub hf hg i
  rw [← tsum_mul_left, ← tsum_mul_left, ← (d.mul_left 2).tsum_add ((hg i).mul_left 2)]
  refine (hf i).tsum_le_tsum (fun k => ?_) ((d.mul_left 2).add ((hg i).mul_left 2))
  show weight σ k ^ 2 * ‖f k i‖ ^ 2
    ≤ 2 * (weight σ k ^ 2 * ‖f k i - g k i‖ ^ 2) + 2 * (weight σ k ^ 2 * ‖g k i‖ ^ 2)
  have h : ‖f k i‖ ^ 2 ≤ 2 * ‖f k i - g k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2 := by
    have t := norm_add_le (f k i - g k i) (g k i)
    rw [sub_add_cancel] at t
    nlinarith [norm_nonneg (f k i), sq_nonneg (‖f k i - g k i‖ - ‖g k i‖)]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (weight σ k))
  linarith

lemma mild_down {σ ν T : ℝ} (h : 2 ≤ σ) {u₀ : Field} {v : ℝ → Field} (hv : MildSolution σ ν T u₀ v) :
    MildSolution 2 ν T u₀ v := by
  refine ⟨hv.initial, fun t ht => OpenObligations.Torus.Smooth.inHs_mono h (hv.inHs t ht),
    fun t ht ε hε => ?_, hv.duhamel⟩
  obtain ⟨δ, δ0, H⟩ := hv.continuous t ht ε hε
  refine ⟨δ, δ0, fun t' ht' d => lt_of_le_of_lt (hsNormSq_mono h ?_) (H t' ht' d)⟩
  exact inHs_sub (hv.inHs t' ht') (hv.inHs t ht)

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma inHs_along (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (σ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) : InHs σ (u t) := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, hu.initial]
    exact hD.smooth σ
  · exact OpenObligations.Torus.Smooth.K6_smoothing 2 ν T (by norm_num) hν u₀ u hu σ t ⟨h, ht.2⟩

theorem uniform_hs (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (σ : ℝ) (hσ : 2 ≤ σ) :
    ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) T, hsNormSq σ (u t) ≤ M := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT)⟩
  obtain ⟨τ, τ0, loc⟩ := OpenObligations.Torus.Local.K5_local_existence σ ν (by linarith) hν
  obtain ⟨v, hv⟩ := loc u₀ (hD.smooth σ) hD.div
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = min (τ (hsNorm σ u₀)) T := ⟨_, rfl⟩
  have le1 : τ1 ≤ τ (hsNorm σ u₀) := by rw [hτ1]; exact min_le_left _ _
  have le2 : τ1 ≤ T := by rw [hτ1]; exact min_le_right _ _
  have vσ : MildSolution σ ν τ1 u₀ v := mild_horizon hv le1
  have v2 : MildSolution 2 ν τ1 u₀ v := mild_down hσ vσ
  have u2 : MildSolution 2 ν τ1 u₀ u := mild_horizon hu le2
  have eq := OpenObligations.Torus.Restart.K5_uniqueness 2 ν τ1 (by norm_num) hν u₀ u v u2 v2
  have near : ∃ M, ∀ t ∈ Icc (0:ℝ) τ1, hsNormSq σ (v t) ≤ M := by
    have key : ∃ M, ∀ t ∈ Icc (0:ℝ) τ1, t ∈ Icc (0:ℝ) τ1 → hsNormSq σ (v t) ≤ M := by
      refine isCompact_Icc.induction_on
        (p := fun S => ∃ M, ∀ t ∈ S, t ∈ Icc (0:ℝ) τ1 → hsNormSq σ (v t) ≤ M)
        ⟨0, fun t ht => absurd ht (notMem_empty t)⟩ (fun S S' h ⟨M, H⟩ => ⟨M, fun t ht => H t (h ht)⟩)
        (fun S S' ⟨M, H⟩ ⟨M', H'⟩ => ⟨max M M', fun t ht m => ?_⟩) (fun x hx => ?_)
      · rcases ht with h | h
        · exact (H t h m).trans (le_max_left _ _)
        · exact (H' t h m).trans (le_max_right _ _)
      · obtain ⟨δ, δ0, H⟩ := vσ.continuous x hx 1 one_pos
        refine ⟨Icc (0:ℝ) τ1 ∩ Metric.ball x δ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x δ0),
          2 * 1 + 2 * hsNormSq σ (v x), fun t ht _ => ?_⟩
        have d : |t - x| < δ := by
          have := ht.2
          rwa [Metric.mem_ball, Real.dist_eq] at this
        have h1 := H t ht.1 d
        have h2 := hsNormSq_le_sub (vσ.inHs t ht.1) (vσ.inHs x hx)
        linarith
    obtain ⟨M, H⟩ := key
    exact ⟨M, fun t ht => H t ht ht⟩
  obtain ⟨M1, H1⟩ := near
  rcases eq_or_lt_of_le hT with h0 | h0
  · have z : τ1 = T := by
      rw [hτ1, ← h0]
      exact min_eq_right (τ0 _).le
    refine ⟨M1, fun t ht => ?_⟩
    rw [← z] at ht
    rw [eq t ht]
    exact H1 t ht
  have p : 0 < τ1 := by rw [hτ1]; exact lt_min (τ0 _) h0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, σ ≤ 2 + (n:ℝ) * (1/2) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * σ)
    exact ⟨n, by linarith⟩
  obtain ⟨M2, _, H2⟩ := OpenObligations.Torus.Smooth.bdd_all 2 ν T (by norm_num) hν u₀ u hu n τ1 p le2
  refine ⟨max M1 (M2 ^ 2), fun t ht => ?_⟩
  rcases le_total t τ1 with h | h
  · rw [eq t ⟨ht.1, h⟩]
    exact (H1 t ⟨ht.1, h⟩).trans (le_max_left _ _)
  · have k := H2 t ⟨h, ht.2⟩
    exact ((hsNormSq_mono hn k.1).trans k.2).trans (le_max_right _ _)

lemma mode_le {σ : ℝ} {f : Field} (h : InHs σ f) (k : Mode) : (1 + modeSq k) ^ σ * modeE f k ≤ hsNormSq σ f := by
  rw [← weight_sq]
  unfold modeE hsNormSq hsNormSqS
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    (h a).le_tsum k (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma mode_decay {σ M : ℝ} {f : Field} (h : InHs σ f) (hM : hsNormSq σ f ≤ M) (k : Mode) :
    modeE f k ≤ M * (1 + modeSq k) ^ (-σ) := by
  have b := base_pos k
  have l := (mode_le h k).trans hM
  rw [Real.rpow_neg b.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos b _), mul_comm]
  exact l

lemma transfer_le (f : Field) (k : Mode) : |transfer f k| ≤ (modeE f k + modeE (nonlin f) k) / 2 := by
  unfold transfer modeE
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f k a‖ - ‖nonlin f k a‖)]

lemma wave_pow_le (n : ℕ) (k : Mode) : waveSq k ^ n ≤ (4 * π ^ 2) ^ n * (1 + modeSq k) ^ n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (waveSq_nn'' k) ?_ n
  unfold waveSq
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma pow_rpow (n m : ℕ) (k : Mode) :
    (1 + modeSq k) ^ n * (1 + modeSq k) ^ (-((n:ℝ) + m)) = (1 + modeSq k) ^ (-(m:ℝ)) := by
  have b := base_pos k
  rw [← Real.rpow_natCast, ← Real.rpow_add b]
  congr 1
  ring

theorem majorant (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      |waveSq k ^ n * modeE (u t) k| ≤ B k ∧ |waveSq k ^ (n+1) * modeE (u t) k| ≤ B k
        ∧ |waveSq k ^ n * transfer (u t) k| ≤ B k := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM⟩ := uniform_hs hν hu hD ((n:ℝ) + 4) (by linarith)
  obtain ⟨C, C0, hC⟩ := OpenObligations.Torus.K5.Closed.K5a_nonlin_closed ((n:ℝ) + 4) (by linarith)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have M0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (4 * π ^ 2) ^ n * M' + (4 * π ^ 2) ^ (n+1) * M'
      + (4 * π ^ 2) ^ n * (M' + C * M' ^ 2) := ⟨_, rfl⟩
  refine ⟨fun k => K * (1 + modeSq k) ^ (-(3:ℝ)),
    (OpenObligations.Torus.K2.summable_weight_inv 3 (by norm_num)).mul_left K, fun t ht k => ?_⟩
  have b := base_pos k
  have b1 : 1 ≤ 1 + modeSq k := by have := modeSq_nn' k; linarith
  have hs := inHs_along hν hu hD ((n:ℝ) + 4) ht
  have hsM : hsNormSq ((n:ℝ) + 4) (u t) ≤ M' := (hM t ht).trans (by rw [hM']; exact le_max_left _ _)
  have hs0 : 0 ≤ hsNormSq ((n:ℝ) + 4) (u t) :=
    Finset.sum_nonneg fun i _ => tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have div : DivFree (u t) := Jacobs.Geometry.Preserve.divFree_preserved 2 ν T u₀ u hu hD.div t ht
  obtain ⟨Ns, Nb⟩ := hC (u t) hs div
  have Nb' : hsNormSq ((n:ℝ) + 4 - 1) (nonlin (u t)) ≤ C * M' ^ 2 :=
    Nb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsM 2) C0.le)
  have E := mode_decay hs hsM k
  have N := mode_decay Ns Nb' k
  have A0 : 0 < (4 * π ^ 2) := by positivity
  have q0 : 0 ≤ (1 + modeSq k) ^ (-(3:ℝ)) := Real.rpow_nonneg b.le _
  have p4 : (1 + modeSq k) ^ n * (1 + modeSq k) ^ (-((n:ℝ) + 4)) ≤ (1 + modeSq k) ^ (-(3:ℝ)) := by
    have h := pow_rpow n 4 k
    push_cast at h
    rw [h]
    exact Real.rpow_le_rpow_of_exponent_le b1 (by norm_num)
  have p3 : (1 + modeSq k) ^ (n+1) * (1 + modeSq k) ^ (-((n:ℝ) + 4)) = (1 + modeSq k) ^ (-(3:ℝ)) := by
    have h := pow_rpow (n+1) 3 k
    push_cast at h
    rw [show (n:ℝ) + 4 = (n:ℝ) + 1 + 3 by ring]
    exact h
  have p3' : (1 + modeSq k) ^ n * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) = (1 + modeSq k) ^ (-(3:ℝ)) := by
    have h := pow_rpow n 3 k
    push_cast at h
    rw [show (n:ℝ) + 4 - 1 = (n:ℝ) + 3 by ring]
    exact h
  have t1 : waveSq k ^ n * modeE (u t) k ≤ (4 * π ^ 2) ^ n * M' * (1 + modeSq k) ^ (-(3:ℝ)) := by
    have h := mul_le_mul (wave_pow_le n k) E (modeE_nn' _ _) (mul_nonneg (pow_nonneg A0.le _) (pow_nonneg b.le _))
    refine h.trans ?_
    have e : (4 * π ^ 2) ^ n * (1 + modeSq k) ^ n * (M' * (1 + modeSq k) ^ (-((n:ℝ) + 4)))
        = (4 * π ^ 2) ^ n * M' * ((1 + modeSq k) ^ n * (1 + modeSq k) ^ (-((n:ℝ) + 4))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left p4 (mul_nonneg (pow_nonneg A0.le _) M0)
  have t2 : waveSq k ^ (n+1) * modeE (u t) k ≤ (4 * π ^ 2) ^ (n+1) * M' * (1 + modeSq k) ^ (-(3:ℝ)) := by
    have h := mul_le_mul (wave_pow_le (n+1) k) E (modeE_nn' _ _)
      (mul_nonneg (pow_nonneg A0.le _) (pow_nonneg b.le _))
    refine h.trans (le_of_eq ?_)
    rw [← p3]
    ring
  have t3 : |waveSq k ^ n * transfer (u t) k|
      ≤ (4 * π ^ 2) ^ n * (M' + C * M' ^ 2) * (1 + modeSq k) ^ (-(3:ℝ)) := by
    have E' : modeE (u t) k ≤ M' * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) :=
      E.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le b1 (by linarith)) M0)
    have r0 : 0 ≤ (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) := Real.rpow_nonneg b.le _
    have T1 : |transfer (u t) k| ≤ (M' + C * M' ^ 2) * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) := by
      have h := transfer_le (u t) k
      have e : (M' + C * M' ^ 2) * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1))
          = M' * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) + C * M' ^ 2 * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) := by
        ring
      have z1 : 0 ≤ M' * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) := mul_nonneg M0 r0
      have z2 : 0 ≤ C * M' ^ 2 * (1 + modeSq k) ^ (-((n:ℝ) + 4 - 1)) :=
        mul_nonneg (mul_nonneg C0.le (sq_nonneg _)) r0
      rw [e]
      linarith
    rw [abs_mul, abs_of_nonneg (pow_nonneg (waveSq_nn'' k) n)]
    have h := mul_le_mul (wave_pow_le n k) T1 (abs_nonneg _) (mul_nonneg (pow_nonneg A0.le _) (pow_nonneg b.le _))
    refine h.trans (le_of_eq ?_)
    rw [← p3']
    ring
  have x1 : 0 ≤ (4 * π ^ 2) ^ n * M' := mul_nonneg (pow_nonneg A0.le _) M0
  have x2 : 0 ≤ (4 * π ^ 2) ^ (n+1) * M' := mul_nonneg (pow_nonneg A0.le _) M0
  have x3 : 0 ≤ (4 * π ^ 2) ^ n * (M' + C * M' ^ 2) :=
    mul_nonneg (pow_nonneg A0.le _) (add_nonneg M0 (mul_nonneg C0.le (sq_nonneg _)))
  have eK : K * (1 + modeSq k) ^ (-(3:ℝ)) = (4 * π ^ 2) ^ n * M' * (1 + modeSq k) ^ (-(3:ℝ))
      + (4 * π ^ 2) ^ (n+1) * M' * (1 + modeSq k) ^ (-(3:ℝ))
      + (4 * π ^ 2) ^ n * (M' + C * M' ^ 2) * (1 + modeSq k) ^ (-(3:ℝ)) := by
    rw [hK]; ring
  have y1 := mul_nonneg x1 q0
  have y2 := mul_nonneg x2 q0
  have y3 := mul_nonneg x3 q0
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (pow_nonneg (waveSq_nn'' k) _) (modeE_nn' _ _))]
    show _ ≤ K * (1 + modeSq k) ^ (-(3:ℝ))
    linarith
  · rw [abs_of_nonneg (mul_nonneg (pow_nonneg (waveSq_nn'' k) _) (modeE_nn' _ _))]
    show _ ≤ K * (1 + modeSq k) ^ (-(3:ℝ))
    linarith
  · show _ ≤ K * (1 + modeSq k) ^ (-(3:ℝ))
    linarith

lemma coeff_cont (hu : MildSolution 2 ν T u₀ u) (k : Mode) (a : Fin 3) :
    ContinuousOn (fun t => u t k a) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, δ0, H⟩ := hu.continuous t ht (ε ^ 2) (pow_pos hε 2)
  refine ⟨δ, δ0, fun t' ht' d => ?_⟩
  have h := H t' ht' (by rwa [Real.dist_eq] at d)
  have hd := inHs_sub (hu.inHs t' ht') (hu.inHs t ht)
  have m := mode_le hd k
  have one : 1 ≤ (1 + modeSq k) ^ (2:ℝ) :=
    Real.one_le_rpow (by have := modeSq_nn' k; linarith) (by norm_num)
  have c : ‖u t' k a - u t k a‖ ^ 2 ≤ modeE (u t' - u t) k :=
    Finset.single_le_sum (f := fun b => ‖(u t' - u t) k b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have l : modeE (u t' - u t) k ≤ (1 + modeSq k) ^ (2:ℝ) * modeE (u t' - u t) k :=
    le_mul_of_one_le_left (modeE_nn' _ _) one
  have f : ‖u t' k a - u t k a‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt (c.trans (l.trans m)) h
  rw [dist_eq_norm]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 f

lemma transfer_cont (hu : MildSolution 2 ν T u₀ u) (k : Mode) :
    ContinuousOn (fun t => transfer (u t) k) (Icc 0 T) := by
  unfold transfer
  refine Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun a _ => ?_)
  exact (coeff_cont hu k a).star.mul
    (OpenObligations.Torus.Fidelity.nonlin_continuousOn 2 (by norm_num) T u hu.inHs hu.continuous k a)

lemma modeE_cont' (hu : MildSolution 2 ν T u₀ u) (k : Mode) : ContinuousOn (fun t => modeE (u t) k) (Icc 0 T) := by
  unfold modeE
  exact continuousOn_finsetSum _ fun a _ => (coeff_cont hu k a).norm.pow 2

lemma summable_mom (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    Summable (fun k => waveSq k ^ n * modeE (u t) k) ∧ Summable (fun k => waveSq k ^ (n+1) * modeE (u t) k)
      ∧ Summable (fun k => waveSq k ^ n * transfer (u t) k) := by
  obtain ⟨B, sB, hB⟩ := majorant hν hu hD n
  exact ⟨Summable.of_norm_bounded sB fun k => (hB t ht k).1,
    Summable.of_norm_bounded sB fun k => (hB t ht k).2.1,
    Summable.of_norm_bounded sB fun k => (hB t ht k).2.2⟩

theorem mom_increment (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) {a b : ℝ}
    (a0 : 0 ≤ a) (ab : a ≤ b) (bT : b ≤ T) :
    mom n (u b) - mom n (u a) = ∫ s in a..b, (-(2 * ν) * mom (n+1) (u s) - 2 * tmom n (u s)) := by
  have aI : a ∈ Icc (0:ℝ) T := ⟨a0, ab.trans bT⟩
  have bI : b ∈ Icc (0:ℝ) T := ⟨a0.trans ab, bT⟩
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc a0 bT
  obtain ⟨B, sB, hB⟩ := majorant hν hu hD n
  obtain ⟨R, hR⟩ : ∃ R : Mode → ℝ → ℝ, R = fun k s =>
      -(2 * ν) * (waveSq k ^ (n+1) * modeE (u s) k) - 2 * (waveSq k ^ n * transfer (u s) k) := ⟨_, rfl⟩
  have Rc : ∀ k, ContinuousOn (R k) (Icc 0 T) := fun k => by
    rw [hR]
    exact (continuousOn_const.mul (continuousOn_const.mul (modeE_cont' hu k))).sub
      (continuousOn_const.mul (continuousOn_const.mul (transfer_cont hu k)))
  have Rb : ∀ k, ∀ s ∈ Icc (0:ℝ) T, ‖R k s‖ ≤ 2 * ν * B k + 2 * B k := by
    intro k s hs
    obtain ⟨_, h2, h3⟩ := hB s hs k
    have p : 0 ≤ 2 * ν := by linarith
    rw [hR, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left h2 p
    · rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left h3 two_pos.le
  have term : ∀ k, ∫ s in a..b, R k s = waveSq k ^ n * modeE (u b) k - waveSq k ^ n * modeE (u a) k := by
    intro k
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab
      ((continuousOn_const.mul (modeE_cont' hu k)).mono sub) (fun s hs => ?_)
      (((Rc k).mono sub).intervalIntegrable_of_Icc ab)
    have sI : s ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt a0 hs.1, lt_of_lt_of_le hs.2 bT⟩
    refine ((modeE_deriv hu hD.div k sI).const_mul (waveSq k ^ n)).congr_deriv ?_
    rw [hR]
    ring
  have U : uIoc a b ⊆ Icc 0 T := fun s hs => by
    rw [uIoc_of_le ab] at hs
    exact sub (Ioc_subset_Icc_self hs)
  have main : HasSum (fun k => ∫ s in a..b, R k s) (∫ s in a..b, ∑' k, R k s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => 2 * ν * B k + 2 * B k)
      (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact ((Rc k).mono U).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun s hs => Rb k s (U hs)
    · exact Eventually.of_forall fun s _ => (sB.mul_left (2 * ν)).add (sB.mul_left 2)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s hs =>
        (Summable.of_norm_bounded ((sB.mul_left (2 * ν)).add (sB.mul_left 2)) fun k => Rb k s (U hs)).hasSum
  have left : HasSum (fun k => ∫ s in a..b, R k s) (mom n (u b) - mom n (u a)) := by
    simp only [term]
    exact (summable_mom hν hu hD n bI).1.hasSum.sub (summable_mom hν hu hD n aI).1.hasSum
  rw [left.unique main]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ab] at hs
  have sI := sub hs
  obtain ⟨_, s2, s3⟩ := summable_mom hν hu hD n sI
  simp only [hR]
  rw [(s2.mul_left (-(2 * ν))).tsum_sub (s3.mul_left 2), tsum_mul_left, tsum_mul_left]
  rfl

lemma mom_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) :
    ContinuousOn (fun s => mom n (u s)) (Icc 0 T) := by
  obtain ⟨B, sB, hB⟩ := majorant hν hu hD n
  exact continuousOn_tsum (fun k => continuousOn_const.mul (modeE_cont' hu k)) sB fun k s hs => (hB s hs k).1

lemma mom_succ_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) :
    ContinuousOn (fun s => mom (n+1) (u s)) (Icc 0 T) := by
  obtain ⟨B, sB, hB⟩ := majorant hν hu hD n
  exact continuousOn_tsum (fun k => continuousOn_const.mul (modeE_cont' hu k)) sB fun k s hs => (hB s hs k).2.1

lemma tmom_cont (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) :
    ContinuousOn (fun s => tmom n (u s)) (Icc 0 T) := by
  obtain ⟨B, sB, hB⟩ := majorant hν hu hD n
  exact continuousOn_tsum (fun k => continuousOn_const.mul (transfer_cont hu k)) sB fun k s hs => (hB s hs k).2.2

theorem mom_hasDerivWithinAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => mom n (u s)) (-(2 * ν) * mom (n+1) (u t) - 2 * tmom n (u t)) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => -(2 * ν) * mom (n+1) (u s) - 2 * tmom n (u s) := ⟨_, rfl⟩
  have gc : ContinuousOn g (Icc 0 T) := by
    rw [hg]
    exact (continuousOn_const.mul (mom_succ_cont hν hu hD n)).sub (continuousOn_const.mul (tmom_cont hν hu hD n))
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, g' = IccExtend hT ((Icc (0:ℝ) T).restrict g) := ⟨_, rfl⟩
  have g'c : Continuous g' := by
    rw [hg']
    exact (continuousOn_iff_continuous_restrict.1 gc).Icc_extend'
  have eqg : ∀ s ∈ Icc (0:ℝ) T, g' s = g s := fun s hs => by
    rw [hg', IccExtend_of_mem hT _ hs]
    rfl
  have d : HasDerivAt (fun s => mom n (u 0) + ∫ r in (0:ℝ)..s, g' r) (g' t) t :=
    (intervalIntegral.integral_hasDerivAt_right (g'c.intervalIntegrable _ _)
      (g'c.stronglyMeasurableAtFilter _ _) g'c.continuousAt).const_add _
  have e : ∀ s ∈ Icc (0:ℝ) T, mom n (u s) = mom n (u 0) + ∫ r in (0:ℝ)..s, g' r := by
    intro s hs
    have h := mom_increment hν hu hD n le_rfl hs.1 hs.2
    have c : ∫ r in (0:ℝ)..s, g' r = ∫ r in (0:ℝ)..s, g r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      exact eqg r ⟨hr.1, hr.2.trans hs.2⟩
    rw [c, hg]
    linarith
  have v : g' t = -(2 * ν) * mom (n+1) (u t) - 2 * tmom n (u t) := by rw [eqg t ht, hg]
  rw [← v]
  exact d.hasDerivWithinAt.congr e (e t ht)

theorem mom_hasDerivAt (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => mom n (u s)) (-(2 * ν) * mom (n+1) (u t) - 2 * tmom n (u t)) t :=
  (mom_hasDerivWithinAt hν hu hD n (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma mom_zero (f : Field) : mom 0 f = total f := by
  unfold mom total
  simp

lemma mom_one (f : Field) : mom 1 f = gradSq f := by
  unfold mom gradSq
  simp

lemma mom_two (f : Field) : mom 2 f = lapSq f := rfl

lemma mom_three (f : Field) : mom 3 f = Jacobs.Geometry.Escape.cubeSq f := rfl

lemma cls_h2 {f : Field} (c : Cls f) : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) c.h3

lemma tmom_zero {f : Field} (c : Cls f) : tmom 0 f = 0 := by
  unfold tmom
  simp only [pow_zero, one_mul]
  exact (transfer_cancels (cls_h2 c) c.div c.real).tsum_eq

lemma tmom_one {f : Field} (c : Cls f) : tmom 1 f = -stretching f := by
  unfold tmom
  simp only [pow_one]
  exact (stretching_survives c.h3 c.div c.real).tsum_eq

theorem balances (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => total (u s)) (-(2 * ν * gradSq (u t))) (Icc 0 T) t
    ∧ HasDerivWithinAt (fun s => gradSq (u s)) (2 * stretching (u t) - 2 * ν * lapSq (u t)) (Icc 0 T) t
    ∧ HasDerivWithinAt (fun s => lapSq (u s))
        (2 * Uu (u t) - 2 * ν * Jacobs.Geometry.Escape.cubeSq (u t)) (Icc 0 T) t := by
  have c := cls_along hν hu hD ht
  have h0 := mom_hasDerivWithinAt hν hu hD 0 ht
  have h1 := mom_hasDerivWithinAt hν hu hD 1 ht
  have h2 := mom_hasDerivWithinAt hν hu hD 2 ht
  simp only [mom_zero, Nat.zero_add, mom_one, tmom_zero c] at h0
  simp only [mom_one, Nat.reduceAdd, mom_two, tmom_one c] at h1
  simp only [mom_two, Nat.reduceAdd, mom_three] at h2
  refine ⟨h0.congr_deriv (by ring), h1.congr_deriv (by ring), h2.congr_deriv (by unfold Uu; ring)⟩

theorem lapSq_increment (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) {a b : ℝ}
    (a0 : 0 ≤ a) (ab : a ≤ b) (bT : b ≤ T) :
    lapSq (u b) - lapSq (u a)
      = ∫ s in a..b, (2 * Uu (u s) - 2 * ν * Jacobs.Geometry.Escape.cubeSq (u s)) := by
  have h := mom_increment hν hu hD 2 a0 ab bT
  simp only [mom_two, Nat.reduceAdd, mom_three] at h
  rw [h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold Uu
  ring

theorem spread_motion (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => shellRatio (u s))
      (2 * shellRatio (u t) * (Uu (u t) / lapSq (u t) - 2 * stretching (u t) / gradSq (u t))
        - 2 * ν * (lapSq (u t) / gradSq (u t)) * Jacobs.Geometry.Escape.kk (u t)) (Icc 0 T) t := by
  obtain ⟨de, dG, dH⟩ := balances hν hu hD ht
  have c := cls_along hν hu hD ht
  have e0 := energy_never_vanishes hν hu hD h0 t ht
  have G0 := grad_pos_along hν hu hD h0 ht
  have H0 : 0 < lapSq (u t) := lt_of_lt_of_le (mul_pos (by positivity) G0) (grad_le_lap (cls_h2 c))
  have d := (de.mul dH).div (dG.pow 2) (pow_ne_zero 2 G0.ne')
  unfold shellRatio
  refine d.congr_deriv ?_
  unfold Jacobs.Geometry.Escape.kk shellRatio
  obtain ⟨e, he⟩ : ∃ e, e = total (u t) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = gradSq (u t) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = lapSq (u t) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Jacobs.Geometry.Escape.cubeSq (u t) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = stretching (u t) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Uu (u t) := ⟨_, rfl⟩
  simp only [Pi.mul_apply, Pi.pow_apply, ← he, ← hG, ← hH, ← hJ, ← hS, ← hU]
  have e1 : e ≠ 0 := by rw [he]; exact e0.ne'
  have G1 : G ≠ 0 := by rw [hG]; exact G0.ne'
  have H1 : H ≠ 0 := by rw [hH]; exact H0.ne'
  push_cast
  field_simp
  ring

theorem log_spread {ν e G H S U q κ w ρ : ℝ} (ν0 : ν ≠ 0) (e0 : e ≠ 0) (G0 : G ≠ 0) (H0 : H ≠ 0)
    (q0 : q ≠ 0) (q1 : q - 1 ≠ 0) (hq : q = e * H / G ^ 2) (hκ : κ = ρ / (q - 1))
    (hw : w = ((κ + 2) * S * H / G - U) / (ν * (G / e) * H)) :
    (2 * q * (U / H - 2 * S / G) - 2 * ν * (H / G) * ρ) / q
      = κ * ((2 * S - 2 * ν * H) / G - (-(2 * ν * G)) / e) - w * (2 * ν * G / e) := by
  have hρ : ρ = κ * (q - 1) := by rw [hκ]; field_simp
  have hH : H = q * G ^ 2 / e := by rw [hq]; field_simp
  rw [hw, hρ, hH]
  field_simp
  ring

lemma pair_leray {f : Field} (div : DivFree f) (mean : f 0 = 0) (k : Mode) :
    (∑ a, star (f k a) * lerayField (nonlin f) k a).re = transfer f k := by
  unfold transfer lerayField leray
  by_cases h : k = 0
  · subst h
    simp [mean]
  simp only [h, if_false]
  congr 1
  have z : ∑ a, star (f k a) * ((k a : ℤ) : ℂ) = 0 := by
    have d := congrArg star (div k)
    rw [star_sum, star_zero] at d
    rw [← d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul']
    simp [mul_comm]
  have s : ∀ c : ℂ, ∑ a, star (f k a) * (nonlin f k a - c * ((k a : ℤ) : ℂ))
      = ∑ a, star (f k a) * nonlin f k a := by
    intro c
    have e : ∀ a, star (f k a) * (nonlin f k a - c * ((k a : ℤ) : ℂ))
        = star (f k a) * nonlin f k a - c * (star (f k a) * ((k a : ℤ) : ℂ)) := fun a => by ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, z, mul_zero, sub_zero]
  exact s _

def Wfield (f : Field) : Field := fun k a =>
  lerayField (nonlin f) k a
    + ((stretching f * total f / D f * (waveSq k - gradSq f / total f) : ℝ) : ℂ) * f k a

theorem hidden_pairing (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) (hDp : 0 < D (u t)) :
    HasSum (fun k => waveSq k ^ 2 * (∑ a, star (u t k a) * Wfield (u t) k a).re)
      ((Jacobs.Geometry.Escape.kk (u t) / (shellRatio (u t) - 1) + 2) * stretching (u t) * lapSq (u t)
          / gradSq (u t) - Uu (u t)) := by
  have c := cls_along hν hu hD ht
  have e0 := energy_never_vanishes hν hu hD h0 t ht
  have G0 := grad_pos_along hν hu hD h0 ht
  have H0 : 0 < lapSq (u t) := lt_of_lt_of_le (mul_pos (by positivity) G0) (grad_le_lap (cls_h2 c))
  obtain ⟨s2, s3, t2⟩ := summable_mom hν hu hD 2 ht
  obtain ⟨k', hk⟩ : ∃ k' : ℝ, k' = stretching (u t) * total (u t) / D (u t) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = gradSq (u t) / total (u t) := ⟨_, rfl⟩
  have pt : ∀ k, waveSq k ^ 2 * (∑ a, star (u t k a) * Wfield (u t) k a).re
      = waveSq k ^ 2 * transfer (u t) k
        + (k' * (waveSq k ^ (2+1) * modeE (u t) k) - k' * m * (waveSq k ^ 2 * modeE (u t) k)) := by
    intro k
    have e : ∑ a, star (u t k a) * Wfield (u t) k a
        = (∑ a, star (u t k a) * lerayField (nonlin (u t)) k a)
          + ((k' * (waveSq k - m) : ℝ) : ℂ) * ((modeE (u t) k : ℝ) : ℂ) := by
      unfold Wfield modeE
      rw [← hk, ← hm, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have n : star (u t k a) * u t k a = ((‖u t k a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        ring
      rw [mul_add, ← n]
      ring
    rw [e, Complex.add_re, pair_leray c.div c.mean, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have h := t2.hasSum.add ((s3.hasSum.mul_left k').sub (s2.hasSum.mul_left (k' * m)))
  have h' := h.congr_fun pt
  convert h' using 1
  have i1 : ∑' k, waveSq k ^ (2+1) * modeE (u t) k = Jacobs.Geometry.Escape.cubeSq (u t) := rfl
  have i2 : ∑' k, waveSq k ^ 2 * modeE (u t) k = lapSq (u t) := rfl
  have i3 : ∑' k, waveSq k ^ 2 * transfer (u t) k = -Uu (u t) := by
    unfold Uu tmom; ring
  rw [i1, i2, i3, hk, hm]
  have q1 : shellRatio (u t) - 1 = D (u t) / gradSq (u t) ^ 2 := by
    unfold shellRatio D
    have := G0.ne'
    field_simp
  rw [q1]
  unfold Jacobs.Geometry.Escape.kk shellRatio
  have Dd : D (u t) = total (u t) * lapSq (u t) - gradSq (u t) ^ 2 := rfl
  obtain ⟨e, he⟩ : ∃ e, e = total (u t) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = gradSq (u t) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = lapSq (u t) := ⟨_, rfl⟩
  rw [← he, ← hG, ← hH] at Dd
  have Dn : e * H - G ^ 2 ≠ 0 := by rw [← Dd]; exact hDp.ne'
  rw [← he, ← hG, ← hH, Dd]
  have e1 : e ≠ 0 := by rw [he]; exact e0.ne'
  have G1 : G ≠ 0 := by rw [hG]; exact G0.ne'
  have H1 : H ≠ 0 := by rw [hH]; exact H0.ne'
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = e * H - G ^ 2 := ⟨_, rfl⟩
  have hH' : H = (Δ + G ^ 2) / e := by
    rw [hΔ]; field_simp; ring
  rw [← hΔ]
  have Δ0 : Δ ≠ 0 := by rw [hΔ]; exact Dn
  have H2 : Δ + G ^ 2 ≠ 0 := fun z => H1 (by rw [hH', z, zero_div])
  rw [hH']
  field_simp
  ring

theorem two_level {f : Field} (c : Cls f) {l1 l2 : ℝ}
    (supp : ∀ k, transfer f k ≠ 0 → waveSq k = l1 ∨ waveSq k = l2) : Uu f = (l1 + l2) * stretching f := by
  have h1 := stretching_survives c.h3 c.div c.real
  have h0 := transfer_cancels (cls_h2 c) c.div c.real
  have h : HasSum (fun k => waveSq k ^ 2 * transfer f k) ((l1 + l2) * (-stretching f) - l1 * l2 * 0) := by
    refine ((h1.mul_left (l1 + l2)).sub (h0.mul_left (l1 * l2))).congr_fun fun k => ?_
    by_cases z : transfer f k = 0
    · rw [z]; ring
    have e : (waveSq k - l1) * (waveSq k - l2) = 0 := by
      rcases supp k z with h | h <;> rw [h] <;> ring
    linear_combination (transfer f k) * e
  unfold Uu tmom
  rw [h.tsum_eq]
  ring

end Jacobs.Geometry.Moments
