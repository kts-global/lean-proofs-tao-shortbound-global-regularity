import E37P36_Split_v2
import E37P30_Remaining_v1
import E37P23_Window_v2
import Review_LogWindow
import E37P8_Out_v1
import E37P13_Small2_v1
import OpenObligations.K5.Picard2a
import OpenObligations.K5.Glue
import OpenObligations.K5.Local
import OpenObligations.K5.Smooth

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Near (cf near_bound_int)
open scoped BigOperators Real Topology

namespace Jacobs.Geometry.Converse

variable {ν T : ℝ} {u₀ a f g : Field} {u U : ℝ → Field}

lemma modeSq_nn' (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma waveSq_ge_one {k : Mode} (hk : k ≠ 0) : 1 ≤ waveSq k := by
  have h1 : 1 ≤ modeSq k := by
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.1 hk
    have h2 : (1:ℤ) ≤ (k i) ^ 2 := by
      have := Int.one_le_abs hi
      nlinarith [sq_abs (k i)]
    have h3 : (1:ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h2
    exact h3.trans (Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have π3 := Real.pi_gt_three
  have c : (1:ℝ) ≤ 4 * π ^ 2 := by nlinarith
  unfold waveSq
  exact one_le_mul_of_one_le_of_one_le c h1

lemma wave_le (k : Mode) : waveSq k ≤ 4 * π ^ 2 * weight 2 k ^ 2 := by
  rw [w2]
  unfold waveSq
  have := modeSq_nn' k
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

lemma sum_grad (hf : InHs 2 f) : Summable fun k => waveSq k * modeE f k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (waveSq_nn k) (modeE_nn f k))
    (fun k => by
      have := mul_le_mul_of_nonneg_right (wave_le k) (modeE_nn f k)
      simpa [mul_assoc] using this)
    ((hasSum_hs 2 hf).summable.mul_left (4 * π ^ 2))

lemma grad_le_hs2 (hf : InHs 2 f) : gradSq f ≤ 4 * π ^ 2 * hsNormSq 2 f := by
  have h := hasSum_hs 2 hf
  rw [← h.tsum_eq, ← tsum_mul_left]
  unfold gradSq
  refine (sum_grad hf).tsum_le_tsum (fun k => ?_) (h.summable.mul_left _)
  have := mul_le_mul_of_nonneg_right (wave_le k) (modeE_nn f k)
  simpa [mul_assoc] using this

lemma sum_lap (hf : InHs 2 f) : Summable fun k => waveSq k ^ 2 * modeE f k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)) (fun k => ?_)
    ((hasSum_hs 2 hf).summable.mul_left (16 * π ^ 4))
  have h : waveSq k ^ 2 ≤ 16 * π ^ 4 * weight 2 k ^ 2 := by
    rw [w2]
    have e : waveSq k ^ 2 = 16 * π ^ 4 * modeSq k ^ 2 := by unfold waveSq; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (modeSq_nn' k) (by linarith) 2) (by positivity)
  have := mul_le_mul_of_nonneg_right h (modeE_nn f k)
  simpa [mul_assoc] using this

lemma modeE_add_le (f g : Field) (k : Mode) : modeE (f + g) k ≤ 2 * modeE f k + 2 * modeE g k := by
  unfold modeE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have t : ‖(f + g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := norm_add_le _ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖f k i‖ - ‖g k i‖)]

lemma modeE_sub_le (f g : Field) (k : Mode) : modeE (f - g) k ≤ 2 * modeE f k + 2 * modeE g k := by
  unfold modeE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have t : ‖(f - g) k i‖ ≤ ‖f k i‖ + ‖g k i‖ := norm_sub_le _ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖f k i‖ - ‖g k i‖)]

lemma grad_split (hf : InHs 2 f) (hg : InHs 2 g) : gradSq f ≤ 2 * gradSq g + 2 * gradSq (f - g) := by
  have h : InHs 2 (f - g) := OpenObligations.Torus.Fidelity.inHs_sub hf hg
  unfold gradSq
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((sum_grad hg).mul_left 2).tsum_add ((sum_grad h).mul_left 2)]
  refine (sum_grad hf).tsum_le_tsum (fun k => ?_) (((sum_grad hg).mul_left 2).add ((sum_grad h).mul_left 2))
  have m : modeE f k ≤ 2 * modeE g k + 2 * modeE (f - g) k := by
    have := modeE_add_le g (f - g) k
    rwa [add_sub_cancel] at this
  have := mul_le_mul_of_nonneg_left m (waveSq_nn k)
  linarith

lemma lap_sub_le (hf : InHs 2 f) (hg : InHs 2 g) : lapSq (f - g) ≤ 2 * lapSq f + 2 * lapSq g := by
  have h : InHs 2 (f - g) := OpenObligations.Torus.Fidelity.inHs_sub hf hg
  unfold lapSq
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((sum_lap hf).mul_left 2).tsum_add ((sum_lap hg).mul_left 2)]
  refine (sum_lap h).tsum_le_tsum (fun k => ?_) (((sum_lap hf).mul_left 2).add ((sum_lap hg).mul_left 2))
  have := mul_le_mul_of_nonneg_left (modeE_sub_le f g k) (sq_nonneg (waveSq k))
  linarith

lemma grad_sub_comm (f g : Field) : gradSq (f - g) = gradSq (g - f) := by
  unfold gradSq modeE
  refine tsum_congr fun k => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

def box (N : ℕ) : Finset Mode := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) N

lemma wave_big {N : ℕ} (hN : 1 ≤ N) {k : Mode} (hk : k ∉ box N) : (N:ℝ) ≤ waveSq k := by
  unfold box at hk
  rw [Fintype.mem_piFinset] at hk
  obtain ⟨i, hi⟩ := not_forall.1 hk
  rw [Finset.mem_Icc] at hi
  have N1 : (1:ℤ) ≤ N := by exact_mod_cast hN
  have h1 : (N:ℤ) ≤ (k i) ^ 2 := by
    rcases not_and_or.1 hi with h | h
    · have : (N:ℤ) ≤ -(k i) := by omega
      nlinarith
    · have : (N:ℤ) ≤ k i := by omega
      nlinarith
  have h2 : (N:ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 : (N:ℝ) ≤ modeSq k := h2.trans (Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have π3 := Real.pi_gt_three
  have c : (1:ℝ) ≤ 4 * π ^ 2 := by nlinarith
  unfold waveSq
  exact h3.trans (le_mul_of_one_le_left (modeSq_nn' k) c)

lemma grad_tail {N : ℕ} (hN : 1 ≤ N) (hf : InHs 2 f) :
    gradSq f ≤ (∑ k ∈ box N, waveSq k * modeE f k) + lapSq f / N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have s1 : Summable fun k => if k ∈ box N then waveSq k * modeE f k else 0 :=
    summable_of_ne_finset_zero (s := box N) fun k hk => if_neg hk
  have e : (∑' k, if k ∈ box N then waveSq k * modeE f k else 0) = ∑ k ∈ box N, waveSq k * modeE f k := by
    rw [tsum_eq_sum (s := box N) fun k hk => if_neg hk]
    exact Finset.sum_congr rfl fun k hk => if_pos hk
  have s2 : Summable fun k => waveSq k ^ 2 * modeE f k / N := (sum_lap hf).div_const _
  unfold gradSq lapSq
  rw [← e, ← tsum_div_const, ← s1.tsum_add s2]
  refine (sum_grad hf).tsum_le_tsum (fun k => ?_) (s1.add s2)
  have p := mul_nonneg (waveSq_nn k) (modeE_nn f k)
  split_ifs with h
  · have : 0 ≤ waveSq k ^ 2 * modeE f k / N := div_nonneg (mul_nonneg (sq_nonneg _) (modeE_nn f k)) N0.le
    linarith
  · rw [zero_add, le_div_iff₀ N0]
    have := mul_le_mul_of_nonneg_left (wave_big hN h) p
    nlinarith

lemma compact_h2 (w : ℕ → Field) (K : ℝ) (h2 : ∀ n, InHs 2 (w n)) (hd : ∀ n, DivFree (w n))
    (hr : ∀ n, IsRealField (w n)) (h0 : ∀ n, w n 0 = 0) (hK : ∀ n, lapSq (w n) ≤ K) :
    ∃ (v : Field) (φ : ℕ → ℕ), StrictMono φ ∧ InHs 2 v ∧ DivFree v ∧ IsRealField v ∧ v 0 = 0 ∧
      Tendsto (fun n => gradSq (w (φ n) - v)) atTop (𝓝 0) := by
  have K0 : 0 ≤ K := (lapSq_nn (w 0)).trans (hK 0)
  have coeff : ∀ n, ∀ k, ‖w n k‖ ≤ Real.sqrt K := by
    intro n k
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [h0 n]; simp
    refine Real.le_sqrt_of_sq_le ?_
    have a1 : ‖w n k i‖ ^ 2 ≤ modeE (w n) k :=
      Finset.single_le_sum (f := fun j => ‖w n k j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have a2 : modeE (w n) k ≤ waveSq k ^ 2 * modeE (w n) k :=
      le_mul_of_one_le_left (modeE_nn _ k) (one_le_pow₀ (waveSq_ge_one hk))
    have a3 : waveSq k ^ 2 * modeE (w n) k ≤ lapSq (w n) :=
      (sum_lap (h2 n)).le_tsum k fun j _ => mul_nonneg (sq_nonneg _) (modeE_nn _ j)
    exact a1.trans (a2.trans (a3.trans (hK n)))
  have C : IsCompact (Set.univ.pi fun _ : Mode => Metric.closedBall (0 : Vec) (Real.sqrt K)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨v, -, φ, hφ, hlim⟩ := C.tendsto_subseq (x := w) fun n => by
    intro k _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact coeff n k
  have pt : ∀ k i, Tendsto (fun n => w (φ n) k i) atTop (𝓝 (v k i)) := fun k i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim k) i
  have hsb : ∀ n, hsNormSq 2 (w (φ n)) ≤ 4 / (16 * π ^ 4) * K := fun n =>
    (hsNormSq2_le (h2 _) (h0 _)).trans (mul_le_mul_of_nonneg_left (hK _) (by positivity))
  obtain ⟨v2, -⟩ := OpenObligations.Torus.Picard2.fatou 2 _ (fun n => w (φ n)) v (fun n => h2 _) hsb pt
  have vd : DivFree v := fun k => by
    have : Tendsto (fun n => ∑ i, (k i : ℂ) * w (φ n) k i) atTop (𝓝 (∑ i, (k i : ℂ) * v k i)) :=
      tendsto_finset_sum _ fun i _ => (pt k i).const_mul _
    exact tendsto_nhds_unique this (by simp only [hd _ k]; exact tendsto_const_nhds)
  have vr : IsRealField v := fun k i => by
    refine tendsto_nhds_unique (pt (-k) i) ?_
    simp only [hr _ k i]
    exact (pt k i).star
  have v0 : v 0 = 0 := by
    funext i
    refine tendsto_nhds_unique (pt 0 i) ?_
    simp only [h0, Pi.zero_apply]
    exact tendsto_const_nhds
  refine ⟨v, φ, hφ, v2, vd, vr, v0, ?_⟩
  set M : ℝ := 2 * K + 2 * lapSq v with hM
  have M0 : 0 ≤ M := by have := lapSq_nn v; rw [hM]; linarith
  refine Metric.tendsto_atTop.2 fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε + 1)
  have q : 0 ≤ 2 * M / ε := div_nonneg (by linarith) ε0.le
  have N1 : 1 ≤ N := by
    have : (1:ℝ) < N := by linarith
    exact_mod_cast this.le
  have N0 : (0:ℝ) < N := by exact_mod_cast N1
  have tail : M / N < ε / 2 := by
    rw [div_lt_iff₀ N0]
    have : 2 * M / ε < N := by linarith
    rw [div_lt_iff₀ ε0] at this
    linarith
  have head : Tendsto (fun n => ∑ k ∈ box N, waveSq k * modeE (w (φ n) - v) k) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ k ∈ box N, waveSq k * modeE (w (φ n) - v) k) atTop
        (𝓝 (∑ k ∈ box N, (0:ℝ))) := by
      refine tendsto_finset_sum _ fun k _ => ?_
      have : Tendsto (fun n => modeE (w (φ n) - v) k) atTop (𝓝 (∑ i : Fin 3, (0:ℝ))) := by
        unfold modeE
        refine tendsto_finset_sum _ fun i _ => ?_
        have := (((pt k i).sub_const (v k i)).norm).pow 2
        simpa using this
      simpa using this.const_mul (waveSq k)
    simpa using this
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 head (ε/2) (half_pos ε0)
  refine ⟨n0, fun n hn => ?_⟩
  have h1 := hn0 n hn
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gradSq_nn _)]
  have dif : InHs 2 (w (φ n) - v) := OpenObligations.Torus.Fidelity.inHs_sub (h2 _) v2
  have t := grad_tail N1 dif
  have l : lapSq (w (φ n) - v) ≤ M := by
    have := lap_sub_le (h2 (φ n)) v2
    rw [hM]; linarith [hK (φ n)]
  have l' := div_le_div_of_nonneg_right l N0.le
  have := le_abs_self (∑ k ∈ box N, waveSq k * modeE (w (φ n) - v) k)
  linarith

lemma global_of_H2 (hG : GlobalRegularityTorus) (h2 : InHs 2 f) (hd : DivFree f) (hr : IsRealField f)
    (h0 : f 0 = 0) : ∃ V : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T f V := by
  obtain ⟨τ, hτ, hex⟩ := OpenObligations.Torus.Local.K5_local_existence 2 1 (by norm_num) one_pos
  obtain ⟨v, hv⟩ := hex f h2 hd
  have b0 : 0 < τ (hsNorm 2 f) := hτ _
  generalize τ (hsNorm 2 f) = b at hv b0
  have mem : b ∈ Ioc (0:ℝ) b := ⟨b0, le_rfl⟩
  have mem' : b ∈ Icc (0:ℝ) b := ⟨b0.le, le_rfl⟩
  have sm : ∀ r, InHs r (v b) := fun r =>
    OpenObligations.Torus.Smooth.K6_smoothing 2 1 b (by norm_num) one_pos f v hv r b mem
  have dv : DivFree (v b) := OpenObligations.Torus.Tao.divFreePreserved_holds 2 1 b f v hv hd b mem'
  have rv : IsRealField (v b) :=
    OpenObligations.Torus.Tao.realPreserved_holds 2 1 b f v (by norm_num) one_pos hv hr b mem'
  have mv : v b 0 = 0 := by
    funext i
    simp [E37P8.mean_conserved hv mem' i, h0]
  obtain ⟨W, hW⟩ := hG 1 one_pos (v b) sm dv mv rv
  refine ⟨OpenObligations.Torus.Glue.glue b v W, fun T hT => ?_⟩
  have g := OpenObligations.Torus.Glue.mild_glue 2 1 b T (by norm_num) f v W b0.le hT hv (hW T hT)
  exact OpenObligations.Torus.Tao.mild_restrict g (by linarith)

lemma stretch_half (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (h0 : f 0 = 0) :
    stretching f ≤ lapSq f / 2 + 8 * gradSq f ^ 3 / (9 * π ^ 2) := by
  have π0 := Real.pi_pos
  have hH := lapSq_nn f
  have hG0 := gradSq_nn f
  have rhs : 0 ≤ 8 * gradSq f ^ 3 / (9 * π ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG0 3)) (by positivity)
  rcases eq_or_lt_of_le hG0 with hG | hG
  · have hS := E37P18.stretching_le_sqrt_direct' h3 hd hr h0
    rw [← hG, mul_zero, Real.sqrt_zero, zero_mul] at hS
    linarith
  · obtain ⟨hb, hGH⟩ := E37P20.field_any_mean h3 hd hr
    have hG2 : 0 < gradSq f ^ 2 := pow_pos hG 2
    have heH : 0 < E37P20.eng f * lapSq f := lt_of_lt_of_le hG2 hGH
    have he0 : 0 ≤ E37P20.eng f := E37P20.eng_nonneg f
    have hep : 0 < E37P20.eng f := by
      rcases eq_or_lt_of_le he0 with h | h
      · rw [← h, zero_mul] at heH
        exact absurd heH (lt_irrefl _)
      · exact h
    have hsq : (E37P20.eng f * lapSq f - gradSq f ^ 2) ^ 2 ≤ (E37P20.eng f * lapSq f) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hGH) (by linarith) 2
    have h1 : 9 * π ^ 2 * stretching f ^ 4 ≤ gradSq f ^ 3 * lapSq f ^ 3 := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hep 2)
      calc E37P20.eng f ^ 2 * (9 * π ^ 2 * stretching f ^ 4)
          = 9 * π ^ 2 * E37P20.eng f ^ 2 * stretching f ^ 4 := by ring
        _ ≤ gradSq f ^ 3 * lapSq f * (E37P20.eng f * lapSq f - gradSq f ^ 2) ^ 2 := hb
        _ ≤ gradSq f ^ 3 * lapSq f * (E37P20.eng f * lapSq f) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (pow_nonneg hG.le 3) hH)
        _ = E37P20.eng f ^ 2 * (gradSq f ^ 3 * lapSq f ^ 3) := by ring
    rcases le_or_gt (stretching f) (lapSq f / 2) with h | h
    · linarith
    have S0 : 0 < stretching f := lt_of_le_of_lt (by linarith) h
    have H2 : lapSq f ^ 3 ≤ (2 * stretching f) ^ 3 := pow_le_pow_left₀ hH (by linarith) 3
    have h2 : 9 * π ^ 2 * stretching f ≤ 8 * gradSq f ^ 3 := by
      refine le_of_mul_le_mul_right ?_ (pow_pos S0 3)
      calc 9 * π ^ 2 * stretching f * stretching f ^ 3 = 9 * π ^ 2 * stretching f ^ 4 := by ring
        _ ≤ gradSq f ^ 3 * lapSq f ^ 3 := h1
        _ ≤ gradSq f ^ 3 * (2 * stretching f) ^ 3 := mul_le_mul_of_nonneg_left H2 (pow_nonneg hG.le 3)
        _ = 8 * gradSq f ^ 3 * stretching f ^ 3 := by ring
    have h4 : stretching f ≤ 8 * gradSq f ^ 3 / (9 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

lemma good_time (hs : ∀ r, InHs r u₀) (hu : MildSolution 2 1 T u₀ u) (hd : DivFree u₀)
    (hr : IsRealField u₀) (h0 : u₀ 0 = 0) {B τ : ℝ} (B0 : 0 < B) (hB : gradSq u₀ ≤ B) (τ0 : 0 < τ)
    (τ1 : τ ≤ 1) (τT : τ ≤ T) (τB : τ * B ^ 2 ≤ 16 * π ^ 2) :
    ∃ s ∈ Icc (0:ℝ) τ, lapSq (u s) ≤ (B + 16 * (2 * B) ^ 3 / (9 * π ^ 2)) / τ + 1 := by
  have π0 := Real.pi_pos
  set c : ℝ := 16 * (2 * B) ^ 3 / (9 * π ^ 2) with hc
  have c0 : 0 ≤ c := by rw [hc]; positivity
  set K : ℝ := (B + c) / τ + 1 with hK
  by_contra bad
  have bad' : ∀ s ∈ Icc (0:ℝ) τ, K < lapSq (u s) := fun s hs' =>
    lt_of_not_ge fun h => bad ⟨s, hs', h⟩
  have huτ : MildSolution 2 1 τ u₀ u := OpenObligations.Torus.Tao.mild_restrict hu τT
  obtain ⟨iH, iS, bal⟩ := gradient_balance τ0.le one_pos huτ hd hr
  have G2 : ∀ s ∈ Icc (0:ℝ) τ, gradSq (u s) ≤ 2 * B := by
    intro s hs'
    refine E37P23.early_bound hs huτ hd hr τ0.le B0 hB hs' ?_
    exact (mul_le_mul_of_nonneg_right hs'.2 (sq_nonneg _)).trans τB
  have pt : ∀ s ∈ Icc (0:ℝ) τ, 2 * stretching (u s) ≤ lapSq (u s) + c := by
    intro s hs'
    have sT : s ∈ Icc (0:ℝ) T := ⟨hs'.1, hs'.2.trans τT⟩
    obtain ⟨a3, ad, ar⟩ := E37P20.field_facts hs hu hd hr sT
    have m0 : u s 0 = 0 := by
      funext i
      simp [E37P8.mean_conserved hu sT i, h0]
    have h := stretch_half a3 ad ar m0
    have G3 : gradSq (u s) ^ 3 ≤ (2 * B) ^ 3 := pow_le_pow_left₀ (gradSq_nn _) (G2 s hs') 3
    have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left G3 (by norm_num : (0:ℝ) ≤ 8))
      (by positivity : (0:ℝ) ≤ 9 * π ^ 2)
    have e : c = 2 * (8 * (2 * B) ^ 3 / (9 * π ^ 2)) := by rw [hc]; ring
    linarith
  have iS2 : ∫ s in (0:ℝ)..τ, 2 * stretching (u s) ≤ ∫ s in (0:ℝ)..τ, (lapSq (u s) + c) :=
    intervalIntegral.integral_mono_on τ0.le (iS.const_mul 2) (iH.add intervalIntegrable_const) pt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iH intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at iS2
  have lower : ∫ _s in (0:ℝ)..τ, K ≤ ∫ s in (0:ℝ)..τ, lapSq (u s) :=
    intervalIntegral.integral_mono_on τ0.le intervalIntegrable_const iH fun s hs' => (bad' s hs').le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at lower
  have e : τ * K = B + c + τ := by rw [hK, mul_add, mul_one, mul_div_cancel₀ _ τ0.ne']
  have cτ : τ * c ≤ c := mul_le_of_le_one_left c0 τ1
  have gT := gradSq_nn (u τ)
  simp only [mul_one] at bal
  linarith

lemma out_bound {c : ℝ} (h2 : InHs 2 f) (h0 : f 0 = 0) (h : gradSq f ≤ c) :
    hsNorm 1 f ≤ Real.sqrt (2 * c / (4 * π ^ 2)) := by
  unfold hsNorm
  refine Real.sqrt_le_sqrt ((hsNormSq1_le (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h2)
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h2) h0).trans ?_)
  gcongr

lemma cf_nonneg (hν : 0 < ν) (f : Field) : 0 ≤ cf ν f := by
  have π0 := Real.pi_pos
  unfold Jacobs.Geometry.Near.cf
  exact add_nonneg (div_nonneg (lapSq_nn f) (by positivity))
    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity))

lemma cf_cont3 (hU : MildSolution 2 1 T a U) : ContinuousOn (fun r => cf 1 (U r)) (Icc 0 T) := by
  have cG := gradSq_cont hU
  have cH := lapSq_cont hU
  unfold Jacobs.Geometry.Near.cf
  exact (cH.div_const _).add ((continuousOn_const.mul (cG.pow 2)).div_const _)

theorem outputs_bddAbove (hG : GlobalRegularityTorus) (R : ℝ) : BddAbove (E37P8.mzOutputs R) := by
  by_contra hb
  rw [not_bddAbove_iff] at hb
  have π0 := Real.pi_pos
  choose y hy hlt using fun n : ℕ => hb n
  simp only [E37P8.mzOutputs, Set.mem_setOf_eq] at hy
  choose u0 hs hd hr h0 hR T hT0 hT1 u hu hyeq using hy
  set B : ℝ := 4 * π ^ 2 * R ^ 2 + 1 with hBdef
  have B0 : 0 < B := by rw [hBdef]; positivity
  have gB : ∀ n, gradSq (u0 n) ≤ B := by
    intro n
    have h1 := (E37P23.datum_facts (hs n)).1
    have nn : 0 ≤ hsNormSq 1 (u0 n) := OpenObligations.Torus.Fidelity.hsNormSq_nn _ _
    have hR' : Real.sqrt (hsNormSq 1 (u0 n)) ≤ R := hR n
    have h2 : hsNormSq 1 (u0 n) ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR' 2
      rwa [Real.sq_sqrt nn] at this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    rw [hBdef]; linarith
  set τ : ℝ := min 1 (16 * π ^ 2 / B ^ 2) with hτdef
  have τ0 : 0 < τ := lt_min one_pos (by positivity)
  have τ1 : τ ≤ 1 := min_le_left _ _
  have τB : τ * B ^ 2 ≤ 16 * π ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.sqrt (2 * (2 * B) / (4 * π ^ 2)))
  have late : ∀ n, N0 ≤ n → τ < T n := by
    intro n hn
    by_contra hle
    rw [not_lt] at hle
    have g : gradSq (u n (T n)) ≤ 2 * B :=
      E37P23.early_bound (hs n) (hu n) (hd n) (hr n) (hT0 n).le B0 (gB n) ⟨(hT0 n).le, le_rfl⟩
        ((mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans τB)
    have m0 : u n (T n) 0 = 0 := by
      funext i
      simp [E37P8.mean_conserved (hu n) ⟨(hT0 n).le, le_rfl⟩ i, h0]
    have o := out_bound ((hu n).inHs _ ⟨(hT0 n).le, le_rfl⟩) m0 g
    have n1 : (N0:ℝ) ≤ n := by exact_mod_cast hn
    have big := hlt n
    rw [hyeq n] at big
    linarith
  have gt : ∀ m : ℕ, ∃ s ∈ Icc (0:ℝ) τ,
      lapSq (u (m + N0) s) ≤ (B + 16 * (2 * B) ^ 3 / (9 * π ^ 2)) / τ + 1 := fun m =>
    good_time (hs _) (hu _) (hd _) (hr _) (h0 _) B0 (gB _) τ0 τ1
      (late _ (Nat.le_add_left _ _)).le τB
  choose s hsI hsK using gt
  have sT : ∀ m, s m ∈ Icc (0:ℝ) (T (m + N0)) := fun m =>
    ⟨(hsI m).1, (hsI m).2.trans (late _ (Nat.le_add_left _ _)).le⟩
  have facts : ∀ m, InHs 3 (u (m + N0) (s m)) ∧ DivFree (u (m + N0) (s m)) ∧ IsRealField (u (m + N0) (s m)) :=
    fun m => E37P20.field_facts (hs _) (hu _) (hd _) (hr _) (sT m)
  have smooth : ∀ m r, InHs r (u (m + N0) (s m)) := by
    intro m r
    rcases eq_or_lt_of_le (sT m).1 with h | h
    · rw [← h, (hu (m + N0)).initial]; exact hs _ r
    · exact OpenObligations.Torus.Smooth.K6_smoothing 2 1 (T (m + N0)) (by norm_num) one_pos _ _ (hu _) r (s m)
        ⟨h, (sT m).2⟩
  have mz : ∀ m, u (m + N0) (s m) 0 = 0 := by
    intro m
    funext i
    simp [E37P8.mean_conserved (hu _) (sT m) i, h0]
  obtain ⟨v, φ, hφ, v2, vd, vr, v0, conv⟩ := compact_h2 (fun m => u (m + N0) (s m)) _
    (fun m => smooth m 2) (fun m => (facts m).2.1) (fun m => (facts m).2.2) mz hsK
  obtain ⟨V, hV⟩ := global_of_H2 hG v2 vd vr v0
  have h3 := hV 3 (by norm_num)
  have cV : ContinuousOn (fun r => cf 1 (V r)) (Icc 0 3) :=
    cf_cont3 h3
  have iV : IntervalIntegrable (fun r => cf 1 (V r)) volume 0 3 := cV.intervalIntegrable_of_Icc (by norm_num)
  set κ : ℝ := ∫ r in (0:ℝ)..3, cf 1 (V r) with hκdef
  obtain ⟨Bv, hBv⟩ : ∃ Bv, ∀ r ∈ Icc (0:ℝ) 3, gradSq (V r) ≤ Bv := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).bddAbove_image (gradSq_cont h3)
    exact ⟨M, fun r hr' => hM ⟨r, hr', rfl⟩⟩
  have ε0 : 0 < π ^ 2 * Real.exp (-κ) := mul_pos (pow_pos π0 2) (Real.exp_pos _)
  have eε : π ^ 2 * Real.exp (-κ) * Real.exp κ = π ^ 2 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  generalize π ^ 2 * Real.exp (-κ) = ε at ε0 eε
  obtain ⟨δ, δ0, hδ⟩ := h3.continuous 0 (left_mem_Icc.2 (by norm_num)) (ε / (16 * π ^ 2))
    (div_pos ε0 (by positivity))
  obtain ⟨σ, σ0, σ1, σδ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ < δ :=
    ⟨min (δ / 2) 1, lt_min (half_pos δ0) one_pos, min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self δ0)⟩
  have σ3 : σ ∈ Icc (0:ℝ) 3 := ⟨σ0.le, σ1.trans (by norm_num)⟩
  have close : hsNormSq 2 (V σ - V 0) < ε / (16 * π ^ 2) :=
    hδ σ σ3 (by rw [sub_zero, abs_of_pos σ0]; exact σδ)
  rw [h3.initial] at close
  have aV : InHs 2 (V σ) := h3.inHs σ σ3
  have da : Data (V σ) :=
    ⟨fun r => OpenObligations.Torus.Smooth.K6_smoothing 2 1 3 (by norm_num) one_pos _ _ h3 r σ ⟨σ0, σ3.2⟩,
      OpenObligations.Torus.Tao.divFreePreserved_holds 2 1 3 _ _ h3 vd σ σ3,
      OpenObligations.Torus.Tao.realPreserved_holds 2 1 3 _ _ (by norm_num) one_pos h3 vr σ σ3,
      by funext i; simp [E37P8.mean_conserved h3 σ3 i, v0]⟩
  have near1 : gradSq (v - V σ) < ε / 4 := by
    rw [grad_sub_comm]
    have h := grad_le_hs2 (OpenObligations.Torus.Fidelity.inHs_sub aV v2)
    have e2 : 4 * π ^ 2 * (ε / (16 * π ^ 2)) = ε / 4 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
    rw [← e2]
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_left close (by positivity))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (Real.sqrt (2 * (2 * Bv + 2 * π ^ 2) / (4 * π ^ 2)))
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.1 conv (ε / 4) (by linarith)
  obtain ⟨m, m1, m2⟩ : ∃ m, n1 ≤ m ∧ N2 ≤ m := ⟨max n1 N2, le_max_left _ _, le_max_right _ _⟩
  have near2 : gradSq (u (φ m + N0) (s (φ m)) - v) < ε / 4 := by
    have := hn1 m m1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gradSq_nn _)] at this
    exact this
  have wH : InHs 2 (u (φ m + N0) (s (φ m))) := smooth _ 2
  have small : gradSq (u (φ m + N0) (s (φ m)) - V σ) * Real.exp κ < π ^ 2 * (1:ℝ) ^ 2 := by
    have t := grad_split (OpenObligations.Torus.Fidelity.inHs_sub wH aV)
      (OpenObligations.Torus.Fidelity.inHs_sub wH v2)
    rw [sub_sub_sub_cancel_left] at t
    have lt : gradSq (u (φ m + N0) (s (φ m)) - V σ) < ε := by linarith
    rw [one_pow, mul_one, ← eε]
    exact mul_lt_mul_of_pos_right lt (Real.exp_pos _)
  have Dw : Data (u (φ m + N0) (s (φ m))) := ⟨smooth _, (facts _).2.1, (facts _).2.2, mz _⟩
  have smT := sT (φ m)
  have N2n : N2 ≤ φ m + N0 := by
    have : m ≤ φ m := hφ.id_le m
    omega
  generalize hn : φ m + N0 = n at near2 wH small Dw smT N2n
  generalize s (φ m) = s0 at near2 wH small Dw smT
  obtain ⟨L, hL⟩ : ∃ L, L = T n - s0 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sub_nonneg.2 smT.2
  have L1 : L ≤ 1 := by rw [hL]; linarith [smT.1, hT1 n]
  have hu' : MildSolution 2 1 L (u n s0) (fun r => u n (s0 + r)) := by
    rw [hL]
    exact OpenObligations.Torus.Restart.mild_restart 2 1 (T n) (by norm_num) _ _ (hu n) _ smT
  have hU' : MildSolution 2 1 L (V σ) (fun r => V (σ + r)) :=
    OpenObligations.Torus.Tao.mild_restrict
      (OpenObligations.Torus.Restart.mild_restart 2 1 3 (by norm_num) _ _ h3 σ σ3) (by linarith)
  have hκ' : ∀ r ∈ Icc (0:ℝ) L, ∫ x in (0:ℝ)..r, cf 1 (V (σ + x)) ≤ κ := by
    intro r hr'
    have e := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := r) (fun x => cf 1 (V x)) σ
    simp only [add_zero] at e
    rw [e, hκdef]
    exact intervalIntegral.integral_mono_interval σ0.le (by linarith [hr'.1]) (by linarith [hr'.2])
      (Eventually.of_forall fun x => cf_nonneg one_pos _) iV
  have diff := near_bound_int one_pos Dw da hu' hU' hκ' small (t := L) ⟨L0, le_rfl⟩
  have eL : s0 + L = T n := by rw [hL]; ring
  simp only [eL] at diff
  have TL : InHs 2 (u n (T n)) := (hu n).inHs _ ⟨(hT0 n).le, le_rfl⟩
  have UL : InHs 2 (V (σ + L)) := hU'.inHs L ⟨L0, le_rfl⟩
  have t := grad_split TL UL
  have bv : gradSq (V (σ + L)) ≤ Bv := hBv _ ⟨by linarith, by linarith⟩
  have g : gradSq (u n (T n)) ≤ 2 * Bv + 2 * π ^ 2 := by
    rw [one_pow, mul_one] at diff
    linarith
  have mzT : u n (T n) 0 = 0 := by
    funext i
    simp [E37P8.mean_conserved (hu n) ⟨(hT0 n).le, le_rfl⟩ i, h0]
  have o := out_bound TL mzT g
  have big := hlt n
  rw [hyeq n] at big
  have : (N2:ℝ) ≤ n := by exact_mod_cast N2n
  linarith

theorem meanZeroShortBound_of_global (hG : GlobalRegularityTorus) : E37P8.MeanZeroShortBound :=
  E37P8.meanZero_iff_bddAbove.2 (outputs_bddAbove hG)

theorem shortBound_of_global (hG : GlobalRegularityTorus) : OpenObligations.Torus.Tao.ShortBound :=
  E37P8.shortBound_iff_meanZero.2 (meanZeroShortBound_of_global hG)

theorem shortBound_iff_globalRegularity :
    OpenObligations.Torus.Tao.ShortBound ↔ GlobalRegularityTorus :=
  ⟨OpenObligations.Torus.Tao.core_global_of_shortBound, shortBound_of_global⟩

theorem shortBound_iff_periodicGradientControl :
    OpenObligations.Torus.Tao.ShortBound ↔ Jacobs.Geometry.Continuation.PeriodicGradientControl :=
  shortBound_iff_globalRegularity.trans Jacobs.Geometry.Continuation.periodicGradientControl_iff.symm

theorem windowBoundLog_iff_globalRegularity : ReviewP23.WindowBoundLog ↔ GlobalRegularityTorus :=
  ReviewP23.shortBound_iff_window_log.symm.trans shortBound_iff_globalRegularity

lemma near_any (hν : 0 < ν) (D : Data u₀) (Da : Data a) (hU : MildSolution 2 ν T a U) {κ B : ℝ}
    (hκ : ∀ s ∈ Icc (0:ℝ) T, ∫ r in (0:ℝ)..s, cf ν (U r) ≤ κ) (hB : ∀ s ∈ Icc (0:ℝ) T, gradSq (U s) ≤ B)
    (small : gradSq (u₀ - a) * Real.exp κ < π ^ 2 * ν ^ 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hu : MildSolution 2 ν t u₀ u) : gradSq (u t) ≤ 2 * B + 2 * (π ^ 2 * ν ^ 2) := by
  have v := near_bound_int hν D Da hu (OpenObligations.Torus.Tao.mild_restrict hU ht.2)
    (fun s hs => hκ s ⟨hs.1, hs.2.trans ht.2⟩) small (t := t) ⟨ht.1, le_rfl⟩
  have h := grad_split (hu.inHs t ⟨ht.1, le_rfl⟩) (hU.inHs t ht)
  have b := hB t ht
  linarith

theorem near_finite (hν : 0 < ν) (D : Data u₀) (Da : Data a) (hT : 0 ≤ T)
    (hU : MildSolution 2 ν T a U) {κ B : ℝ}
    (hκ : ∀ s ∈ Icc (0:ℝ) T, ∫ r in (0:ℝ)..s, cf ν (U r) ≤ κ) (hB : ∀ s ∈ Icc (0:ℝ) T, gradSq (U s) ≤ B)
    (small : gradSq (u₀ - a) * Real.exp κ < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, MildSolution 2 ν T u₀ u ∧
      ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ 2 * B + 2 * (π ^ 2 * ν ^ 2) := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν
    u₀ (D.smooth 2) D.div
  have sol : MildSolution 2 ν T u₀ u := by
    by_cases htop : Tstar = ⊤
    · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
    by_cases hlt : ENNReal.ofReal T < Tstar
    · exact hmax.mild T hT hlt
    exfalso
    refine Jacobs.Geometry.Continuation.grad_unbounded hν D.smooth D.div D.real hmax htop
      (2 * B + 2 * (π ^ 2 * ν ^ 2)) fun t t0 tlt => ?_
    have tS : ENNReal.ofReal t < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tlt
    have tT : t ≤ T := by
      rw [not_lt] at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg t0).1 (tS.trans_le hlt)).le
    exact near_any hν D Da hU hκ hB small ⟨t0, tT⟩ (hmax.mild t t0 tS)
  exact ⟨u, sol, fun t ht =>
    near_any hν D Da hU hκ hB small ht (OpenObligations.Torus.Tao.mild_restrict sol ht.2)⟩

def ReferenceProperty : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Field, Data u₀ → ∀ T : ℝ, 0 ≤ T →
    ∃ (a : Field) (U : ℝ → Field) (κ : ℝ), Data a ∧ MildSolution 2 ν T a U ∧
      (∀ s ∈ Icc (0:ℝ) T, ∫ r in (0:ℝ)..s, cf ν (U r) ≤ κ) ∧
      gradSq (u₀ - a) * Real.exp κ < π ^ 2 * ν ^ 2

theorem referenceProperty_iff : ReferenceProperty ↔ GlobalRegularityTorus := by
  constructor
  · intro h
    refine Jacobs.Geometry.Continuation.periodicGradientControl_iff.1 fun ν hν u₀ hs hd h0 hr T hT => ?_
    have D : Data u₀ := ⟨hs, hd, hr, h0⟩
    obtain ⟨a, U, κ, Da, hU, hκ, small⟩ := h ν hν u₀ D T hT
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image (gradSq_cont hU)
    exact ⟨2 * M + 2 * (π ^ 2 * ν ^ 2), fun t ht u hu =>
      near_any hν D Da hU hκ (fun s hs' => hM ⟨s, hs', rfl⟩) small ht hu⟩
  · intro hG ν hν u₀ D T hT
    obtain ⟨U, hU⟩ := hG ν hν u₀ D.smooth D.div D.mean D.real
    have c : ContinuousOn (fun r => cf ν (U r)) (Icc 0 T) := Jacobs.Geometry.Near.cf_cont hν (hU T hT) D
    refine ⟨u₀, U, ∫ r in (0:ℝ)..T, cf ν (U r), D, hU T hT, fun s hs => ?_, ?_⟩
    · exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun x => cf_nonneg hν _) (c.intervalIntegrable_of_Icc hT)
    · have z : gradSq (u₀ - u₀) = 0 := by simp [gradSq, modeE]
      rw [z, zero_mul]
      have := Real.pi_pos
      positivity

end Jacobs.Geometry.Converse
