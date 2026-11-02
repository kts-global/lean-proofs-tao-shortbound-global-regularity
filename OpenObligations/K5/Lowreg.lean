import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K2.K2a
import OpenObligations.K5.K5aClosed
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC

/-!
# Low-regularity product estimate (S501, Stream A; toward the subcritical bootstrap).

For `0 ≤ σ < 1/4`: `‖nonlin2 f g‖²_{H^σ} ≤ C ‖f‖²_{H¹} ‖g‖²_{H²}`, i.e. `(f·∇)g ∈ H^σ` for `f ∈ H¹`, `g ∈ H²` (in 3D `1 + 1 - 3/2 = 1/2 > σ`).
Fourier-side proof, no Sobolev library: Peetre `⟨k⟩^σ ≤ 2^(σ/2) ⟨j⟩^σ ⟨m⟩^σ`; `|(Σ f_j m_i) g_m| ≤ A_j ⟨m⟩ |g_m|` (NC.norm_dot_le); the weighted pieces `⟨j⟩^(σ-1) At_j` and `⟨m⟩^(σ-1) Bt_m` with `At = ⟨j⟩ A_j ∈ ℓ²`, `Bt = ⟨m⟩² |g_m| ∈ ℓ²`;
Cauchy-Schwarz in `j` against the kernel `Σ_j ⟨j⟩^(2σ-2) ⟨k-j⟩^(2σ-2) ≤ K0(2-2σ)` (`2ab ≤ a²+b²` and reindexing), then Fubini for the convolution of two summable sequences.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.K5.Closed (weight_nn modeSq_nn)

namespace OpenObligations.Torus.Lowreg

lemma wmul (r s : ℝ) (m : Mode) : weight r m * weight s m = weight (r + s) m := by
  unfold weight
  rw [← Real.rpow_add (by linarith [modeSq_nn m])]
  congr 1; ring

lemma wsq (r : ℝ) (m : Mode) : weight r m ^ 2 = (1 + modeSq m) ^ r := by
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [modeSq_nn m])]
  congr 1; push_cast; ring

lemma modeSq_add_le (j m : Mode) : modeSq (j + m) ≤ 2 * modeSq j + 2 * modeSq m := by
  unfold modeSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  nlinarith [sq_nonneg (((j i : ℤ) : ℝ) - ((m i : ℤ) : ℝ))]

lemma peetre (σ : ℝ) (hσ : 0 ≤ σ) (j m : Mode) :
    weight σ (j + m) ≤ 2 ^ (σ / 2) * (weight σ j * weight σ m) := by
  have hx := modeSq_nn j
  have hy := modeSq_nn m
  have h1 : 1 + modeSq (j + m) ≤ 2 * ((1 + modeSq j) * (1 + modeSq m)) := by
    have := modeSq_add_le j m
    nlinarith [mul_nonneg hx hy]
  unfold weight
  calc (1 + modeSq (j + m)) ^ (σ / 2) ≤ (2 * ((1 + modeSq j) * (1 + modeSq m))) ^ (σ / 2) :=
        Real.rpow_le_rpow (by linarith [modeSq_nn (j + m)]) h1 (by linarith)
    _ = 2 ^ (σ / 2) * ((1 + modeSq j) ^ (σ / 2) * (1 + modeSq m) ^ (σ / 2)) := by
        rw [Real.mul_rpow (by norm_num) (mul_nonneg (by linarith) (by linarith)),
          Real.mul_rpow (by linarith) (by linarith)]

lemma cs_tsum (u v : Mode → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hu2 : Summable fun j => u j ^ 2) (hv2 : Summable fun j => v j ^ 2) :
    Summable (fun j => u j * v j) ∧ (∑' j, u j * v j) ^ 2 ≤ (∑' j, u j ^ 2) * ∑' j, v j ^ 2 := by
  have hs : Summable fun j => u j * v j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hu j) (hv j))
      (fun j => by nlinarith [sq_nonneg (u j - v j)]) ((hu2.add hv2).mul_left (1 / 2))
  refine ⟨hs, ?_⟩
  have hU : 0 ≤ ∑' j, u j ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ ∑' j, v j ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hfin : ∀ F : Finset Mode, ∑ j ∈ F, u j * v j ≤ Real.sqrt ((∑' j, u j ^ 2) * ∑' j, v j ^ 2) := by
    intro F
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt F u v
    have hFu : ∑ j ∈ F, u j ^ 2 ≤ ∑' j, u j ^ 2 := hu2.sum_le_tsum F (fun j _ => sq_nonneg _)
    have hFv : ∑ j ∈ F, v j ^ 2 ≤ ∑' j, v j ^ 2 := hv2.sum_le_tsum F (fun j _ => sq_nonneg _)
    refine h1.trans ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul hFu hFv (Finset.sum_nonneg fun j _ => sq_nonneg _) hU)
  have hle := hs.tsum_le_of_sum_le hfin
  have h0 : 0 ≤ ∑' j, u j * v j := tsum_nonneg fun j => mul_nonneg (hu j) (hv j)
  calc (∑' j, u j * v j) ^ 2 ≤ (Real.sqrt ((∑' j, u j ^ 2) * ∑' j, v j ^ 2)) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = _ := Real.sq_sqrt (mul_nonneg hU hV)

lemma sub_summable_sq {f : Mode → ℝ} (hf2 : Summable fun j => f j ^ 2) (k : Mode) :
    Summable fun j => f (k - j) ^ 2 := by
  exact (Equiv.subLeft k).summable_iff.2 hf2

lemma sub_tsum_sq (f : Mode → ℝ) (k : Mode) : ∑' j, f (k - j) ^ 2 = ∑' j, f j ^ 2 := by
  exact (Equiv.subLeft k).tsum_eq (fun j => f j ^ 2)

lemma kern_conv (f : Mode → ℝ) (hf : ∀ j, 0 ≤ f j) (hf2 : Summable fun j => f j ^ 2) (k : Mode) :
    Summable (fun j => f j * f (k - j)) ∧ ∑' j, f j * f (k - j) ≤ ∑' j, f j ^ 2 := by
  have h2 := sub_summable_sq hf2 k
  have hs : Summable fun j => f j * f (k - j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hf j) (hf (k - j)))
      (fun j => by nlinarith [sq_nonneg (f j - f (k - j))]) ((hf2.add h2).mul_left (1 / 2))
  refine ⟨hs, ?_⟩
  calc ∑' j, f j * f (k - j) ≤ ∑' j, (1 / 2) * (f j ^ 2 + f (k - j) ^ 2) :=
        hs.tsum_le_tsum (fun j => by nlinarith [sq_nonneg (f j - f (k - j))]) ((hf2.add h2).mul_left (1 / 2))
    _ = ∑' j, f j ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_add hf2 h2, sub_tsum_sq]; ring

/-- Fubini for the convolution of two summable nonnegative sequences. -/
lemma conv_sq_sum (a b : Mode → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (ha1 : Summable a) (hb1 : Summable b) :
    (∀ k, Summable fun j => a j * b (k - j)) ∧ Summable (fun k => ∑' j, a j * b (k - j)) ∧
      ∑' k, ∑' j, a j * b (k - j) ≤ (∑' j, a j) * ∑' j, b j := by
  have hB : 0 ≤ ∑' j, b j := tsum_nonneg hb
  have hA : 0 ≤ ∑' j, a j := tsum_nonneg ha
  have hin : ∀ k, Summable fun j => a j * b (k - j) := fun k =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (hb _))
      (fun j => mul_le_mul_of_nonneg_left (hb1.le_tsum (k - j) (fun i _ => hb i)) (ha j)) (ha1.mul_right (∑' j, b j))
  have hfin : ∀ F : Finset Mode, ∑ k ∈ F, ∑' j, a j * b (k - j) ≤ (∑' j, a j) * ∑' j, b j := by
    intro F
    have hsw : ∑ k ∈ F, ∑' j, a j * b (k - j) = ∑' j, ∑ k ∈ F, a j * b (k - j) :=
      (Summable.tsum_finsetSum (fun k _ => hin k)).symm
    rw [hsw]
    have hsumF : Summable fun j => ∑ k ∈ F, a j * b (k - j) := summable_sum fun k _ => hin k
    calc ∑' j, ∑ k ∈ F, a j * b (k - j) ≤ ∑' j, a j * ∑' j', b j' := by
          refine hsumF.tsum_le_tsum (fun j => ?_) (ha1.mul_right _)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (ha j)
          have himg : ∑ k ∈ F, b (k - j) = ∑ m ∈ F.image (fun k => k - j), b m :=
            (Finset.sum_image (fun x _ y _ h => sub_left_injective h)).symm
          rw [himg]
          exact hb1.sum_le_tsum _ (fun i _ => hb i)
      _ = (∑' j, a j) * ∑' j, b j := tsum_mul_right
  have hs : Summable fun k => ∑' j, a j * b (k - j) :=
    summable_of_sum_le (fun k => tsum_nonneg fun j => mul_nonneg (ha j) (hb _)) hfin
  exact ⟨hin, hs, hs.tsum_le_of_sum_le hfin⟩

noncomputable def uK (σ : ℝ) (k j : Mode) : ℝ := weight (σ - 1) j * weight (σ - 1) (k - j)
noncomputable def vK (f g : Field) (α : Fin 3) (k j : Mode) : ℝ := NC.At 1 f j * NC.Bt 2 g α (k - j)

lemma pointwise_lowreg (σ : ℝ) (hσ : 0 ≤ σ) (f g : Field) (α : Fin 3) (k j : Mode) :
    weight σ k * ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ ≤ 2 ^ (σ / 2) * (uK σ k j * vK f g α k j) := by
  have hn : ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ ≤ (Acomp f j * weight 1 (k - j)) * ‖g (k - j) α‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (NC.norm_dot_le f j (k - j)) (norm_nonneg _)
  have hk : j + (k - j) = k := by abel
  have hp := peetre σ hσ j (k - j)
  rw [hk] at hp
  have e1 : weight σ j = weight (σ - 1) j * weight 1 j := by rw [wmul]; congr 1; ring
  have e2 : weight σ (k - j) * weight 1 (k - j) = weight (σ - 1) (k - j) * weight 2 (k - j) := by
    rw [wmul, wmul]; congr 1; ring
  have h0 : 0 ≤ (Acomp f j * weight 1 (k - j)) * ‖g (k - j) α‖ :=
    mul_nonneg (mul_nonneg (Fidelity.Acomp_nn f j) (weight_nn 1 _)) (norm_nonneg _)
  calc weight σ k * ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖
      ≤ (2 ^ (σ / 2) * (weight σ j * weight σ (k - j))) * ((Acomp f j * weight 1 (k - j)) * ‖g (k - j) α‖) :=
        mul_le_mul hp hn (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (weight_nn _ _) (weight_nn _ _)))
    _ = 2 ^ (σ / 2) * ((weight σ j * Acomp f j) * ((weight σ (k - j) * weight 1 (k - j)) * ‖g (k - j) α‖)) := by ring
    _ = 2 ^ (σ / 2) * (uK σ k j * vK f g α k j) := by
        rw [e1, e2]
        simp only [uK, vK, NC.At, NC.Bt]
        ring

theorem component_lowreg (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ < 1 / 4) (f g : Field) (hf : InHs 1 f) (hg : InHs 2 g)
    (α : Fin 3) :
    Summable (fun k => (weight σ k * ‖Nform k α f g‖) ^ 2) ∧
      ∑' k, (weight σ k * ‖Nform k α f g‖) ^ 2 ≤
        (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ((3 * hsNormSq 1 f) * hsNormSq 2 g)) := by
  obtain ⟨hA2, hA3⟩ := NC.At_bound 1 f hf
  obtain ⟨hB2, hB3⟩ := NC.Bt_bound 2 g hg α
  have hK : Summable fun j : Mode => (1 + modeSq j) ^ (-(2 - 2 * σ)) :=
    K2.summable_weight_inv (2 - 2 * σ) (by linarith)
  have hC0p : 0 < (2 : ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  let fk : Mode → ℝ := fun j => weight (σ - 1) j ^ 2
  have hfk0 : ∀ j, 0 ≤ fk j := fun j => sq_nonneg _
  have hfk2 : ∀ j, fk j ^ 2 = (1 + modeSq j) ^ (-(2 - 2 * σ)) := by
    intro j
    show (weight (σ - 1) j ^ 2) ^ 2 = _
    rw [wsq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [modeSq_nn j])]
    congr 1; push_cast; ring
  have hfk2s : Summable fun j => fk j ^ 2 := hK.congr (fun j => (hfk2 j).symm)
  have hfktsum : ∑' j, fk j ^ 2 = NC.K0 (2 - 2 * σ) := by
    unfold NC.K0; exact tsum_congr hfk2
  have hAB := conv_sq_sum (fun j => NC.At 1 f j ^ 2) (fun m => NC.Bt 2 g α m ^ 2)
    (fun j => sq_nonneg _) (fun m => sq_nonneg _) hA2 hB2
  have hkey : ∀ k : Mode, (weight σ k * ‖Nform k α f g‖) ^ 2 ≤
      (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ∑' j, NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2) := by
    intro k
    have hu0 : ∀ j, 0 ≤ uK σ k j := fun j => mul_nonneg (weight_nn _ _) (weight_nn _ _)
    have hv0 : ∀ j, 0 ≤ vK f g α k j := fun j => mul_nonneg (NC.At_nn 1 f j) (NC.Bt_nn 2 g α _)
    have hu2e : ∀ j, uK σ k j ^ 2 = fk j * fk (k - j) := by
      intro j; simp only [uK, fk]; ring
    have hv2e : ∀ j, vK f g α k j ^ 2 = NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2 := by
      intro j; simp only [vK]; ring
    obtain ⟨hkc1, hkc2⟩ := kern_conv fk hfk0 hfk2s k
    have hu2 : Summable fun j => uK σ k j ^ 2 := hkc1.congr (fun j => (hu2e j).symm)
    have hv2 : Summable fun j => vK f g α k j ^ 2 := (hAB.1 k).congr (fun j => (hv2e j).symm)
    obtain ⟨hs, hcs⟩ := cs_tsum (uK σ k) (vK f g α k) hu0 hv0 hu2 hv2
    have hSu : ∑' j, uK σ k j ^ 2 ≤ NC.K0 (2 - 2 * σ) := by
      rw [tsum_congr hu2e, ← hfktsum]; exact hkc2
    have hSv : ∑' j, vK f g α k j ^ 2 = ∑' j, NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2 := tsum_congr hv2e
    have hwk := NC.weight_pos σ k
    have hnorm : Summable fun j => ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ := by
      refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
        ((hs.mul_left (2 ^ (σ / 2))).div_const (weight σ k))
      rw [le_div_iff₀ hwk, mul_comm]
      exact pointwise_lowreg σ hσ0 f g α k j
    have hN : ‖Nform k α f g‖ ≤ ∑' j, ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ := by
      unfold Nform; exact norm_tsum_le_tsum_norm hnorm
    have h1 : weight σ k * ‖Nform k α f g‖ ≤ 2 ^ (σ / 2) * ∑' j, uK σ k j * vK f g α k j := by
      calc weight σ k * ‖Nform k α f g‖ ≤ weight σ k * ∑' j, ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ :=
            mul_le_mul_of_nonneg_left hN hwk.le
        _ = ∑' j, weight σ k * ‖(∑ i, f j i * ((k - j) i : ℂ)) * g (k - j) α‖ := by rw [tsum_mul_left]
        _ ≤ ∑' j, 2 ^ (σ / 2) * (uK σ k j * vK f g α k j) :=
            (hnorm.mul_left _).tsum_le_tsum (fun j => pointwise_lowreg σ hσ0 f g α k j) (hs.mul_left _)
        _ = 2 ^ (σ / 2) * ∑' j, uK σ k j * vK f g α k j := by rw [tsum_mul_left]
    have hS0 : 0 ≤ ∑' j, uK σ k j * vK f g α k j := tsum_nonneg fun j => mul_nonneg (hu0 j) (hv0 j)
    have hSv0 : 0 ≤ ∑' j, vK f g α k j ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    calc (weight σ k * ‖Nform k α f g‖) ^ 2 ≤ (2 ^ (σ / 2) * ∑' j, uK σ k j * vK f g α k j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hwk.le (norm_nonneg _)) h1 2
      _ = (2 ^ (σ / 2)) ^ 2 * (∑' j, uK σ k j * vK f g α k j) ^ 2 := by ring
      _ ≤ (2 ^ (σ / 2)) ^ 2 * ((∑' j, uK σ k j ^ 2) * ∑' j, vK f g α k j ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ∑' j, vK f g α k j ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSu hSv0) (sq_nonneg _)
      _ = (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ∑' j, NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2) := by rw [hSv]
  have hsumm : Summable fun k => (weight σ k * ‖Nform k α f g‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hkey (hAB.2.1.mul_left (NC.K0 (2 - 2 * σ)) |>.mul_left _)
  refine ⟨hsumm, ?_⟩
  have hK0 := NC.K0_nn (2 - 2 * σ)
  calc ∑' k, (weight σ k * ‖Nform k α f g‖) ^ 2
      ≤ ∑' k, (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ∑' j, NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2) :=
        hsumm.tsum_le_tsum hkey (hAB.2.1.mul_left (NC.K0 (2 - 2 * σ)) |>.mul_left _)
    _ = (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ∑' k, ∑' j, NC.At 1 f j ^ 2 * NC.Bt 2 g α (k - j) ^ 2) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ ≤ (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ((∑' j, NC.At 1 f j ^ 2) * ∑' m, NC.Bt 2 g α m ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB.2.2 hK0) (sq_nonneg _)
    _ ≤ (2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ((3 * hsNormSq 1 f) * hsNormSq 2 g)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (sq_nonneg _)
        exact mul_le_mul hA3 hB3 (tsum_nonneg fun _ => sq_nonneg _) (by have := hsNormSq_nn 1 f; positivity)

theorem lowreg_product (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Field, InHs 1 f → InHs 2 g →
      InHs σ (NC.nonlin2 f g) ∧ hsNormSq σ (NC.nonlin2 f g) ≤ C * hsNormSq 1 f * hsNormSq 2 g := by
  have hK0 := NC.K0_nn (2 - 2 * σ)
  have hC0 : 0 < ((2 : ℝ) ^ (σ / 2)) ^ 2 := by positivity
  refine ⟨9 * (2 * π) ^ 2 * ((2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) + 1)), by positivity, fun f g hf hg => ?_⟩
  have hn : ∀ k α, ‖NC.nonlin2 f g k α‖ = 2 * π * ‖Nform k α f g‖ := by
    intro k α
    show ‖(2 * (π : ℂ) * Complex.I) * Nform k α f g‖ = _
    rw [norm_mul]
    congr 1
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have hcomp : ∀ α : Fin 3, Summable (fun k => weight σ k ^ 2 * ‖NC.nonlin2 f g k α‖ ^ 2) ∧
      ∑' k, weight σ k ^ 2 * ‖NC.nonlin2 f g k α‖ ^ 2 ≤
        (2 * π) ^ 2 * ((2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ((3 * hsNormSq 1 f) * hsNormSq 2 g))) := by
    intro α
    obtain ⟨hs, hb⟩ := component_lowreg σ hσ0 hσ f g hf hg α
    have e : ∀ k, weight σ k ^ 2 * ‖NC.nonlin2 f g k α‖ ^ 2 = (2 * π) ^ 2 * (weight σ k * ‖Nform k α f g‖) ^ 2 := by
      intro k; rw [hn]; ring
    refine ⟨(hs.mul_left ((2 * π) ^ 2)).congr (fun k => (e k).symm), ?_⟩
    rw [tsum_congr e, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  refine ⟨fun α => (hcomp α).1, ?_⟩
  have h1 := hsNormSq_nn 1 f
  have h2 := hsNormSq_nn 2 g
  calc hsNormSq σ (NC.nonlin2 f g) = ∑ α : Fin 3, ∑' k, weight σ k ^ 2 * ‖NC.nonlin2 f g k α‖ ^ 2 := rfl
    _ ≤ ∑ α : Fin 3, (2 * π) ^ 2 * ((2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) * ((3 * hsNormSq 1 f) * hsNormSq 2 g))) :=
        Finset.sum_le_sum fun α _ => (hcomp α).2
    _ = 9 * (2 * π) ^ 2 * ((2 ^ (σ / 2)) ^ 2 * NC.K0 (2 - 2 * σ)) * (hsNormSq 1 f * hsNormSq 2 g) := by
        simp [Finset.sum_const]; ring
    _ ≤ 9 * (2 * π) ^ 2 * ((2 ^ (σ / 2)) ^ 2 * (NC.K0 (2 - 2 * σ) + 1)) * hsNormSq 1 f * hsNormSq 2 g := by
        have hP : 0 ≤ 9 * (2 * π) ^ 2 * (hsNormSq 1 f * hsNormSq 2 g) := by positivity
        nlinarith [mul_nonneg hP hC0.le]

#print axioms component_lowreg
#print axioms lowreg_product

end OpenObligations.Torus.Lowreg
