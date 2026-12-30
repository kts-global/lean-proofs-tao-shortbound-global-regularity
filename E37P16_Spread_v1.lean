import Mathlib
import E37P15_Young_v2
import E37P16_Centred_v1

namespace E37P16

theorem spread_cs {ι : Type*} {m n t w : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hn0 : ∀ i, 0 ≤ n i)
    (ht : ∀ i, t i ^ 2 ≤ n i * m i)
    (hn : Summable n) (hm : Summable m) (hlm : Summable (fun i => m i * w i))
    (hllm : Summable (fun i => m i * w i ^ 2))
    (htt : Summable t) (hlt : Summable (fun i => w i * t i)) (hz : ∑' i, t i = 0) (c : ℝ) :
    (∑' i, w i * t i) ^ 2 ≤
      (∑' i, n i) * ((∑' i, m i * w i ^ 2) - 2 * c * (∑' i, m i * w i) + c ^ 2 * ∑' i, m i) := by

  have hct : Summable (fun i => c * t i) := htt.mul_left c
  have hdiff : Summable (fun i => (w i - c) * t i) := by
    have := hlt.sub hct
    refine this.congr fun i => ?_
    ring
  have hS : ∑' i, w i * t i = ∑' i, (w i - c) * t i := by
    have e1 : ∑' i, (w i - c) * t i = ∑' i, (w i * t i - c * t i) := tsum_congr fun i => by ring
    rw [e1, hlt.tsum_sub hct, tsum_mul_left, hz]
    ring

  have hv2 : Summable (fun i => m i * (w i - c) ^ 2) := by
    have h1 : Summable (fun i => m i * w i ^ 2 - 2 * c * (m i * w i) + c ^ 2 * m i) :=
      (hllm.sub (hlm.mul_left (2 * c))).add (hm.mul_left (c ^ 2))
    refine h1.congr fun i => ?_
    ring
  have hVexp : ∑' i, m i * (w i - c) ^ 2 =
      (∑' i, m i * w i ^ 2) - 2 * c * (∑' i, m i * w i) + c ^ 2 * ∑' i, m i := by
    have e1 : ∀ i, m i * (w i - c) ^ 2 = m i * w i ^ 2 - 2 * c * (m i * w i) + c ^ 2 * m i :=
      fun i => by ring
    rw [tsum_congr e1, ((hllm.sub (hlm.mul_left (2 * c)))).tsum_add (hm.mul_left (c ^ 2)),
      hllm.tsum_sub (hlm.mul_left (2 * c)), tsum_mul_left, tsum_mul_left]
  set u : ι → ℝ := fun i => Real.sqrt (n i) with hu
  set v : ι → ℝ := fun i => Real.sqrt (m i) * |w i - c| with hv
  have hu0 : ∀ i, 0 ≤ u i := fun i => Real.sqrt_nonneg _
  have hv0 : ∀ i, 0 ≤ v i := fun i => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hu2 : ∀ i, u i ^ 2 = n i := fun i => Real.sq_sqrt (hn0 i)
  have hv2e : ∀ i, v i ^ 2 = m i * (w i - c) ^ 2 := fun i => by
    simp only [hv, mul_pow, Real.sq_sqrt (hm0 i), sq_abs]
  have hsu : Summable (fun i => u i ^ 2) := hn.congr fun i => (hu2 i).symm
  have hsv : Summable (fun i => v i ^ 2) := hv2.congr fun i => (hv2e i).symm
  obtain ⟨huv, hcs⟩ := E37P15.cs_tsum_sq hu0 hv0 hsu hsv

  have hdom : ∀ i, |(w i - c) * t i| ≤ u i * v i := by
    intro i
    have h1 : |t i| ≤ Real.sqrt (n i * m i) := Real.abs_le_sqrt (ht i)
    rw [Real.sqrt_mul (hn0 i)] at h1
    calc |(w i - c) * t i| = |t i| * |w i - c| := by rw [abs_mul, mul_comm]
      _ ≤ (Real.sqrt (n i) * Real.sqrt (m i)) * |w i - c| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = u i * v i := by simp only [hu, hv]; ring
  have habs : Summable (fun i => |(w i - c) * t i|) := summable_abs_iff.2 hdiff
  have habs' : |∑' i, (w i - c) * t i| ≤ ∑' i, |(w i - c) * t i| := by
    have hn' : Summable (fun i => ‖(w i - c) * t i‖) := by
      simpa [Real.norm_eq_abs] using habs
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn'
  have h1 : |∑' i, (w i - c) * t i| ≤ ∑' i, u i * v i :=
    habs'.trans (habs.tsum_le_tsum hdom huv)
  have h2 : (∑' i, (w i - c) * t i) ^ 2 ≤ (∑' i, u i * v i) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e3 : ∑' i, u i ^ 2 = ∑' i, n i := tsum_congr hu2
  have e4 : ∑' i, v i ^ 2 = ∑' i, m i * (w i - c) ^ 2 := tsum_congr hv2e
  rw [hS]
  calc (∑' i, (w i - c) * t i) ^ 2 ≤ (∑' i, u i * v i) ^ 2 := h2
    _ ≤ (∑' i, u i ^ 2) * ∑' i, v i ^ 2 := hcs
    _ = (∑' i, n i) * ((∑' i, m i * w i ^ 2) - 2 * c * (∑' i, m i * w i) + c ^ 2 * ∑' i, m i) := by
        rw [e3, e4, hVexp]

theorem var_nonneg {ι : Type*} {m w : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : Summable m)
    (hlm : Summable (fun i => m i * w i)) (hllm : Summable (fun i => m i * w i ^ 2)) (c : ℝ) :
    0 ≤ (∑' i, m i * w i ^ 2) - 2 * c * (∑' i, m i * w i) + c ^ 2 * ∑' i, m i := by
  have e1 : ∀ i, m i * (w i - c) ^ 2 = m i * w i ^ 2 - 2 * c * (m i * w i) + c ^ 2 * m i :=
    fun i => by ring
  have hVexp : ∑' i, m i * (w i - c) ^ 2 =
      (∑' i, m i * w i ^ 2) - 2 * c * (∑' i, m i * w i) + c ^ 2 * ∑' i, m i := by
    rw [tsum_congr e1, ((hllm.sub (hlm.mul_left (2 * c)))).tsum_add (hm.mul_left (c ^ 2)),
      hllm.tsum_sub (hlm.mul_left (2 * c)), tsum_mul_left, tsum_mul_left]
  rw [← hVexp]
  exact tsum_nonneg fun i => mul_nonneg (hm0 i) (sq_nonneg _)

theorem spread_G {ι : Type*} {m n t w : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hn0 : ∀ i, 0 ≤ n i)
    (ht : ∀ i, t i ^ 2 ≤ n i * m i)
    (hn : Summable n) (hm : Summable m) (hlm : Summable (fun i => m i * w i))
    (hllm : Summable (fun i => m i * w i ^ 2))
    (htt : Summable t) (hlt : Summable (fun i => w i * t i)) (hz : ∑' i, t i = 0)
    (he : 0 < ∑' i, m i) :
    (∑' i, w i * t i) ^ 2 ≤
      (∑' i, n i) * ((∑' i, m i * w i ^ 2) - (∑' i, m i * w i) ^ 2 / ∑' i, m i) := by
  have h := spread_cs hm0 hn0 ht hn hm hlm hllm htt hlt hz ((∑' i, m i * w i) / ∑' i, m i)
  have key : (∑' i, m i * w i ^ 2) - 2 * ((∑' i, m i * w i) / ∑' i, m i) * (∑' i, m i * w i)
      + ((∑' i, m i * w i) / ∑' i, m i) ^ 2 * ∑' i, m i
      = (∑' i, m i * w i ^ 2) - (∑' i, m i * w i) ^ 2 / ∑' i, m i := by
    field_simp
    ring
  rw [key] at h
  exact h

theorem centred_rate {ι : Type*} {m n t w : ι → ℝ} {k c0 : ℝ}
    (hm0 : ∀ i, 0 ≤ m i) (hn0 : ∀ i, 0 ≤ n i) (hw0 : ∀ i, 0 ≤ w i)
    (ht : ∀ i, t i ^ 2 ≤ n i * m i)
    (hn : Summable n) (hm : Summable m) (hlm : Summable (fun i => m i * w i))
    (hllm : Summable (fun i => m i * w i ^ 2))
    (htt : Summable t) (hlt : Summable (fun i => w i * t i)) (hz : ∑' i, t i = 0)
    (he : 0 < ∑' i, m i)
    (hk : 0 ≤ k) (hc0 : 0 < c0)
    (hSn : ∑' i, n i ≤ k * (∑' i, m i * w i ^ 2) * (∑' i, m i * w i))
    (hx1 : k * (∑' i, m i * w i) ≤ 1)
    (hgap : c0 * (∑' i, m i) ≤ ∑' i, m i * w i) :
    (∑' i, w i * t i) - (∑' i, m i * w i ^ 2) ≤
      -((1 + Real.sqrt (1 - k * ∑' i, m i * w i)) / 2 * (c0 * ∑' i, m i * w i)) := by
  set G := ∑' i, m i * w i with hGdef
  set H := ∑' i, m i * w i ^ 2 with hHdef
  set e := ∑' i, m i with hedef
  set S := ∑' i, w i * t i with hSdef
  have hG0 : 0 ≤ G := tsum_nonneg fun i => mul_nonneg (hm0 i) (hw0 i)
  have hx0 : 0 ≤ k * G := mul_nonneg hk hG0
  set r := Real.sqrt (1 - k * G) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - k * G := Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by nlinarith
  have hV := var_nonneg hm0 hm hlm hllm (G / e)
  have hVe : H - 2 * (G / e) * G + (G / e) ^ 2 * e = H - G ^ 2 / e := by
    field_simp
    ring
  rw [hVe] at hV
  have hA0 : 0 ≤ G ^ 2 / e := div_nonneg (sq_nonneg _) he.le
  have hAH : G ^ 2 / e ≤ H := by linarith
  have hsp := spread_G hm0 hn0 ht hn hm hlm hllm htt hlt hz he
  have hS2 : S ^ 2 ≤ (1 - r ^ 2) * H * (H - G ^ 2 / e) := by
    calc S ^ 2 ≤ (∑' i, n i) * (H - G ^ 2 / e) := hsp
      _ ≤ (k * H * G) * (H - G ^ 2 / e) := mul_le_mul_of_nonneg_right hSn hV
      _ = (1 - r ^ 2) * H * (H - G ^ 2 / e) := by rw [hr2]; ring
  have hcG : c0 * G ≤ G ^ 2 / e := A_ge_of_gap hc0 he hG0 hgap
  exact dissipation_rate hr0 hr1 hA0 hAH hS2 hcG hc0.le

end E37P16

#print axioms E37P16.spread_cs
#print axioms E37P16.var_nonneg
#print axioms E37P16.spread_G
#print axioms E37P16.centred_rate
