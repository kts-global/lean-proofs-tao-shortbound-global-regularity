import E37P27_Envelope_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real Topology InnerProductSpace

noncomputable section

namespace Jacobs.Geometry.Escape

def r2 : ℝ := Real.sqrt 2
def c1 : ℝ := 4 / 13 + 4 / 9 * r2
def c2 : ℝ := 17 / 25 - 8 / 17 * r2
def c3 : ℝ := 4 / 153 * r2
def c4 : ℝ := 4 / 325

lemma r2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma r2_pos : 0 < r2 := Real.sqrt_pos.2 (by norm_num)
lemma r2_lt : r2 < 289 / 200 := by
  have h := r2_sq
  have p := r2_pos
  nlinarith
lemma c1_pos : 0 < c1 := by
  unfold c1
  have := r2_pos
  positivity
lemma c2_pos : 0 < c2 := by
  unfold c2
  have := r2_lt
  linarith
lemma c3_pos : 0 < c3 := by
  unfold c3
  have := r2_pos
  positivity
lemma c4_pos : 0 < c4 := by
  unfold c4
  norm_num

def al : ℝ := Real.sqrt c1 / 2
def ze : ℝ := Real.sqrt (2 * c2)
def rr : ℝ := Real.sqrt c3
def ss : ℝ := Real.sqrt c4

lemma al_sq : al ^ 2 = c1 / 4 := by
  unfold al
  rw [div_pow, Real.sq_sqrt c1_pos.le]
  norm_num
lemma ze_sq : ze ^ 2 = 2 * c2 := Real.sq_sqrt (mul_nonneg two_pos.le c2_pos.le)
lemma rr_sq : rr ^ 2 = c3 := Real.sq_sqrt c3_pos.le
lemma ss_sq : ss ^ 2 = c4 := Real.sq_sqrt c4_pos.le

def md : Fin 10 → Mode :=
  ![![1,0,0], ![-1,0,0], ![0,1,0], ![0,-1,0], ![1,1,0], ![-1,-1,0], ![3,3,1], ![-3,-3,-1], ![5,1,1], ![-5,-1,-1]]

def vv : Fin 10 → Vec :=
  ![![0, (al:ℂ), 0], ![0, (al:ℂ), 0], ![0, 0, (al:ℂ)], ![0, 0, (al:ℂ)],
    ![0, 0, -(Complex.I * (ze:ℂ) / 2)], ![0, 0, Complex.I * (ze:ℂ) / 2],
    ![(rr:ℂ) / 2, -((rr:ℂ) / 2), 0], ![(rr:ℂ) / 2, -((rr:ℂ) / 2), 0],
    ![0, (ss:ℂ) / 2, -((ss:ℂ) / 2)], ![0, (ss:ℂ) / 2, -((ss:ℂ) / 2)]]

def gf : Field := fun m => ∑ i : Fin 10, if m = md i then vv i else 0

lemma md_inj : Function.Injective md := by
  unfold Function.Injective
  decide

lemma gf_md (i : Fin 10) : gf (md i) = vv i := by
  unfold gf
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    exact if_neg fun e => h (md_inj e).symm
  · exact fun h => absurd (Finset.mem_univ i) h

lemma gf_off {m : Mode} (h : ∀ i, m ≠ md i) : gf m = 0 := by
  unfold gf
  exact Finset.sum_eq_zero fun i _ => if_neg (h i)

def supp : Finset Mode := Finset.univ.image md

lemma gf_supp {m : Mode} (h : m ∉ supp) : gf m = 0 :=
  gf_off fun i e => h (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e.symm⟩)

lemma sum_supp (F : Mode → ℝ) (h : ∀ m ∉ supp, F m = 0) : ∑' m, F m = ∑ i, F (md i) := by
  rw [tsum_eq_sum h]
  unfold supp
  exact Finset.sum_image fun a _ b _ e => md_inj e

def ng : Fin 10 → Fin 10 := ![1,0,3,2,5,4,7,6,9,8]

lemma md_ng (i : Fin 10) : md (ng i) = - md i := by
  revert i
  decide

lemma vv_ng (i : Fin 10) (a : Fin 3) : vv (ng i) a = star (vv i a) := by
  have c : ∀ x : ℝ, (starRingEnd ℂ) (x:ℂ) = x := Complex.conj_ofReal
  fin_cases i <;> fin_cases a <;>
    simp [ng, vv, c, Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I, map_ofNat] <;> ring

lemma dot_vv (i : Fin 10) : ∑ a, ((md i a : ℤ) : ℂ) * vv i a = 0 := by
  fin_cases i <;> simp [md, vv, Fin.sum_univ_three] <;> ring

lemma gf_data : Data gf := by
  refine ⟨fun r a => ?_, fun k => ?_, fun k a => ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := supp) fun m hm => ?_
    show _ * ‖gf m a‖ ^ 2 = 0
    rw [gf_supp hm]
    simp
  · by_cases h : ∃ i, k = md i
    · obtain ⟨i, rfl⟩ := h
      rw [gf_md]
      exact dot_vv i
    · rw [gf_off (not_exists.1 h)]
      simp
  · by_cases h : ∃ i, k = md i
    · obtain ⟨i, rfl⟩ := h
      rw [← md_ng, gf_md, gf_md]
      exact vv_ng i a
    · have h' : ∀ i, -k ≠ md i := by
        intro i e
        apply h
        refine ⟨ng i, ?_⟩
        rw [md_ng, ← e, neg_neg]
      rw [gf_off h', gf_off (not_exists.1 h)]
      simp
  · refine gf_off fun i => ?_
    revert i
    decide

def cubeSq (f : Field) : ℝ := ∑' k, waveSq k ^ 3 * modeE f k

def msq : Fin 10 → ℝ := ![1,1,1,1,2,2,19,19,27,27]

lemma wave_md (i : Fin 10) : waveSq (md i) = 4 * π ^ 2 * msq i := by
  unfold waveSq modeSq
  congr 1
  fin_cases i <;> simp [md, msq, Fin.sum_univ_three] <;> norm_num

def en : Fin 10 → ℝ := ![c1/4, c1/4, c1/4, c1/4, c2/2, c2/2, c3/2, c3/2, c4/2, c4/2]

lemma modeE_md (i : Fin 10) : modeE gf (md i) = en i := by
  have a2 := al_sq
  have z2 := ze_sq
  have r2' := rr_sq
  have s2 := ss_sq
  unfold modeE
  rw [gf_md]
  fin_cases i <;>
    simp [vv, en, Fin.sum_univ_three, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow] <;>
    linarith

lemma moment (n : ℕ) : ∑' k, waveSq k ^ n * modeE gf k
    = (4 * π ^ 2) ^ n * (c1 + 2 ^ n * c2 + 19 ^ n * c3 + 27 ^ n * c4) := by
  rw [sum_supp (fun k => waveSq k ^ n * modeE gf k) (fun m hm => by
    have : modeE gf m = 0 := by unfold modeE; rw [gf_supp hm]; simp
    rw [this, mul_zero])]
  simp only [wave_md, modeE_md, mul_pow]
  simp [Fin.sum_univ_succ, msq, en]
  ring

theorem ghost_moments :
    total gf = 1 ∧ gradSq gf = 8 * π ^ 2 ∧ lapSq gf = 16 * π ^ 4 * (12 + 8 * r2)
      ∧ cubeSq gf = 64 * π ^ 6 * (248 + 176 * r2) := by
  have h0 := moment 0
  have h1 := moment 1
  have h2 := moment 2
  have h3 := moment 3
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑' k, modeE gf k = 1
    rw [h0]
    unfold c1 c2 c3 c4
    ring
  · change ∑' k, waveSq k * modeE gf k = 8 * π ^ 2
    rw [h1]
    unfold c1 c2 c3 c4
    ring
  · change ∑' k, waveSq k ^ 2 * modeE gf k = _
    rw [h2]
    unfold c1 c2 c3 c4
    ring
  · unfold cubeSq
    rw [h3]
    unfold c1 c2 c3 c4
    ring

def tb (j i : Fin 10) : Option (Fin 10) :=
  match j.val, i.val with
  | 0, 4 => some 3
  | 0, 3 => some 4
  | 1, 5 => some 2
  | 1, 2 => some 5
  | 2, 4 => some 1
  | 2, 1 => some 4
  | 3, 5 => some 0
  | 3, 0 => some 5
  | 4, 0 => some 2
  | 4, 2 => some 0
  | 5, 1 => some 3
  | 5, 3 => some 1
  | _, _ => none

lemma tb_some : ∀ j i t : Fin 10, tb j i = some t → md j - md i = md t := by decide

lemma tb_none : ∀ j i : Fin 10, tb j i = none → ∀ t : Fin 10, md j - md i ≠ md t := by decide

lemma gf_diff (j i : Fin 10) : gf (md j - md i) = (tb j i).elim 0 vv := by
  rcases h : tb j i with _ | t
  · exact gf_off (tb_none j i h)
  · rw [tb_some j i t h, gf_md]
    rfl

lemma nonlin_md (j : Fin 10) (a : Fin 3) : nonlin gf (md j) a
    = (2 * π * Complex.I) * ∑ i : Fin 10,
        (∑ l, vv i l * (((md j - md i) l : ℤ) : ℂ)) * ((tb j i).elim 0 vv) a := by
  unfold nonlin
  congr 1
  have off : ∀ m ∉ supp, (∑ l, gf m l * (((md j - m) l : ℤ) : ℂ)) * gf (md j - m) a = 0 := by
    intro m hm
    rw [gf_supp hm]
    simp
  rw [tsum_eq_sum off]
  unfold supp
  rw [Finset.sum_image fun x _ y _ e => md_inj e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gf_md, gf_diff]

def tr : Fin 10 → ℝ := ![0, 0, π * al ^ 2 * ze, π * al ^ 2 * ze, -(π * al ^ 2 * ze), -(π * al ^ 2 * ze), 0, 0, 0, 0]

lemma transfer_md (j : Fin 10) : transfer gf (md j) = tr j := by
  have c : ∀ x : ℝ, (starRingEnd ℂ) (x:ℂ) = x := Complex.conj_ofReal
  unfold transfer
  simp only [nonlin_md, gf_md]
  fin_cases j <;>
    simp [Fin.sum_univ_succ, tb, vv, md, tr, c, Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I,
      map_ofNat, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

theorem ghost_stretching : stretching gf = 2 * π ^ 3 * c1 * ze := by
  have c := cls_of_data gf_data
  have s := stretching_survives c.h3 c.div c.real
  have e : ∑' k, waveSq k * transfer gf k = ∑ i, waveSq (md i) * transfer gf (md i) := by
    refine sum_supp _ fun m hm => ?_
    have : transfer gf m = 0 := by unfold transfer; rw [gf_supp hm]; simp
    rw [this, mul_zero]
  have v := s.tsum_eq
  rw [e] at v
  simp only [wave_md, transfer_md] at v
  simp [Fin.sum_univ_succ, msq, tr] at v
  have a2 := al_sq
  have k : 2 * π ^ 3 * c1 * ze = 8 * π ^ 3 * al ^ 2 * ze := by
    rw [a2]; ring
  rw [k]
  linear_combination (1 : ℝ) * v

lemma ghost_stretching_pos : 0 < stretching gf := by
  rw [ghost_stretching]
  have z : 0 < ze := Real.sqrt_pos.2 (mul_pos two_pos c2_pos)
  have := c1_pos
  positivity

def kk (f : Field) : ℝ := gradSq f * cubeSq f / lapSq f ^ 2 * shellRatio f + 1 - 2 * shellRatio f

lemma cubeSq_scaled (c : ℝ) (f : Field) : cubeSq (scaled c f) = c ^ 2 * cubeSq f := by
  unfold cubeSq
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [modeE_scaled]; ring

lemma shape_scaled {c : ℝ} (hc : c ≠ 0) (f : Field) :
    shellRatio (scaled c f) = shellRatio f ∧ kk (scaled c f) = kk f := by
  have q : shellRatio (scaled c f) = shellRatio f := by
    unfold shellRatio
    rw [total_scaled, gradSq_scaled, lapSq_scaled]
    have : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have e1 : c ^ 2 * total f * (c ^ 2 * lapSq f) = c ^ 4 * (total f * lapSq f) := by ring
    have e2 : (c ^ 2 * gradSq f) ^ 2 = c ^ 4 * gradSq f ^ 2 := by ring
    rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero 4 hc)]
  refine ⟨q, ?_⟩
  unfold kk
  rw [q, gradSq_scaled, cubeSq_scaled, lapSq_scaled]
  have e1 : c ^ 2 * gradSq f * (c ^ 2 * cubeSq f) = c ^ 4 * (gradSq f * cubeSq f) := by ring
  have e2 : (c ^ 2 * lapSq f) ^ 2 = c ^ 4 * lapSq f ^ 2 := by ring
  rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

lemma ghost_shape : shellRatio gf = 3 + 2 * r2 ∧ kk gf = 0 := by
  obtain ⟨e, G, H, J⟩ := ghost_moments
  have rs := r2_sq
  have rp := r2_pos
  have q : shellRatio gf = 3 + 2 * r2 := by
    unfold shellRatio
    rw [e, G, H]
    have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  refine ⟨q, ?_⟩
  unfold kk
  rw [q, G, H, J]
  have : (π:ℝ) ≠ 0 := Real.pi_ne_zero
  have h12 : (12 : ℝ) + 8 * r2 ≠ 0 := (show (0:ℝ) < 12 + 8 * r2 by linarith).ne'
  have ratio : 8 * π ^ 2 * (64 * π ^ 6 * (248 + 176 * r2)) / (16 * π ^ 4 * (12 + 8 * r2)) ^ 2
      = 2 * (248 + 176 * r2) / (12 + 8 * r2) ^ 2 := by
    field_simp
    ring
  rw [ratio]
  field_simp
  linear_combination (-256 * r2 - 384) * rs

theorem escape_productive {ν : ℝ} (hν : 0 < ν) :
    ∃ (f : Field) (T : ℝ) (u : ℝ → Field), 0 < T ∧ Data f ∧ shellRatio f = 3 + 2 * r2 ∧ kk f = 0
      ∧ stretching f ≠ 0 ∧ MildSolution 2 ν T f u
      ∧ ∃ t ∈ Ioc (0:ℝ) T, total f * gradSq f < total (u t) * gradSq (u t) := by
  obtain ⟨c, T, u, T0, hu, t, tI, grow⟩ :=
    any_datum_product_increases hν gf_data ghost_stretching_pos.ne'
  have hD := data_scaled c gf_data
  have tIcc : t ∈ Icc (0:ℝ) T := ⟨tI.1.le, tI.2⟩
  have c0 : c ≠ 0 := by
    intro h
    have z : total (scaled c gf) = 0 := by rw [total_scaled, h]; ring
    have le := total_le hν hu hD tIcc
    have et : total (u t) = 0 := le_antisymm (by linarith) (total_nn _)
    rw [z, et] at grow
    simp at grow
  have S : stretching (scaled c gf) ≠ 0 := by
    rw [stretching_scaled c gf_data]
    exact mul_ne_zero (pow_ne_zero 3 c0) ghost_stretching_pos.ne'
  refine ⟨scaled c gf, T, u, T0, hD, ?_, ?_, S, hu, t, tI, grow⟩
  · rw [(shape_scaled c0 gf).1]; exact ghost_shape.1
  · rw [(shape_scaled c0 gf).2]; exact ghost_shape.2

end Jacobs.Geometry.Escape
