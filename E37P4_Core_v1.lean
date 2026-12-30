import Mathlib

open Set MeasureTheory intervalIntegral
open scoped Real

namespace E37P4

def Balance (ν T : ℝ) (G H S : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable H volume 0 t ∧ IntervalIntegrable S volume 0 t ∧
    G t + 2 * ν * ∫ s in (0 : ℝ)..t, H s = G 0 + 2 * ∫ s in (0 : ℝ)..t, S s

theorem form1_bound {ν T C : ℝ} {G H S : ℝ → ℝ} (hb : Balance ν T G H S)
    (h : ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, S s) ≤ ν * (∫ s in (0 : ℝ)..t, H s) + C) :
    ∀ t ∈ Icc (0 : ℝ) T, G t ≤ G 0 + 2 * C := by
  intro t ht
  obtain ⟨-, -, hbal⟩ := hb t ht
  have := h t ht
  linarith

theorem form1_of_bound {ν T C : ℝ} {G H S : ℝ → ℝ} (hb : Balance ν T G H S)
    (h : ∀ t ∈ Icc (0 : ℝ) T, G t ≤ G 0 + 2 * C) :
    ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, S s) ≤ ν * (∫ s in (0 : ℝ)..t, H s) + C := by
  intro t ht
  obtain ⟨-, -, hbal⟩ := hb t ht
  have := h t ht
  linarith

private lemma max_zero_eq (x : ℝ) : max x 0 = (|x| + x) / 2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

theorem form2_implies_form1 {ν T C : ℝ} {G H S : ℝ → ℝ} (hb : Balance ν T G H S)
    (h : ∀ t ∈ Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..t, max (S s - ν * H s) 0 ≤ C) :
    ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, S s) ≤ ν * (∫ s in (0 : ℝ)..t, H s) + C := by
  intro t ht
  obtain ⟨hH, hS, -⟩ := hb t ht
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hD : IntervalIntegrable (fun s => S s - ν * H s) volume 0 t := hS.sub (hH.const_mul ν)
  have hP : IntervalIntegrable (fun s => max (S s - ν * H s) 0) volume 0 t := by
    have e : (fun s => max (S s - ν * H s) 0) = fun s => (|S s - ν * H s| + (S s - ν * H s)) / 2 :=
      funext fun s => max_zero_eq _
    rw [e]
    exact (hD.abs.add hD).div_const 2
  have h1 : ∫ s in (0 : ℝ)..t, (S s - ν * H s) ≤ ∫ s in (0 : ℝ)..t, max (S s - ν * H s) 0 :=
    intervalIntegral.integral_mono_on ht0 hD hP fun s _ => le_max_left _ _
  have h2 : ∫ s in (0 : ℝ)..t, (S s - ν * H s) = (∫ s in (0 : ℝ)..t, S s) - ν * ∫ s in (0 : ℝ)..t, H s := by
    rw [intervalIntegral.integral_sub hS (hH.const_mul ν), intervalIntegral.integral_const_mul]
  have := h t ht
  linarith

theorem form1_of_norm_le {ET GT G0 IH IS g : ℝ} (hET : 0 ≤ ET) (hG0 : 0 ≤ G0)
    (hbal : GT + 2 * 1 * IH = G0 + 2 * IS) (h : Real.sqrt (ET + GT / (4 * π ^ 2)) ≤ g) :
    IS ≤ IH + 2 * π ^ 2 * g ^ 2 := by
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  obtain ⟨-, hsq⟩ := Real.sqrt_le_iff.1 h
  have h1 : GT / (4 * π ^ 2) ≤ g ^ 2 := by linarith
  have h2 : GT ≤ g ^ 2 * (4 * π ^ 2) := (div_le_iff₀ hp).1 h1
  nlinarith

theorem norm_le_of_form1 {E0 ET G0 GT IH IS c : ℝ} (hE0 : 0 ≤ E0) (hG0 : 0 ≤ G0) (hET : ET ≤ E0)
    (hbal : GT + 2 * 1 * IH = G0 + 2 * IS) (h : IS ≤ IH + c) :
    Real.sqrt (ET + GT / (4 * π ^ 2)) ≤
      Real.sqrt (Real.sqrt (E0 + G0 / (4 * π ^ 2)) ^ 2 + max c 0 / (2 * π ^ 2)) := by
  apply Real.sqrt_le_sqrt
  have hp : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have h0 : 0 ≤ E0 + G0 / (4 * π ^ 2) := add_nonneg hE0 (div_nonneg hG0 hp.le)
  rw [Real.sq_sqrt h0]
  have h1 : GT ≤ G0 + 2 * max c 0 := by
    have := le_max_left c 0
    linarith
  have h2 : GT / (4 * π ^ 2) ≤ (G0 + 2 * max c 0) / (4 * π ^ 2) := div_le_div_of_nonneg_right h1 hp.le
  have h3 : (G0 + 2 * max c 0) / (4 * π ^ 2) = G0 / (4 * π ^ 2) + max c 0 / (2 * π ^ 2) := by
    field_simp
    ring
  linarith

theorem gf_monotone {C : ℝ → ℝ} (hC : Monotone C) :
    Monotone (fun a : ℝ => Real.sqrt (max a 0 ^ 2 + max (C a) 0 / (2 * π ^ 2))) := by
  intro a b hab
  apply Real.sqrt_le_sqrt
  have h1 : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
  have hp : (0 : ℝ) < 2 * π ^ 2 := by positivity
  have h2 : max (C a) 0 / (2 * π ^ 2) ≤ max (C b) 0 / (2 * π ^ 2) :=
    div_le_div_of_nonneg_right (max_le_max (hC hab) le_rfl) hp.le
  linarith

theorem c_monotone {Gf : ℝ → ℝ} (hG : Monotone Gf) :
    Monotone (fun a : ℝ => 2 * π ^ 2 * max (Gf a) 0 ^ 2) := by
  intro a b hab
  have h1 : max (Gf a) 0 ^ 2 ≤ max (Gf b) 0 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hG hab) le_rfl) 2
  have : (0 : ℝ) ≤ 2 * π ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left h1 this

theorem quad_gronwall {T c K : ℝ} {G : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hG0 : 0 ≤ G 0)
    (hcont : ContinuousOn G (Icc 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ G t)
    (hineq : ∀ t ∈ Ioo 0 T, deriv G t ≤ c * G t ^ 2)
    (hK : ∫ s in (0 : ℝ)..T, G s ≤ K) :
    G T ≤ G 0 * Real.exp (c * K) := by
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, G s with hI
  have hint : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable G volume 0 t := fun t ht =>
    (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hIder : ∀ t ∈ Ioo 0 T, HasDerivAt I (G t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right (hint t ⟨ht.1.le, ht.2.le⟩)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) t ht)
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hIcont : ContinuousOn I (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T) (f := G)
      (by rw [uIcc_of_le hT]; exact hcont.integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  set w : ℝ → ℝ := fun t => G t * Real.exp (-(c * I t)) with hw
  have hwc : ContinuousOn w (Icc 0 T) :=
    hcont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hIcont).neg)
  have hwder : ∀ t ∈ Ioo 0 T, HasDerivAt w
      (deriv G t * Real.exp (-(c * I t)) + G t * (Real.exp (-(c * I t)) * (-(c * G t)))) t := by
    intro t ht
    have h1 := (hdiff t ht).hasDerivAt
    have h2 : HasDerivAt (fun t => -(c * I t)) (-(c * G t)) t := ((hIder t ht).const_mul c).neg
    exact h1.mul h2.exp
  have hwd : DifferentiableOn ℝ w (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun t ht => (hwder t ht).differentiableAt.differentiableWithinAt
  have hwn : ∀ t ∈ interior (Icc (0 : ℝ) T), deriv w t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    rw [(hwder t ht).deriv]
    have e : deriv G t * Real.exp (-(c * I t)) + G t * (Real.exp (-(c * I t)) * (-(c * G t))) =
        Real.exp (-(c * I t)) * (deriv G t - c * G t ^ 2) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq t ht])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hwc hwd hwn
  have hle : w T ≤ w 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hw0 : w 0 = G 0 := by simp [hw, hI]
  rw [hw0] at hle
  have e : G T = (G T * Real.exp (-(c * I T))) * Real.exp (c * I T) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hIT : I T ≤ K := hK
  have h3 : G T ≤ G 0 * Real.exp (c * I T) := by
    rw [e]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have h4 : Real.exp (c * I T) ≤ Real.exp (c * K) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hIT hc)
  exact h3.trans (mul_le_mul_of_nonneg_left h4 hG0)

theorem log_step {G c g d : ℝ} (hG : 0 ≤ G) (hc : 0 ≤ c) (hg : 0 < g) (hd : d ≤ c * G ^ 2) :
    d / (g + G) ≤ c * G := by
  have hpos : 0 < g + G := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg hc (mul_nonneg hG hg.le)]

theorem log_step_needs_sign : ∃ (G c g d : ℝ), 0 < g ∧ 0 ≤ c ∧ d ≤ c * G ^ 2 ∧ ¬ d / (g + G) ≤ c * G := by
  refine ⟨-2, 1, 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

theorem young_step {a b K ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hν : 0 < ν) :
    K * a ^ 3 * b ^ 3 ≤ ν * b ^ 4 + 27 / 256 * (K ^ 4 / ν ^ 3 * a ^ 12) := by
  set t : ℝ := K * a ^ 3 / ν with ht
  have ht0 : 0 ≤ t := by positivity
  have key : 0 ≤ b ^ 4 - t * b ^ 3 + 27 / 256 * t ^ 4 := by
    have e : b ^ 4 - t * b ^ 3 + 27 / 256 * t ^ 4 =
        (b - 3 * t / 4) ^ 2 * (b ^ 2 + t * b / 2 + 3 * t ^ 2 / 16) := by ring
    rw [e]
    positivity
  have e1 : ν * t = K * a ^ 3 := by rw [ht]; field_simp
  have e2 : ν * t ^ 4 = K ^ 4 / ν ^ 3 * a ^ 12 := by rw [ht]; field_simp
  have e3 : ν * (b ^ 4 - t * b ^ 3 + 27 / 256 * t ^ 4) =
      ν * b ^ 4 - (ν * t) * b ^ 3 + 27 / 256 * (ν * t ^ 4) := by ring
  have := mul_nonneg hν.le key
  rw [e3, e1, e2] at this
  linarith

theorem cube_from_interpolation {G H S K₁ ν : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hK : 0 ≤ K₁) (hν : 0 < ν)
    (hS : S ≤ K₁ * G ^ (3 / 4 : ℝ) * H ^ (3 / 4 : ℝ)) :
    2 * S - 2 * ν * H ≤ 27 / 128 * (K₁ ^ 4 / ν ^ 3 * G ^ 3) := by
  set a : ℝ := G ^ (1 / 4 : ℝ) with ha
  set b : ℝ := H ^ (1 / 4 : ℝ) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hG _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hH _
  have hG4 : a ^ 4 = G := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hG]; norm_num
  have hH4 : b ^ 4 = H := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hH]; norm_num
  have hG3 : G ^ (3 / 4 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hG]; norm_num
  have hH3 : H ^ (3 / 4 : ℝ) = b ^ 3 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hH]; norm_num
  rw [hG3, hH3] at hS
  have hy := young_step (a := a) (b := b) (K := 2 * K₁) (ν := 2 * ν) ha0 hb0 (by positivity) (by positivity)
  have hc : 27 / 256 * ((2 * K₁) ^ 4 / (2 * ν) ^ 3 * a ^ 12) = 27 / 128 * (K₁ ^ 4 / ν ^ 3 * G ^ 3) := by
    have : G ^ 3 = a ^ 12 := by rw [← hG4]; ring
    rw [this]
    field_simp
    ring
  have h1 : 2 * S ≤ 2 * K₁ * a ^ 3 * b ^ 3 := by nlinarith
  have h2 : 2 * ν * H = 2 * ν * b ^ 4 := by rw [hH4]
  rw [hc] at hy
  rw [h2]
  linarith

structure TaoForm (V : Type*) where
  T : V → V → V → ℝ
  symm12 : ∀ u v w, T u v w = T v u w
  cyc : ∀ u v w, T u v w + T v w u + T w u v = 0

noncomputable def TaoForm.T' {V : Type*} (F : TaoForm V) (u v w : V) : ℝ := 2 / 3 * (F.T u v w - F.T w u v)

theorem TaoForm.diag_cancel {V : Type*} (F : TaoForm V) (u w : V) : F.T u u w + 2 * F.T w u u = 0 := by
  have h1 := F.cyc u u w
  have h2 := F.symm12 u w u
  linarith

theorem TaoForm.T'_diag {V : Type*} (F : TaoForm V) (u w : V) : F.T' u u w = F.T u u w := by
  have := F.diag_cancel u w
  unfold TaoForm.T'
  linarith

theorem TaoForm.T'_antisymm {V : Type*} (F : TaoForm V) (u v w : V) : F.T' u v w = - F.T' u w v := by
  unfold TaoForm.T'
  have h1 := F.symm12 w u v
  have h2 := F.symm12 v u w
  linarith

noncomputable def triS (N A : ℝ) : ℝ := 16 * π ^ 3 * N ^ 3 * A ^ 3
noncomputable def triH (N A : ℝ) : ℝ := 192 * π ^ 4 * N ^ 4 * A ^ 2
noncomputable def triG (N A : ℝ) : ℝ := 32 * π ^ 2 * N ^ 2 * A ^ 2

theorem tri_rate (ν N A : ℝ) :
    -(2 * ν) * triH N A + 2 * triS N A = 32 * π ^ 3 * N ^ 3 * A ^ 2 * (A - 12 * π * ν * N) := by
  unfold triH triS; ring

theorem tri_excess_identity (ν N A : ℝ) :
    A ^ 6 - 1024 * ν ^ 3 * (triS N A - ν * triH N A) =
      A ^ 2 * (A - 16 * (π * ν * N)) ^ 2 * (A ^ 2 + 32 * (π * ν * N) * A + 768 * (π * ν * N) ^ 2) := by
  unfold triS triH; ring

theorem tri_excess_le {ν N A : ℝ} (hν : 0 < ν) (hN : 0 ≤ N) (hA : 0 ≤ A) :
    triS N A - ν * triH N A ≤ A ^ 6 / (1024 * ν ^ 3) := by
  have hp : 0 < 1024 * ν ^ 3 := by positivity
  rw [le_div_iff₀ hp]
  have h := tri_excess_identity ν N A
  have hx : 0 ≤ π * ν * N := by positivity
  have : 0 ≤ A ^ 2 * (A - 16 * (π * ν * N)) ^ 2 * (A ^ 2 + 32 * (π * ν * N) * A + 768 * (π * ν * N) ^ 2) := by
    positivity
  nlinarith

theorem tri_excess_attained {ν N A : ℝ} (hν : 0 < ν) (hN : 16 * π * ν * N = A) :
    triS N A - ν * triH N A = A ^ 6 / (1024 * ν ^ 3) := by
  have hp : 0 < 1024 * ν ^ 3 := by positivity
  rw [eq_div_iff hp.ne']
  have h := tri_excess_identity ν N A
  have e : A - 16 * (π * ν * N) = 0 := by rw [← hN]; ring
  rw [e] at h
  nlinarith

structure Profile where
  e : ℝ
  g : ℝ
  h : ℝ
  s : ℝ
  he : 0 < e
  hg : 0 < g
  hh : 0 < h
  hs : 0 < s

noncomputable def Profile.kappa (P : Profile) (E₀ : ℝ) : ℝ := Real.sqrt (E₀ / P.e)

noncomputable def concE (P : Profile) (E₀ n : ℝ) : ℝ := (P.kappa E₀ * n ^ 3) ^ 2 / (n ^ 2) ^ 3 * P.e
noncomputable def concG (P : Profile) (E₀ n : ℝ) : ℝ := (P.kappa E₀ * n ^ 3) ^ 2 / n ^ 2 * P.g
noncomputable def concH (P : Profile) (E₀ n : ℝ) : ℝ := (P.kappa E₀ * n ^ 3) ^ 2 * n ^ 2 * P.h
noncomputable def concS (P : Profile) (E₀ n : ℝ) : ℝ := (P.kappa E₀ * n ^ 3) ^ 3 * P.s

theorem kappa_sq (P : Profile) {E₀ : ℝ} (hE : 0 ≤ E₀) : P.kappa E₀ ^ 2 = E₀ / P.e := by
  unfold Profile.kappa
  exact Real.sq_sqrt (div_nonneg hE P.he.le)

theorem kappa_pos (P : Profile) {E₀ : ℝ} (hE : 0 < E₀) : 0 < P.kappa E₀ := by
  unfold Profile.kappa
  exact Real.sqrt_pos.2 (div_pos hE P.he)

theorem concE_eq (P : Profile) {E₀ n : ℝ} (hE : 0 ≤ E₀) (hn : 0 < n) : concE P E₀ n = E₀ := by
  unfold concE
  have h := kappa_sq P hE
  have e : (P.kappa E₀ * n ^ 3) ^ 2 = P.kappa E₀ ^ 2 * n ^ 6 := by ring
  rw [e, h]
  have hne : P.e ≠ 0 := P.he.ne'
  field_simp

theorem conc_excess (P : Profile) (ν E₀ n : ℝ) :
    concS P E₀ n - ν * concH P E₀ n = P.kappa E₀ ^ 2 * n ^ 8 * (P.kappa E₀ * P.s * n - ν * P.h) := by
  unfold concS concH; ring

theorem conc_ratio (P : Profile) {E₀ : ℝ} (hE : 0 < E₀) (ν n : ℝ) (hn : 0 < n) :
    (2 * concS P E₀ n - 2 * ν * concH P E₀ n) / concG P E₀ n ^ 2 =
      2 * (P.kappa E₀ * P.s * n - ν * P.h) / (P.kappa E₀ ^ 2 * P.g ^ 2) := by
  have hk := kappa_pos P hE
  have hg := P.hg
  unfold concS concH concG
  field_simp

theorem conc_ratio_unbounded (P : Profile) {E₀ : ℝ} (hE : 0 < E₀) (ν : ℝ) (M : ℝ) :
    ∃ n : ℝ, 1 ≤ n ∧ M < (2 * concS P E₀ n - 2 * ν * concH P E₀ n) / concG P E₀ n ^ 2 := by
  have hk := kappa_pos P hE
  have hg := P.hg
  have hs := P.hs
  have hh := P.hh
  set κ := P.kappa E₀ with hκ
  set n0 : ℝ := (M * κ ^ 2 * P.g ^ 2 / 2 + ν * P.h) / (κ * P.s) + 1 with hn0
  refine ⟨max 1 n0, le_max_left _ _, ?_⟩
  have hn : 0 < max 1 n0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [conc_ratio P hE ν _ hn, lt_div_iff₀ (by positivity)]
  have h1 : κ * P.s * n0 = M * κ ^ 2 * P.g ^ 2 / 2 + ν * P.h + κ * P.s := by
    rw [hn0]; field_simp
  have h2 : κ * P.s * n0 ≤ κ * P.s * max 1 n0 := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have h3 : 0 < κ * P.s := by positivity
  nlinarith

theorem conc_excess_unbounded (P : Profile) {E₀ : ℝ} (hE : 0 < E₀) (ν : ℝ) (M : ℝ) :
    ∃ n : ℝ, 1 ≤ n ∧ M < concS P E₀ n - ν * concH P E₀ n := by
  have hk := kappa_pos P hE
  have hs := P.hs
  have hh := P.hh
  set κ := P.kappa E₀ with hκ
  set n1 : ℝ := max (max 1 ((ν * P.h + 1) / (κ * P.s))) ((|M| + 1) / κ ^ 2) with hn1
  have hn1a : 1 ≤ n1 := (le_max_left _ _).trans (le_max_left _ _)
  have hn1b : (ν * P.h + 1) / (κ * P.s) ≤ n1 := (le_max_right _ _).trans (le_max_left _ _)
  have hn1c : (|M| + 1) / κ ^ 2 ≤ n1 := le_max_right _ _
  refine ⟨n1, hn1a, ?_⟩
  rw [conc_excess]
  have h0 : 0 < κ * P.s := by positivity
  have h1 : κ * P.s * n1 - ν * P.h ≥ 1 := by
    have := (div_le_iff₀ h0).1 hn1b
    nlinarith
  have h8 : n1 ≤ n1 ^ 8 := le_self_pow₀ hn1a (by norm_num)
  have h2 : |M| + 1 ≤ κ ^ 2 * n1 := (div_le_iff₀ (by positivity)).1 hn1c |>.trans_eq (by ring)
  have h3 : κ ^ 2 * n1 ≤ κ ^ 2 * n1 ^ 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h4 : κ ^ 2 * n1 ^ 8 * 1 ≤ κ ^ 2 * n1 ^ 8 * (κ * P.s * n1 - ν * P.h) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 := le_abs_self M
  linarith

end E37P4

#print axioms E37P4.form1_bound
#print axioms E37P4.form1_of_bound
#print axioms E37P4.form2_implies_form1
#print axioms E37P4.form1_of_norm_le
#print axioms E37P4.norm_le_of_form1
#print axioms E37P4.gf_monotone
#print axioms E37P4.c_monotone
#print axioms E37P4.quad_gronwall
#print axioms E37P4.log_step
#print axioms E37P4.log_step_needs_sign
#print axioms E37P4.young_step
#print axioms E37P4.cube_from_interpolation
#print axioms E37P4.TaoForm.diag_cancel
#print axioms E37P4.TaoForm.T'_diag
#print axioms E37P4.TaoForm.T'_antisymm
#print axioms E37P4.tri_rate
#print axioms E37P4.tri_excess_le
#print axioms E37P4.tri_excess_attained
#print axioms E37P4.concE_eq
#print axioms E37P4.conc_ratio
#print axioms E37P4.conc_ratio_unbounded
#print axioms E37P4.conc_excess_unbounded
