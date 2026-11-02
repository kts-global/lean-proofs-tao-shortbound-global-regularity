import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.Split.Scaling
import OpenObligations.K5.Restart
import OpenObligations.K5.Maximal
import OpenObligations.K5.Smooth
import OpenObligations.K5.Blowup
import OpenObligations.K5.Bootstrap

/-!
# Tao nodes, corrected (S486). Supersedes the S482 statements `TaoQualitative`/`TaoShortBound`/`TaoLongBound` in Split.lean, which used `MildSolution 3 1`; Split.lean is kept as history.

Source read in full text at S482/S486: Tao, "A quantitative formulation of the global regularity problem for the periodic Navier-Stokes equation", arXiv:0710.1604: Conjecture 1.1 (qualitative), 1.2 (long-term bound, all 0 < T < ∞), 1.3 (short-term bound, 0 < T ≤ 1), Theorem 1.4 (all equivalent), footnote 1 (viscosity normalised away by ũ(t,x) := ν u(νt,x)).

## Fidelity rows: Tao's statements against Lean (Core's definitions)

1. Viscosity. Tao: ν = 1 (footnote 1 removes any ν by scaling). Lean (Core): `GlobalRegularityTorus` quantifies over ALL ν > 0. The red node uses ν = 1 as Tao does; the scaling is the node `ViscosityScaling` below, needed to reach Core's target. MISMATCH FIXED by making the scaling an explicit node (not assumed).
2. Solution class. Tao: smooth classical solutions (u, p) on [0,T]. Core: H^s mild solutions. S482 used s = 3; Core's `GlobalRegularityTorus` uses s = 2. MISMATCH FIXED: s = 2 throughout (the conclusion's class). Mild H² solutions from smooth data are smooth by K6 and unique by K5; the identification with Tao's classical class is therefore a consequence of K5 uniqueness and K6 smoothing (both open), recorded as a dependency, not assumed.
3. Data. Tao: smooth, divergence-free, real; NO mean-zero hypothesis. Lean: `Qualitative` and `ShortBound` have none; Core's `GlobalRegularityTorus` adds `u₀ 0 = 0`, so Qualitative ⇒ GlobalRegularityTorus is a restriction of the data class (plus ν-scaling). MATCH.
4. Time quantifier. Tao: bound at the FINAL time T of a solution on [0,T], for all 0 < T ≤ 1. `ShortBound` states exactly that; `shortBound_iff_allTimes` PROVES it equivalent to the bound at every t ≤ T (a solution on [0,T] restricts to [0,t]); at t = 0 the all-times form needs G x ≥ x (there u 0 = u₀), so the proof replaces G by max G id, still monotone. MATCH, proved.
5. The function. Tao: G : ℝ⁺ → ℝ⁺ non-decreasing. Lean: G : ℝ → ℝ `Monotone`. Equivalent (restrict to ℝ⁺, take max with 0). MATCH, not formalized.
6. Norm. Tao: H¹_x(Ω). Lean: `hsNorm 1`, weight (1 + modeSq k)^(1/2) per Core, an inhomogeneous H¹ norm; equivalent norms, absorbed by the unspecified G. MATCH up to constants.
7. Period. Tao writes (ℝ/ℤ)³ but defines the Fourier transform with e^{-ik·x}, k ∈ ℤ³ (a 2π-periodic convention); Core is 1-periodic with heat rate 4π²|k|². The two are related by NS scaling x ↦ 2πx; the unspecified G absorbs the constants. SOURCE-CONVENTION FLAG, no statement change.

The easy direction of Theorem 1.4 needs, besides K5 and K7: K5 uniqueness (the restarted solution agrees with the earlier one), K5_maximal_exists, K6 smoothing (the restart datum u(t₀) must be smooth, since the hypothesis is for smooth data), and a bootstrap from an H¹ bound to an H² bound (`SubcriticalBootstrap`, new here): K7 is a blow-up alternative in H²; the bound controls H¹.
-/

set_option maxHeartbeats 400000

open scoped BigOperators Real
open Set OpenObligations.Torus

namespace OpenObligations.Torus.Tao

noncomputable section

/-- Tao 2007 Conjecture 1.1 in Core's solution class: every smooth divergence-free real datum has a global mild H² solution (ν = 1, no mean-zero hypothesis). -/
def Qualitative : Prop :=
  ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u

/-- THE RED NODE. Tao 2007 Conjecture 1.3 (short-term a priori bound) in Core's solution class: a non-decreasing G with ‖u(T)‖_{H¹} ≤ G(‖u₀‖_{H¹}) for all 0 < T ≤ 1 and every mild H² solution on [0,T] from smooth data. -/
def ShortBound : Prop :=
  ∃ G : ℝ → ℝ, Monotone G ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ G (hsNorm 1 u₀)

/-- The same bound stated at every time t ≤ T. -/
def ShortBoundAllTimes : Prop :=
  ∃ G : ℝ → ℝ, Monotone G ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → ∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ G (hsNorm 1 u₀)

/-- A mild solution on [0,T] is a mild solution on every shorter [0,t]. PROVED. -/
theorem mild_restrict {s ν T t : ℝ} {u₀ : Field} {u : ℝ → Field} (h : MildSolution s ν T u₀ u) (ht : t ≤ T) :
    MildSolution s ν t u₀ u where
  initial := h.initial
  inHs := fun τ hτ => h.inHs τ ⟨hτ.1, hτ.2.trans ht⟩
  continuous := fun τ hτ ε hε => by
    obtain ⟨δ, hδ, hc⟩ := h.continuous τ ⟨hτ.1, hτ.2.trans ht⟩ ε hε
    exact ⟨δ, hδ, fun τ' hτ' hd => hc τ' ⟨hτ'.1, hτ'.2.trans ht⟩ hd⟩
  duhamel := fun τ hτ k => h.duhamel τ ⟨hτ.1, hτ.2.trans ht⟩ k

/-- Row 4 of the fidelity table, PROVED: the bound at the final time is the bound at every time. -/
theorem shortBound_iff_allTimes : ShortBound ↔ ShortBoundAllTimes := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨fun x => max (G x) x, fun a b hab => max_le_max (hG hab) hab, fun u₀ hs hd hr T hT hT1 u hu t ht => ?_⟩
    show hsNorm 1 (u t) ≤ max (G (hsNorm 1 u₀)) (hsNorm 1 u₀)
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, hu.initial]; exact le_max_right _ _
    · exact (h u₀ hs hd hr t hpos (ht.2.trans hT1) u (mild_restrict hu ht.2)).trans (le_max_left _ _)
  · rintro ⟨G, hG, h⟩
    exact ⟨G, hG, fun u₀ hs hd hr T hT hT1 u hu => h u₀ hs hd hr T hT hT1 u hu T ⟨hT.le, le_rfl⟩⟩

/-- Row 1: Core's `GlobalRegularityTorus` is for every ν > 0; the red node is at ν = 1. The scaling u(t) = ν w(νt): a viscosity-1 mild solution w on [0, νT'] gives a viscosity-ν mild solution on [0,T'] from ν·w₀. Statement only; a change of variables in the Duhamel integral. -/
def ViscosityScaling : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (w₀ : Field) (w : ℝ → Field) (T' : ℝ), MildSolution 2 1 (ν * T') w₀ w →
    MildSolution 2 ν T' (fun k a => (ν : ℂ) * w₀ k a) (fun t k a => (ν : ℂ) * w (ν * t) k a)

/-- S520, PROVED: Row 1's scaling holds. For T' ≥ 0 it is S487's `mild_scale_up` at s = 2 (`fscale ν w₀` unfolds to the stated function). For T' < 0 the interval [0, T'] is empty, so only `initial` is left. -/
theorem viscosityScaling_holds : ViscosityScaling := by
  intro ν hν w₀ w T' h
  by_cases hT : 0 ≤ T'
  · exact OpenObligations.Torus.Scaling.mild_scale_up 2 ν T' hν hT w₀ w h
  · have hneg : ∀ τ : ℝ, τ ∈ Icc (0 : ℝ) T' → False := fun τ hτ => hT (hτ.1.trans hτ.2)
    exact
      { initial := by
          funext k a
          simp only [mul_zero, h.initial]
        inHs := fun τ hτ => (hneg τ hτ).elim
        continuous := fun τ hτ => (hneg τ hτ).elim
        duhamel := fun τ hτ => (hneg τ hτ).elim }

/-- New dependency: an H¹ bound on [0,T] bootstraps to an H² bound, by a function of T, the H¹ bound M and ‖u₀‖_{H²}. Classical (H¹ is subcritical: sup_t ‖u‖_{H¹} < ∞ is in a Prodi-Serrin class with room). Statement only. -/
def SubcriticalBootstrap : Prop :=
  ∃ Φ : ℝ → ℝ → ℝ → ℝ, ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) T, hsNorm 2 (u t) ≤ Φ T M (hsNorm 2 u₀)

/-! ## S546: the easy direction assembled from CHAOS's own PROVED modules (K5 maximal, K6, K7, Restart; Scaling above)

`SubcriticalBootstrap` above is `∃ Φ` with no monotonicity in `T`. The easy direction needs an H² bound on `[0, T*)` and gets it by applying the
bootstrap on `[0, T]` for every `T < T*`: with an arbitrary Φ that bound may grow as `T → T*`, and restarting does not remove it. The variant below
asks Φ to be non-decreasing in `T` (true of the natural bounds). It is filed BESIDE the original, which is unchanged. -/

def SubcriticalBootstrapMono : Prop :=
  ∃ Φ : ℝ → ℝ → ℝ → ℝ, (∀ M N : ℝ, Monotone (fun T => Φ T M N)) ∧
    ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
      ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ M) →
        ∀ t ∈ Icc (0 : ℝ) T, hsNorm 2 (u t) ≤ Φ T M (hsNorm 2 u₀)

theorem subcriticalBootstrapMono_imp : SubcriticalBootstrapMono → SubcriticalBootstrap :=
  fun ⟨Φ, _, h⟩ => ⟨Φ, h⟩

/-- E1 (born S544): a mild solution from divergence-free data is divergence-free at every time. -/
def DivFreePreserved : Prop :=
  ∀ (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field), MildSolution s ν T u₀ u → DivFree u₀ → ∀ t ∈ Icc (0 : ℝ) T, DivFree (u t)

/-- E2 (born S544): reality is preserved. -/
def RealPreserved : Prop :=
  ∀ (s ν T : ℝ) (u₀ : Field) (u : ℝ → Field), 3 / 2 < s → 0 < ν → MildSolution s ν T u₀ u → IsRealField u₀ → ∀ t ∈ Icc (0 : ℝ) T, IsRealField (u t)

theorem h1_iterate (hDF : DivFreePreserved) (hRe : RealPreserved) (G : ℝ → ℝ) (hGm : Monotone G)
    (hG : ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field,
      MildSolution 2 1 T u₀ u → ∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ G (hsNorm 1 u₀))
    (u₀ : Field) (hs : ∀ r, InHs r u₀) (hd : DivFree u₀) (hr : IsRealField u₀) (Tstar : ENNReal) (u : ℝ → Field)
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → t ≤ n →
      hsNorm 1 (u t) ≤ (fun x => max (G x) x)^[n] (hsNorm 1 u₀) := by
  have hge : ∀ x : ℝ, x ≤ max (G x) x := fun x => le_max_right _ _
  intro n
  induction n with
  | zero =>
    intro t ht0 htT htn
    have ht : t = 0 := le_antisymm (by simpa using htn) ht0
    subst ht
    have hm : MildSolution 2 1 0 u₀ u := hmax.mild 0 le_rfl (by simpa using hmax.pos)
    simp [hm.initial]
  | succ n ih =>
    intro t ht0 htT htn
    by_cases hle : t ≤ n
    · refine (ih t ht0 htT hle).trans ?_
      rw [Function.iterate_succ_apply']
      exact hge _
    · push_neg at hle
      have hnt : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hmild : MildSolution 2 1 t u₀ u := hmax.mild t ht0 htT
      have hnT : ENNReal.ofReal (n : ℝ) < Tstar := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle.le) htT
      have hun : hsNorm 1 (u n) ≤ (fun x => max (G x) x)^[n] (hsNorm 1 u₀) := ih n hnt hnT le_rfl
      have hnmem : (n : ℝ) ∈ Icc (0 : ℝ) t := ⟨hnt, hle.le⟩
      have hsm : ∀ r, InHs r (u n) := by
        intro r
        rcases eq_or_lt_of_le hnt with h0 | hpos
        · rw [← h0, hmild.initial]; exact hs r
        · exact OpenObligations.Torus.Smooth.K6_smoothing 2 1 t (by norm_num) one_pos u₀ u hmild r n ⟨hpos, hle.le⟩
      have hdn : DivFree (u n) := hDF 2 1 t u₀ u hmild hd n hnmem
      have hrn : IsRealField (u n) := hRe 2 1 t u₀ u (by norm_num) one_pos hmild hr n hnmem
      have hrestart : MildSolution 2 1 (t - n) (u n) (fun τ => u (n + τ)) :=
        OpenObligations.Torus.Restart.mild_restart 2 1 t (by norm_num) u₀ u hmild n hnmem
      have ht1 : t - n ≤ 1 := by push_cast at htn; linarith
      have hpos : 0 < t - n := by linarith
      have key := hG (u n) hsm hdn hrn (t - n) hpos ht1 (fun τ => u (n + τ)) hrestart (t - n) ⟨hpos.le, le_rfl⟩
      have e : (n : ℝ) + (t - n) = t := by ring
      have key' : hsNorm 1 (u t) ≤ G (hsNorm 1 (u n)) := by simpa [e] using key
      calc hsNorm 1 (u t) ≤ G (hsNorm 1 (u n)) := key'
        _ ≤ G ((fun x => max (G x) x)^[n] (hsNorm 1 u₀)) := hGm hun
        _ ≤ (fun x => max (G x) x)^[n + 1] (hsNorm 1 u₀) := by
          rw [Function.iterate_succ_apply']; exact le_max_left _ _

theorem hsNormSq_nonneg' (s : ℝ) (u : Field) : 0 ≤ hsNormSq s u :=
  Finset.sum_nonneg fun i _ => tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- THE EASY DIRECTION (monotone-bootstrap form): ShortBound and the monotone bootstrap give Qualitative, from the PROVED maximal solution (K5), blow-up alternative (K7),
smoothing (K6) and restart. `DivFreePreserved` and `RealPreserved` are E1 and E2 (hypotheses here). -/
theorem shortBound_implies_qualitative_mono (hDF : DivFreePreserved) (hRe : RealPreserved) :
    SubcriticalBootstrapMono → ShortBound → Qualitative := by
  rintro ⟨Φ, hΦm, hΦ⟩ hSB u₀ hs hd hr
  obtain ⟨G, hGm, hG⟩ := shortBound_iff_allTimes.mp hSB
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hs 2) hd
  by_cases htop : Tstar = ⊤
  · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  · exfalso
    have hlim := OpenObligations.Torus.Blowup.K7_blowup_alternative 2 1 (by norm_num) one_pos u₀ (hs 2) hd Tstar u hmax htop
    obtain ⟨Ts, hTs⟩ : ∃ Ts : ℝ, Ts = Tstar.toReal := ⟨_, rfl⟩
    rw [← hTs] at hlim
    have hTspos : 0 < Ts := by rw [hTs]; exact ENNReal.toReal_pos hmax.pos.ne' htop
    have hlt : ∀ t : ℝ, t < Ts → ENNReal.ofReal t < Tstar := fun t ht => by
      have : Tstar = ENNReal.ofReal Ts := by rw [hTs]; exact (ENNReal.ofReal_toReal htop).symm
      rw [this]; exact (ENNReal.ofReal_lt_ofReal_iff hTspos).2 ht
    have hH1 := h1_iterate hDF hRe G hGm hG u₀ hs hd hr Tstar u hmax
    obtain ⟨N, hN⟩ := exists_nat_ge Ts
    have hM : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNorm 1 (u t) ≤ (fun x => max (G x) x)^[N] (hsNorm 1 u₀) :=
      fun t ht0 htT => hH1 N t ht0 (hlt t htT) (htT.le.trans hN)
    have hB : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNorm 2 (u t) ≤ Φ Ts ((fun x => max (G x) x)^[N] (hsNorm 1 u₀)) (hsNorm 2 u₀) := by
      intro t ht0 htT
      have hmild := hmax.mild t ht0 (hlt t htT)
      have h2 := hΦ u₀ hs hd hr t ht0 u hmild _ (fun τ hτ => hM τ hτ.1 (lt_of_le_of_lt hτ.2 htT)) t ⟨ht0, le_rfl⟩
      exact h2.trans (hΦm _ _ htT.le)
    have hsq : ∀ t : ℝ, 0 ≤ t → t < Ts → hsNormSq 2 (u t) ≤ (Φ Ts ((fun x => max (G x) x)^[N] (hsNorm 1 u₀)) (hsNorm 2 u₀)) ^ 2 := by
      intro t ht0 htT
      have h1 : Real.sqrt (hsNormSq 2 (u t)) ≤ _ := hB t ht0 htT
      exact (Real.sqrt_le_iff.mp h1).2
    have hev := hlim.eventually (Filter.eventually_gt_atTop ((Φ Ts ((fun x => max (G x) x)^[N] (hsNorm 1 u₀)) (hsNorm 2 u₀)) ^ 2))
    have hIoo : Set.Ioo (0 : ℝ) Ts ∈ nhdsWithin Ts (Set.Iio Ts) := Ioo_mem_nhdsLT hTspos
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Filter.mem_of_superset hIoo (fun x hx => hx) |> fun h => Filter.eventually_of_mem hIoo (fun x hx => hx))).exists
    exact absurd ht1 (not_lt.2 (hsq t ht2.1.le ht2.2))

#print axioms shortBound_implies_qualitative_mono


/-! ## S546: E1 PROVED. Divergence-freeness is preserved along a mild solution.
The Leray projector makes the Duhamel integrand divergence-free pointwise (`leray_div`); `k ·` is a continuous linear functional, so it commutes with the integral when the integrand is
integrable and the integral is 0 when it is not (`intervalIntegral.integral_undef`). Either way `k · (∫ F) = 0`. -/

theorem modeSq_pos' {k : Mode} (hk : k ≠ 0) : 0 < modeSq k := by
  unfold modeSq
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  intro h
  apply hk
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (((k i : ℤ) : ℝ)))).1 h.symm i (Finset.mem_univ i)
  simpa using h2

theorem leray_algebra (a w : Fin 3 → ℂ) (m : ℂ) (hm : m ≠ 0) (hsq : ∑ i, a i * a i = m) :
    ∑ i, a i * (w i - (∑ j, a j * w j) / m * a i) = 0 := by
  have e : ∀ i, a i * (w i - (∑ j, a j * w j) / m * a i) = a i * w i - (∑ j, a j * w j) / m * (a i * a i) := fun i => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
  rw [div_mul_cancel₀ _ hm, sub_self]

theorem leray_div (k : Mode) (w : Vec) : ∑ i, (k i : ℂ) * leray k w i = 0 := by
  by_cases hk : k = 0
  · simp [leray, hk]
  · have hm : (((modeSq k : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (modeSq_pos' hk).ne'
    have hsq : ∑ i, (k i : ℂ) * (k i : ℂ) = ((modeSq k : ℝ) : ℂ) := by
      simp [modeSq, Complex.ofReal_sum, sq]
    simp only [leray, if_neg hk]
    exact leray_algebra (fun i => (k i : ℂ)) w _ hm hsq

theorem leray_field_div (w : Field) (k : Mode) : ∑ i, (k i : ℂ) * lerayField w k i = 0 := leray_div k (w k)

theorem sum_k_integral_zero (k : Mode) (F : ℝ → Vec) (hF : ∀ τ, ∑ i, (k i : ℂ) * F τ i = 0) (a b : ℝ) :
    ∑ i, (k i : ℂ) * (∫ τ in a..b, F τ) i = 0 := by
  let Φ : Vec →L[ℂ] ℂ := ∑ i, (k i : ℂ) • (ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ)
  have hΦ : ∀ v : Vec, Φ v = ∑ i, (k i : ℂ) * v i := by
    intro v; simp [Φ, ContinuousLinearMap.sum_apply]
  have hI : ∑ i, (k i : ℂ) * (∫ τ in a..b, F τ) i = Φ (∫ τ in a..b, F τ) := (hΦ _).symm
  by_cases hint : IntervalIntegrable F MeasureTheory.volume a b
  · have h := Φ.intervalIntegral_comp_comm hint
    rw [hI, ← h]
    simp [hΦ, hF]
  · rw [hI, intervalIntegral.integral_undef hint]
    simp

theorem divFreePreserved_holds : DivFreePreserved := by
  intro s ν T u₀ u hu hd t ht k
  have hdu := hu.duhamel t ht k
  have h1 : ∑ i, (k i : ℂ) * ((heatMult ν t k : ℂ) * u₀ k i) = 0 := by
    have h0 := hd k
    calc ∑ i, (k i : ℂ) * ((heatMult ν t k : ℂ) * u₀ k i) = (heatMult ν t k : ℂ) * ∑ i, (k i : ℂ) * u₀ k i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [h0, mul_zero]
  have hF : ∀ τ, ∑ i, (k i : ℂ) * (fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a : Vec) i = 0 := by
    intro τ
    calc ∑ i, (k i : ℂ) * (fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a : Vec) i
        = (heatMult ν (t - τ) k : ℂ) * ∑ i, (k i : ℂ) * (lerayField (nonlin (u τ))) k i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [leray_field_div, mul_zero]
  have h2 := sum_k_integral_zero k (fun τ => (fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (u τ))) k a : Vec)) hF 0 t
  show ∑ i, (k i : ℂ) * u t k i = 0
  rw [hdu]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  simpa using h2

#print axioms divFreePreserved_holds


/-! ## S546: E2 (reality preserved), batch A: the flip `conjFlip v k a = conj (v (-k) a)` and its symmetries. -/

def conjFlip (v : Field) : Field := fun k a => star (v (-k) a)

theorem modeSq_neg (k : Mode) : modeSq (-k) = modeSq k := by simp [modeSq]
theorem weight_neg (s : ℝ) (k : Mode) : weight s (-k) = weight s k := by simp [weight, modeSq_neg]
theorem heatMult_neg (ν t : ℝ) (k : Mode) : heatMult ν t (-k) = heatMult ν t k := by simp [heatMult, waveSq, modeSq_neg]
theorem conjFlip_conjFlip (v : Field) : conjFlip (conjFlip v) = v := by funext k a; simp [conjFlip]
theorem conjFlip_sub (v w : Field) : conjFlip (v - w) = conjFlip v - conjFlip w := by funext k a; simp [conjFlip]

theorem hsNormSqS_flip (s : ℝ) (f : Mode → ℂ) : hsNormSqS s (fun k => star (f (-k))) = hsNormSqS s f := by
  unfold hsNormSqS
  rw [← (Equiv.neg Mode).tsum_eq (fun k => weight s k ^ 2 * ‖f k‖ ^ 2)]
  exact tsum_congr (fun k => by simp [weight_neg])

theorem inHsS_flip {s : ℝ} {f : Mode → ℂ} (h : InHsS s f) : InHsS s (fun k => star (f (-k))) := by
  unfold InHsS at *
  exact (summable_congr (fun k => by simp [weight_neg])).1 ((Equiv.neg Mode).summable_iff.2 h)

theorem inHs_flip {s : ℝ} {u : Field} (h : InHs s u) : InHs s (conjFlip u) := by
  intro i
  unfold conjFlip
  exact inHsS_flip (f := fun k => u k i) (h i)

theorem hsNormSq_flip (s : ℝ) (u : Field) : hsNormSq s (conjFlip u) = hsNormSq s u := by
  unfold hsNormSq
  exact Finset.sum_congr rfl (fun i _ => hsNormSqS_flip s (fun k => u k i))

theorem leray_flip (k : Mode) (x : Vec) (a : Fin 3) : leray k (fun b => star (x b)) a = star (leray (-k) x a) := by
  by_cases hk : k = 0
  · subst hk; simp [leray]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [leray, if_neg hk, if_neg hk']
    simp [modeSq_neg, star_sub, star_mul', star_sum, Finset.sum_neg_distrib, neg_mul, mul_neg, Complex.star_def]
    try ring

theorem tsum_flip_aux (c : ℂ) (F H : Mode → ℂ) (h : ∀ j, F (-j) = -(starRingEnd ℂ) (H j)) :
    c * ∑' j, F j = -c * ∑' j, (starRingEnd ℂ) (H j) := by
  rw [← (Equiv.neg Mode).tsum_eq F]
  simp only [Equiv.neg_apply, h]
  rw [tsum_neg]
  ring

theorem flip_term_algebra (x : Fin 3 → ℂ) (p q : Fin 3 → ℤ) (y : ℂ) :
    (∑ i, (starRingEnd ℂ) (x i) * ((p i : ℂ) + (q i : ℂ))) * (starRingEnd ℂ) y = -((starRingEnd ℂ) ((∑ i, x i * (-(p i : ℂ) - (q i : ℂ))) * y)) := by
  have hs : ∑ i, x i * (-(p i : ℂ) - (q i : ℂ)) = -∑ i, x i * ((p i : ℂ) + (q i : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, neg_mul, map_neg, map_mul, map_sum]
  simp only [map_mul, map_add, map_intCast]
  ring

theorem nonlin_flip (u : Field) : nonlin (conjFlip u) = conjFlip (nonlin u) := by
  funext k a
  simp only [nonlin, conjFlip, Complex.star_def]
  rw [map_mul, Complex.conj_tsum]
  have hc : (starRingEnd ℂ) (2 * (π : ℂ) * Complex.I) = -(2 * (π : ℂ) * Complex.I) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hc]
  refine tsum_flip_aux _ _ _ (fun j => ?_)
  have a1 : -(-j) = j := neg_neg j
  have a2 : -(k - -j) = -k - j := by abel
  have e1 : ∀ i, (((k - -j) i : ℤ) : ℂ) = (k i : ℂ) + (j i : ℂ) := fun i => by simp
  have e2 : ∀ i, (((-k - j) i : ℤ) : ℂ) = -(k i : ℂ) - (j i : ℂ) := fun i => by simp [sub_eq_add_neg]
  simp only [a1, a2, e1, e2]
  exact flip_term_algebra (u j) k j (u (-k - j) a)


/-! ## batch B: conjugation commutes with the interval integral on Vec; the flipped solution is a mild solution. -/

def conjV : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi (fun i => ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i))

theorem conjV_apply (v : Vec) : conjV v = fun i => star (v i) := by
  funext i; simp [conjV]

theorem conj_integral (F : ℝ → Vec) (a b : ℝ) :
    (fun i => star ((∫ τ in a..b, F τ) i)) = ∫ τ in a..b, (fun i => star (F τ i) : Vec) := by
  by_cases hint : IntervalIntegrable F MeasureTheory.volume a b
  · have h := conjV.intervalIntegral_comp_comm hint
    simp only [conjV_apply] at h
    exact h.symm
  · have hnot : ¬ IntervalIntegrable (fun τ => (fun i => star (F τ i) : Vec)) MeasureTheory.volume a b := by
      intro h'
      apply hint
      have e : (fun τ => conjV (fun i => star (F τ i) : Vec)) = F := by
        funext τ; rw [conjV_apply]; funext i; simp
      have h2 : IntervalIntegrable (fun τ => conjV (fun i => star (F τ i) : Vec)) MeasureTheory.volume a b :=
        ⟨conjV.integrable_comp h'.1, conjV.integrable_comp h'.2⟩
      rw [e] at h2; exact h2
    rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hnot]
    funext i; simp


/-! ## batch C: the flipped solution is a mild solution from the same real datum; uniqueness gives reality. -/

theorem flip_integrand (ν tt : ℝ) (k : Mode) (x : Field) (i : Fin 3) :
    star ((heatMult ν tt (-k) : ℂ) * lerayField (nonlin x) (-k) i) = (heatMult ν tt k : ℂ) * lerayField (nonlin (conjFlip x)) k i := by
  rw [nonlin_flip, heatMult_neg]
  have h : lerayField (conjFlip (nonlin x)) k i = star (lerayField (nonlin x) (-k) i) := leray_flip k (nonlin x (-k)) i
  rw [h, star_mul']
  simp [Complex.star_def, Complex.conj_ofReal]

theorem flip_mild {s ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution s ν T u₀ u) (hr : IsRealField u₀) :
    MildSolution s ν T u₀ (fun t => conjFlip (u t)) where
  initial := by
    show conjFlip (u 0) = u₀
    rw [hu.initial]
    funext k a
    show star (u₀ (-k) a) = u₀ k a
    rw [hr k a, star_star]
  inHs := fun t ht => inHs_flip (hu.inHs t ht)
  continuous := by
    intro t ht ε hε
    obtain ⟨δ, hδ, hc⟩ := hu.continuous t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have h := hc t' ht' hd
    show hsNormSq s (conjFlip (u t') - conjFlip (u t)) < ε
    rw [← conjFlip_sub, hsNormSq_flip]
    exact h
  duhamel := by
    intro t ht k
    have hd := hu.duhamel t ht (-k)
    funext a
    have hA : conjFlip (u t) k a = star (u t (-k) a) := rfl
    rw [hA, hd]
    have hI := congrFun (conj_integral (fun τ => (fun a => (heatMult ν (t - τ) (-k) : ℂ) * (lerayField (nonlin (u τ))) (-k) a : Vec)) 0 t) a
    have hcong : (∫ τ in (0 : ℝ)..t, (fun i => star ((fun a => (heatMult ν (t - τ) (-k) : ℂ) * (lerayField (nonlin (u τ))) (-k) a : Vec) i) : Vec)) =
        ∫ τ in (0 : ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (conjFlip (u τ)))) k a : Vec)) := by
      apply intervalIntegral.integral_congr
      intro τ _
      funext i
      exact flip_integrand ν (t - τ) k (u τ) i
    rw [hcong] at hI
    simp only [Pi.sub_apply, star_sub]
    rw [hI]
    congr 1
    rw [heatMult_neg, star_mul', hr k a]
    simp [Complex.star_def, Complex.conj_ofReal]

theorem realPreserved_holds : RealPreserved := by
  intro s ν T u₀ u hs hν hu hr t ht
  have hf := flip_mild hu hr
  have heq := OpenObligations.Torus.Restart.K5_uniqueness s ν T hs hν u₀ u (fun t => conjFlip (u t)) hu hf t ht
  intro k i
  have h2 := congrFun (congrFun heq (-k)) i
  simpa [conjFlip] using h2

#print axioms realPreserved_holds

#print axioms hsNormSq_flip
#print axioms leray_flip

/-! ## S547: THE MONOTONE BOOTSTRAP FROM CHAOS'S OWN PROVED WITNESS (no envelope needed)
`Bootstrap.subcritical_bootstrap` (proved, OpenObligations/K5/Bootstrap.lean) takes `Φ T M r = r * 2 ^ ⌈T / y ^ 16⌉₊` with `y = min 1 (1 / (1 + 2 c0 |M|))` and `c0` from the proved `bootstrap_step`.
That Φ is explicit, so it is non-decreasing in `T` directly (ceil and powers are monotone). The only change is `|r|` for `r`: they agree for `r = ‖u₀‖_{H²} ≥ 0`, and `|r|` makes the function monotone in `T` for EVERY `r`
(the born `SubcriticalBootstrapMono` quantifies over all of them). The proof below is the original's, copied with that one change; `bootstrap_step` is imported, not reproved. -/

section BootExplicit
open OpenObligations.Torus.Fidelity

def BootPhi (c0 T M r : ℝ) : ℝ := |r| * 2 ^ ⌈T / (min 1 (1 / (1 + 2 * c0 * |M|))) ^ 16⌉₊

theorem bootPhi_mono {c0 : ℝ} (hc0 : 0 < c0) (M r : ℝ) : Monotone (fun T => BootPhi c0 T M r) := by
  intro T₁ T₂ h
  unfold BootPhi
  have hden : 0 < 1 + 2 * c0 * |M| := by positivity
  have hy : 0 < min 1 (1 / (1 + 2 * c0 * |M|)) := lt_min one_pos (one_div_pos.2 hden)
  have hy16 : 0 < (min 1 (1 / (1 + 2 * c0 * |M|))) ^ 16 := pow_pos hy 16
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  exact pow_le_pow_right₀ (by norm_num) (Nat.ceil_mono (by gcongr))

theorem bootPhi_bound : ∃ c0 : ℝ, 0 < c0 ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) T, hsNorm 2 (u t) ≤ BootPhi c0 T M (hsNorm 2 u₀) := by
  obtain ⟨c0, hc0, hstep⟩ := OpenObligations.Torus.Bootstrap.bootstrap_step 1 one_pos
  refine ⟨c0, hc0, fun u₀ _ _ _ T hT u hu M hbd t ht => ?_⟩
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hbd 0 ⟨le_rfl, hT⟩)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min 1 (1 / (1 + 2 * c0 * |M|)) := ⟨_, rfl⟩
  have hr : |hsNorm 2 u₀| = hsNorm 2 u₀ := abs_of_nonneg (Real.sqrt_nonneg _)
  unfold BootPhi
  rw [← hy, hr]
  have habs : |M| = M := abs_of_nonneg hM0
  have hden : 0 < 1 + 2 * c0 * |M| := by rw [habs]; positivity
  have hy0 : 0 < y := by rw [hy]; exact lt_min one_pos (one_div_pos.2 hden)
  have hy1 : y ≤ 1 := by rw [hy]; exact min_le_left _ _
  have hsm : c0 * M * y ≤ 1 / 2 := by
    have hyle : y ≤ 1 / (1 + 2 * c0 * M) := by rw [hy, habs]; exact min_le_right _ _
    have hx : 0 ≤ c0 * M := by positivity
    calc c0 * M * y ≤ c0 * M * (1 / (1 + 2 * c0 * M)) := mul_le_mul_of_nonneg_left hyle hx
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by rw [habs] at hden; exact hden) (by norm_num)]
          nlinarith
  have hy16 : 0 < y ^ 16 := pow_pos hy0 16
  have key : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, t ≤ n * y ^ 16 → hsNormSq 2 (u t) ≤ 4 ^ n * hsNormSq 2 u₀ := by
    intro n
    induction n with
    | zero =>
      intro t ht h0
      have : t = 0 := le_antisymm (by simpa using h0) ht.1
      subst this
      rw [hu.initial]; simp
    | succ n ih =>
      intro t ht hle
      by_cases htn : t ≤ n * y ^ 16
      · calc hsNormSq 2 (u t) ≤ 4 ^ n * hsNormSq 2 u₀ := ih t ht htn
          _ ≤ 4 ^ (n + 1) * hsNormSq 2 u₀ := by
              rw [pow_succ]
              nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n) (hsNormSq_nn 2 u₀)]
      · push_neg at htn
        have haT : (n : ℝ) * y ^ 16 ∈ Icc (0 : ℝ) T := ⟨by positivity, by linarith [ht.2]⟩
        have h1 := hstep T M u₀ u hM0 hu hbd y hy0 hy1 hsm ((n : ℝ) * y ^ 16) haT t ⟨htn.le, ht.2⟩
          (by push_cast at hle; linarith)
        have h2 := ih ((n : ℝ) * y ^ 16) haT le_rfl
        calc hsNormSq 2 (u t) ≤ 4 * hsNormSq 2 (u ((n : ℝ) * y ^ 16)) := h1
          _ ≤ 4 * (4 ^ n * hsNormSq 2 u₀) := by linarith
          _ = 4 ^ (n + 1) * hsNormSq 2 u₀ := by ring
  have hn : T ≤ (⌈T / y ^ 16⌉₊ : ℝ) * y ^ 16 := by
    have := Nat.le_ceil (T / y ^ 16)
    rwa [div_le_iff₀ hy16] at this
  have hbound := key ⌈T / y ^ 16⌉₊ t ht (ht.2.trans hn)
  have e4 : (4 : ℝ) ^ ⌈T / y ^ 16⌉₊ = (2 ^ ⌈T / y ^ 16⌉₊) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e4] at hbound
  unfold hsNorm
  calc Real.sqrt (hsNormSq 2 (u t)) ≤ Real.sqrt ((2 ^ ⌈T / y ^ 16⌉₊) ^ 2 * hsNormSq 2 u₀) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (hsNormSq 2 u₀) * 2 ^ ⌈T / y ^ 16⌉₊ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by norm_num) _)]; ring

theorem subcriticalBootstrapMono_holds : SubcriticalBootstrapMono := by
  obtain ⟨c0, hc0, h⟩ := bootPhi_bound
  exact ⟨BootPhi c0, fun M N => bootPhi_mono hc0 M N, h⟩
end BootExplicit

/-- ShortBound gives Qualitative, with NO bootstrap hypothesis: the monotone bootstrap is proved above from CHAOS's own proved witness; E1 and E2 are proved; K5-maximal, K6, K7 and Restart are the proved modules. -/
theorem qualitative_of_shortBound : ShortBound → Qualitative :=
  shortBound_implies_qualitative_mono divFreePreserved_holds realPreserved_holds subcriticalBootstrapMono_holds

-- R112: three declarations of the accepted source are not part of this release: `shortBound_implies_qualitative`, `qualitative_implies_core_global` and the composite
-- `shortBound_implies_core_global`. The ECR statement battery flagged the first two (each carries a hypothesis its proof does not use, so the statement can be strengthened)
-- and the third only composed them. See docs/SOURCE_CHANGES.md. The single headline result of this release is `core_global_of_shortBound`.


/-- (B)'s Core-side statement, with ShortBound the ONLY hypothesis: the scaling and the easy direction are proved. -/
theorem core_global_of_shortBound : ShortBound → GlobalRegularityTorus :=
  fun hSB => OpenObligations.Torus.Scaling.qualitative_implies_core_global (qualitative_of_shortBound hSB)

#print axioms bootPhi_mono
#print axioms subcriticalBootstrapMono_holds
#print axioms core_global_of_shortBound
#print axioms mild_restrict
#print axioms viscosityScaling_holds
#print axioms shortBound_iff_allTimes

end

end OpenObligations.Torus.Tao
