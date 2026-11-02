import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import OpenObligations.K5.NC
import OpenObligations.K5.Uniq
import OpenObligations.K5.Restart
import OpenObligations.K5.HeatCont
import OpenObligations.K5.K5c
import OpenObligations.K5.Smooth
import OpenObligations.K5.Lowreg

/-!
# The subcritical bootstrap (S501, Stream A): an H¹ bound on `[0,T]` gives an explicit H² bound.

The statement is Tao.lean's `SubcriticalBootstrap` verbatim (ν = 1, Core's `MildSolution 2 1`).
Route (no H¹ local theory, no uniqueness, no singular Gronwall):
* `Lowreg.lowreg_product` (σ = 1/8): `‖(u·∇)u‖²_{H^{1/8}} ≤ CP ‖u‖²_{H¹} ‖u‖²_{H²} ≤ CP M² ‖u‖²_{H²}`;
* `Smooth.duhamel_gain` (σ = 1/8, θ = 7/8): the Duhamel integral lands in `H^(1/8 + 1 + 7/8) = H²` with time factor `t + ν^(-15/16) 16 t^(1/16)`;
* one restarted step on `[a, a + y¹⁶]`: with `Q = sup ‖u‖²_{H²}` there, `Q ≤ 2‖u(a)‖² + (c0 M y)² · 2Q ≤ 2‖u(a)‖² + Q/2`, so `Q ≤ 4‖u(a)‖²`, absorbed because `Q` is finite (continuity on a compact interval);
* induction over `n` fixed-length steps: `‖u(t)‖²_{H²} ≤ 4ⁿ ‖u₀‖²_{H²}` for `t ≤ n y¹⁶`.
-/

set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open OpenObligations.Torus.Uniq (duhamelOf)

namespace OpenObligations.Torus.Bootstrap

lemma E_le (ν y t : ℝ) (hν : 0 < ν) (hy0 : 0 < y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ y ^ 16) :
    t + ν ^ (-((1 + 7 / 8 : ℝ) / 2)) * (t ^ (1 - (1 + 7 / 8 : ℝ) / 2) / (1 - (1 + 7 / 8 : ℝ) / 2)) ≤
      (1 + 16 * ν ^ (-(15 / 16 : ℝ))) * y := by
  have e1 : (1 + 7 / 8 : ℝ) / 2 = 15 / 16 := by norm_num
  have e2 : (1 - (15 / 16 : ℝ)) = 1 / 16 := by norm_num
  rw [e1, e2]
  have hy16 : y ^ 16 ≤ y := pow_le_of_le_one hy0.le hy1 (by norm_num)
  have h1 : t ≤ y := ht.trans hy16
  have h2 : t ^ (1 / 16 : ℝ) ≤ y := by
    calc t ^ (1 / 16 : ℝ) ≤ (y ^ 16) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow ht0 ht (by norm_num)
      _ = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hw : 0 ≤ ν ^ (-(15 / 16 : ℝ)) := Real.rpow_nonneg hν.le _
  have h3 : t ^ (1 / 16 : ℝ) / (1 / 16) = 16 * t ^ (1 / 16 : ℝ) := by field_simp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem bootstrap_step (ν : ℝ) (hν : 0 < ν) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (T M : ℝ) (u₀ : Field) (u : ℝ → Field), 0 ≤ M →
      MildSolution 2 ν T u₀ u → (∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ M) →
      ∀ y : ℝ, 0 < y → y ≤ 1 → c0 * M * y ≤ 1 / 2 →
        ∀ a ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc a T, t - a ≤ y ^ 16 → hsNormSq 2 (u t) ≤ 4 * hsNormSq 2 (u a) := by
  obtain ⟨CG, hCG, hG⟩ := Smooth.duhamel_gain (1 / 8) (7 / 8) ν (by norm_num) (by norm_num) hν
  obtain ⟨CP, hCP, hP⟩ := Lowreg.lowreg_product (1 / 8) (by norm_num) (by norm_num)
  have hw : 0 ≤ ν ^ (-(15 / 16 : ℝ)) := Real.rpow_nonneg hν.le _
  refine ⟨Real.sqrt CG * Real.sqrt CP * (1 + 16 * ν ^ (-(15 / 16 : ℝ))),
    mul_pos (mul_pos (Real.sqrt_pos.2 hCG) (Real.sqrt_pos.2 hCP)) (by linarith), fun T M u₀ u hM hu hbd y hy0 hy1 hsmall a ha t ht htay => ?_⟩
  have hrest := Restart.mild_restart 2 ν T (by norm_num) u₀ u hu a ha
  obtain ⟨M2, hM20, hM2⟩ := Uniq.bounded_on_Icc 2 T u hu.inHs hu.continuous
  have hτ1 : 0 ≤ t - a := sub_nonneg.2 ht.1
  let S : Set ℝ := (fun s => hsNormSq 2 (u (a + s))) '' Icc 0 (t - a)
  have hSne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, hτ1⟩, rfl⟩⟩
  have hbdS : BddAbove S := ⟨M2 ^ 2, by
    rintro y' ⟨s, hs, rfl⟩
    exact hM2 (a + s) ⟨by linarith [ha.1, hs.1], by linarith [hs.2, ht.2]⟩⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = sSup S := ⟨_, rfl⟩
  have hfQ : ∀ s ∈ Icc (0 : ℝ) (t - a), hsNormSq 2 (u (a + s)) ≤ Q := fun s hs => hQ ▸ le_csSup hbdS ⟨s, hs, rfl⟩
  have hQ0 : 0 ≤ Q := (hsNormSq_nn 2 _).trans (hfQ 0 ⟨le_rfl, hτ1⟩)
  have hkey : ∀ s ∈ Icc (0 : ℝ) (t - a), hsNormSq 2 (u (a + s)) ≤ 2 * hsNormSq 2 (u a) + Q / 2 := by
    intro s hs
    have hsT : s ≤ T - a := by linarith [hs.2, ht.2]
    have hmem : s ∈ Icc (0 : ℝ) (T - a) := ⟨hs.1, hsT⟩
    have hdu : u (a + s) = heat ν s (u a) - duhamelOf ν s (K5c.Gf (fun τ => u (a + τ))) := by
      funext k
      exact hrest.duhamel s hmem k
    have hB0 : 0 ≤ Real.sqrt CP * M * Real.sqrt Q := by positivity
    have hGb : ∀ τ ∈ Icc (0 : ℝ) s, InHs (1 / 8) (K5c.Gf (fun τ => u (a + τ)) τ) ∧
        hsNormSq (1 / 8) (K5c.Gf (fun τ => u (a + τ)) τ) ≤ (Real.sqrt CP * M * Real.sqrt Q) ^ 2 := by
      intro τ hτ
      have hτm : a + τ ∈ Icc (0 : ℝ) T := ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2, hs.2, ht.2]⟩
      have h2 : InHs 2 (u (a + τ)) := hu.inHs (a + τ) hτm
      have h1 : InHs 1 (u (a + τ)) := Smooth.inHs_mono (by norm_num) h2
      obtain ⟨hI, hN⟩ := hP (u (a + τ)) (u (a + τ)) h1 h2
      rw [NC.nonlin2_self] at hI hN
      refine ⟨hI, hN.trans ?_⟩
      have hH1 : hsNormSq 1 (u (a + τ)) ≤ M ^ 2 := by
        have hb := hbd (a + τ) hτm
        have hn := hsNormSq_nn 1 (u (a + τ))
        have : Real.sqrt (hsNormSq 1 (u (a + τ))) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
        rwa [Real.sq_sqrt hn] at this
      have hH2 := hfQ τ ⟨hτ.1, by linarith [hτ.2, hs.2]⟩
      have hn2 := hsNormSq_nn 2 (u (a + τ))
      have hn1 := hsNormSq_nn 1 (u (a + τ))
      have e : (Real.sqrt CP * M * Real.sqrt Q) ^ 2 = CP * M ^ 2 * Q := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCP.le, Real.sq_sqrt hQ0]
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH1 hCP.le) hH2 hn2 (by positivity)
    obtain ⟨hDI, hDn⟩ := hG (K5c.Gf (fun τ => u (a + τ))) s (Real.sqrt CP * M * Real.sqrt Q) hs.1 hB0 hGb
    have e : (1 / 8 : ℝ) + (1 + 7 / 8) = 2 := by norm_num
    rw [e] at hDI hDn
    have hEs := E_le ν y s hν hy0 hy1 hs.1 (le_trans (by linarith [hs.2]) htay)
    have hE0 : 0 ≤ s + ν ^ (-((1 + 7 / 8 : ℝ) / 2)) * (s ^ (1 - (1 + 7 / 8 : ℝ) / 2) / (1 - (1 + 7 / 8 : ℝ) / 2)) := by
      have h1 : 0 ≤ ν ^ (-((1 + 7 / 8 : ℝ) / 2)) := Real.rpow_nonneg hν.le _
      have h2 : 0 ≤ s ^ (1 - (1 + 7 / 8 : ℝ) / 2) / (1 - (1 + 7 / 8 : ℝ) / 2) :=
        div_nonneg (Real.rpow_nonneg hs.1 _) (by norm_num)
      have := hs.1
      positivity
    have hDn2 : hsNormSq 2 (duhamelOf ν s (K5c.Gf (fun τ => u (a + τ)))) ≤
        (Real.sqrt CG * (Real.sqrt CP * M * Real.sqrt Q) * ((1 + 16 * ν ^ (-(15 / 16 : ℝ))) * y)) ^ 2 := by
      refine hDn.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_left hEs (by positivity)
    have hc0y : 0 ≤ Real.sqrt CG * Real.sqrt CP * (1 + 16 * ν ^ (-(15 / 16 : ℝ))) * M * y := by positivity
    have hsq : (Real.sqrt CG * Real.sqrt CP * (1 + 16 * ν ^ (-(15 / 16 : ℝ))) * M * y) ^ 2 ≤ 1 / 4 := by nlinarith
    have hDQ : hsNormSq 2 (duhamelOf ν s (K5c.Gf (fun τ => u (a + τ)))) ≤ Q / 4 := by
      have e2 : (Real.sqrt CG * (Real.sqrt CP * M * Real.sqrt Q) * ((1 + 16 * ν ^ (-(15 / 16 : ℝ))) * y)) ^ 2 =
          (Real.sqrt CG * Real.sqrt CP * (1 + 16 * ν ^ (-(15 / 16 : ℝ))) * M * y) ^ 2 * Q := by
        have : Real.sqrt CG * (Real.sqrt CP * M * Real.sqrt Q) * ((1 + 16 * ν ^ (-(15 / 16 : ℝ))) * y) =
            (Real.sqrt CG * Real.sqrt CP * (1 + 16 * ν ^ (-(15 / 16 : ℝ))) * M * y) * Real.sqrt Q := by ring
        rw [this, mul_pow, Real.sq_sqrt hQ0]
      rw [e2] at hDn2
      nlinarith [hDn2, hsq, hQ0]
    obtain ⟨hHI, hHn⟩ := HeatCont.heat_contract 2 ν s hν hs.1 (u a) (hu.inHs a ha)
    rw [hdu]
    have := OpenObligations.Torus.Uniq.hsNormSq_sub_le hHI hDI
    linarith
  have hQle : Q ≤ 2 * hsNormSq 2 (u a) + Q / 2 := by
    rw [hQ]
    refine csSup_le hSne ?_
    rintro y' ⟨s, hs, rfl⟩
    have := hkey s hs
    rw [← hQ] at *
    exact this
  have h4 : Q ≤ 4 * hsNormSq 2 (u a) := by linarith
  have hfin := hfQ (t - a) ⟨hτ1, le_rfl⟩
  have e : a + (t - a) = t := by ring
  rw [e] at hfin
  exact hfin.trans h4

/-- Tao.lean's `SubcriticalBootstrap`, verbatim. -/
def SubcriticalBootstrap : Prop :=
  ∃ Φ : ℝ → ℝ → ℝ → ℝ, ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) T, hsNorm 1 (u t) ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) T, hsNorm 2 (u t) ≤ Φ T M (hsNorm 2 u₀)

theorem subcritical_bootstrap : SubcriticalBootstrap := by
  obtain ⟨c0, hc0, hstep⟩ := bootstrap_step 1 one_pos
  refine ⟨fun T M r => r * 2 ^ ⌈T / (min 1 (1 / (1 + 2 * c0 * |M|))) ^ 16⌉₊, fun u₀ _ _ _ T hT u hu M hbd t ht => ?_⟩
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hbd 0 ⟨le_rfl, hT⟩)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min 1 (1 / (1 + 2 * c0 * |M|)) := ⟨_, rfl⟩
  beta_reduce
  rw [← hy]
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

#print axioms bootstrap_step
#print axioms subcritical_bootstrap

end OpenObligations.Torus.Bootstrap
