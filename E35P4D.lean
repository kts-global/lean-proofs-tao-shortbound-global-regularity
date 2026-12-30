import Mathlib
import OpenObligations.Torus.Core
import OpenObligations.K5.Fidelity
import E35P3Joint
import E35P4B
import E35P4C

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open Set Filter Topology OpenObligations.Torus OpenObligations.Torus.Fidelity
open E35P4B (Ex expk norm_expk)
open E35P4C (RD Fs dsp ev rd_dsp Fs_summable Fs_summable_norm rd_neg_summable)

namespace E35P4D

noncomputable section

def RDF (w : Field) : Prop := ∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Mode, weight q j * Acomp w j ≤ C

lemma rd_comp {w : Field} (h : RDF w) (a : Fin 3) : RD (fun k => w k a) := by
  intro q
  obtain ⟨C, hC0, hC⟩ := h q
  refine ⟨C, hC0, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_left (E35P3N.single_le_acomp w k a) (OpenObligations.Torus.K5.Closed.weight_nn _ _)).trans (hC k)

lemma expk_add (j l : Mode) (x : Ex) : expk (j + l) x = expk j x * expk l x := by
  unfold expk
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

lemma rd_bdd {f : Mode → ℂ} (hf : RD f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖f k‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf 0
  refine ⟨C, hC0, fun k => ?_⟩
  have := hC k
  rwa [weight_zero, one_mul] at this

lemma conv_summable {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (k : Mode) : Summable (fun j => f j * g (k - j)) := by
  obtain ⟨C, hC0, hC⟩ := rd_bdd hg
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) ((rd_neg_summable hf).mul_right C))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma prod_summable {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (x : Ex) :
    Summable (fun p : Mode × Mode => f p.1 * g (p.2 - p.1) * expk p.2 x) := by
  have hF : Summable (fun j => ‖f j * expk j x‖) := Fs_summable_norm hf x
  have hG : Summable (fun j => ‖g j * expk j x‖) := Fs_summable_norm hg x
  let e : (Mode × Mode) ≃ (Mode × Mode) := (Equiv.refl Mode).prodShear (fun j => Equiv.addLeft j)
  let H : Mode × Mode → ℂ := fun p => (f p.1 * expk p.1 x) * (g p.2 * expk p.2 x)
  let H' : Mode × Mode → ℂ := fun p => f p.1 * g (p.2 - p.1) * expk p.2 x
  have hHe : ∀ p, H p = H' (e p) := by
    intro p
    obtain ⟨j, l⟩ := p
    simp only [H, H', e, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addLeft]
    rw [show j + l - j = l by abel, expk_add]
    ring
  have hHs : Summable H := (hF.mul_norm hG).of_norm
  have : Summable (H' ∘ e) := hHs.congr (fun p => hHe p)
  exact (e.summable_iff).1 this

lemma conv_series_summable {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (x : Ex) :
    Summable (fun k => conv f g k * expk k x) := by
  have hsw := ((Equiv.prodComm Mode Mode).summable_iff.2 (prod_summable hf hg x)).prod
  refine hsw.congr (fun k => ?_)
  simp only [Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk]
  unfold conv
  rw [tsum_mul_right]

theorem Fs_mul {f g : Mode → ℂ} (hf : RD f) (hg : RD g) (x : Ex) :
    Fs f x * Fs g x = Fs (conv f g) x := by
  have hF : Summable (fun j => ‖f j * expk j x‖) := Fs_summable_norm hf x
  have hG : Summable (fun j => ‖g j * expk j x‖) := Fs_summable_norm hg x
  have h1 := tsum_mul_tsum_of_summable_norm hF hG
  unfold Fs
  rw [h1]
  let e : (Mode × Mode) ≃ (Mode × Mode) := (Equiv.refl Mode).prodShear (fun j => Equiv.addLeft j)
  let H : Mode × Mode → ℂ := fun p => (f p.1 * expk p.1 x) * (g p.2 * expk p.2 x)
  let H' : Mode × Mode → ℂ := fun p => f p.1 * g (p.2 - p.1) * expk p.2 x
  have hHe : ∀ p, H p = H' (e p) := by
    intro p
    obtain ⟨j, l⟩ := p
    simp only [H, H', e, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addLeft]
    rw [show j + l - j = l by abel, expk_add]
    ring
  have hH's : Summable H' := prod_summable hf hg x
  have h2 : ∑' p, H p = ∑' p, H' p := by
    rw [show (∑' p, H p) = ∑' p, H' (e p) from tsum_congr hHe]
    exact e.tsum_eq H'
  rw [h2]
  have hsw : Summable (H' ∘ Prod.swap) := (Equiv.prodComm Mode Mode).summable_iff.2 hH's
  have h3 : ∑' p, H' p = ∑' p, (H' ∘ Prod.swap) p := (Equiv.prodComm Mode Mode).tsum_eq H' |>.symm
  rw [h3, Summable.tsum_prod hsw]
  refine tsum_congr (fun k => ?_)
  simp only [Function.comp, Prod.swap_prod_mk, H']
  unfold conv
  rw [tsum_mul_right]

theorem Fs_finsum {ι : Type*} (S : Finset ι) (g : ι → Mode → ℂ) (x : Ex)
    (hg : ∀ i ∈ S, Summable (fun k => g i k * expk k x)) :
    ∑' k, (∑ i ∈ S, g i k) * expk k x = ∑ i ∈ S, ∑' k, g i k * expk k x := by
  rw [← Summable.tsum_finsetSum hg]
  refine tsum_congr (fun k => ?_)
  rw [Finset.sum_mul]

lemma conv_sum_eq {w : Field} (hw : RDF w) (a : Fin 3) (k : Mode) :
    ∑ i, conv (fun k => w k i) (dsp (ev i) (fun k => w k a)) k = nonlin w k a := by
  have hwi : ∀ i, RD (fun k => w k i) := fun i => rd_comp hw i
  have hda : ∀ i, RD (dsp (ev i) (fun k => w k a)) := fun i => rd_dsp (rd_comp hw a) _
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Summable (fun j => w j i * dsp (ev i) (fun k => w k a) (k - j)) :=
    fun i _ => conv_summable (hwi i) (hda i) k
  have h := Summable.tsum_finsetSum hs
  show ∑ i, ∑' j, w j i * dsp (ev i) (fun k => w k a) (k - j) = _
  rw [← h]
  unfold nonlin
  rw [← tsum_mul_left]
  refine tsum_congr (fun j => ?_)
  simp only [dsp, E35P4C.sum_ev]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem advect_series {w : Field} (hw : RDF w) (a : Fin 3) (x : Ex) :
    ∑ i, Fs (fun k => w k i) x * Fs (dsp (ev i) (fun k => w k a)) x = Fs (fun k => nonlin w k a) x := by
  have hwi : ∀ i, RD (fun k => w k i) := fun i => rd_comp hw i
  have hda : ∀ i, RD (dsp (ev i) (fun k => w k a)) := fun i => rd_dsp (rd_comp hw a) _
  have h1 : ∀ i, Fs (fun k => w k i) x * Fs (dsp (ev i) (fun k => w k a)) x =
      Fs (conv (fun k => w k i) (dsp (ev i) (fun k => w k a))) x := fun i => Fs_mul (hwi i) (hda i) x
  simp only [h1]
  unfold Fs
  refine (Fs_finsum Finset.univ (fun i k => conv (fun k => w k i) (dsp (ev i) (fun k => w k a)) k) x
    (fun i _ => conv_series_summable (hwi i) (hda i) x)).symm.trans ?_
  refine tsum_congr (fun k => ?_)
  rw [conv_sum_eq hw a k]

#print axioms Fs_mul
#print axioms conv_series_summable
#print axioms Fs_finsum
#print axioms advect_series

end

end E35P4D
