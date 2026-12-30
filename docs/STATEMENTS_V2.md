# Version 0.2.0 statements

Navier-Stokes Statements A and B remain open. Nothing here proves either one. ShortBound is also open.

Encodings: `StatementA`, `StatementB`, `SolTorus` and `SolR3` are in `ClayStatement/Fefferman.lean`. No independent specialist has reviewed that they match Fefferman's prose, and there has been no external peer review.

## Target definitions
```lean
def StatementA : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : E3 → E3,
    SmoothDivFree u0 → Decay u0 → SolR3 ν u0 zeroForce

def StatementB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u0 : E3 → E3,
    SmoothDivFree u0 → PeriodicDatum u0 → SolTorus ν u0 zeroForce

def SolTorus (ν : ℝ) (u0 : E3 → E3) (f : ℝ → E3 → E3) : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
    NSEq ν u p f ∧ DivFree u ∧ Initial u u0 ∧
    PeriodicField u ∧ PeriodicField p ∧ SmoothHalf u ∧ SmoothHalf p

def SolR3 (ν : ℝ) (u0 : E3 → E3) (f : ℝ → E3 → E3) : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
    NSEq ν u p f ∧ DivFree u ∧ Initial u u0 ∧
    SmoothHalf u ∧ SmoothHalf p ∧ FiniteEnergy u

def GlobalRegularityTorus : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → u₀ 0 = 0 → IsRealField u₀ →
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u

def ShortBound : Prop :=
  ∃ G : ℝ → ℝ, Monotone G ∧ ∀ u₀ : Field, (∀ r, InHs r u₀) → DivFree u₀ → IsRealField u₀ →
    ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ u : ℝ → Field, MildSolution 2 1 T u₀ u → hsNorm 1 (u T) ≤ G (hsNorm 1 u₀)

```

## Equivalences (these do not prove either side)

### `Jacobs.Geometry.Classical.statementB_iff_shortBound`
Module `E37P38_Classical_v3`
```lean
theorem statementB_iff_shortBound : Clay.NavierStokes.StatementB ↔ OpenObligations.Torus.Tao.ShortBound
```

### `Jacobs.Geometry.Classical.statementB_iff_globalRegularity`
Module `E37P38_Classical_v3`
```lean
theorem statementB_iff_globalRegularity : Clay.NavierStokes.StatementB ↔ GlobalRegularityTorus
```

### `Jacobs.Geometry.Classical.statementB_iff_periodicGradientControl`
Module `E37P38_Classical_v3`
```lean
theorem statementB_iff_periodicGradientControl :
    Clay.NavierStokes.StatementB ↔ Jacobs.Geometry.Continuation.PeriodicGradientControl
```

### `Jacobs.Geometry.Classical.statementB_iff_windowBoundLog`
Module `E37P38_Classical_v3`
```lean
theorem statementB_iff_windowBoundLog : Clay.NavierStokes.StatementB ↔ ReviewP23.WindowBoundLog
```

### `Jacobs.Geometry.Converse.shortBound_iff_globalRegularity`
Module `E37P37_Converse_v2`
```lean
theorem shortBound_iff_globalRegularity :
    OpenObligations.Torus.Tao.ShortBound ↔ GlobalRegularityTorus
```

### `OpenObligations.Torus.Tao.core_global_of_shortBound`
Module `TaoShortBound.Tao_S547_filled`
```lean
theorem core_global_of_shortBound : ShortBound → GlobalRegularityTorus
```

### `OpenObligations.Torus.Tao.shortBound_iff_allTimes`
Module `TaoShortBound.Tao_S547_filled`
```lean
theorem shortBound_iff_allTimes : ShortBound ↔ ShortBoundAllTimes
```

### `OpenObligations.Torus.Tao.qualitative_of_shortBound`
Module `TaoShortBound.Tao_S547_filled`
```lean
theorem qualitative_of_shortBound : ShortBound → Qualitative
```

### `ReviewP23.shortBound_iff_window_log`
Module `Review_LogWindow`
```lean
theorem shortBound_iff_window_log : OpenObligations.Torus.Tao.ShortBound ↔ WindowBoundLog
```

## Restricted Statement B (periodic data satisfying the stated hypothesis)

### `E37P20.physical_of_region`
Module `E37P20_Physical_v1`
```lean
theorem physical_of_region {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (hsmall : eng (coeff (E34P4.shiftMean c3)) * gradSq (coeff (E34P4.shiftMean c3))
      ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `E37P21.region_physical`
Module `E37P21_Physical_v3`
```lean
theorem region_physical {ν : ℝ} (hν : 0 < ν) (c : E3 → E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c) (h2 : Clay.NavierStokes.PeriodicDatum c)
    (hsmall : physE c * physG c ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Centred.solTorus_sharp`
Module `E37P29_Torus_v1`
```lean
theorem solTorus_sharp {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (hsmall : eng (coeff (E34P4.shiftMean c3)) * gradSq (coeff (E34P4.shiftMean c3))
      ≤ 512 / 3 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Middle.solTorus_of_midControlled`
Module `E37P34_Physical_v1`
```lean
theorem solTorus_of_midControlled {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (D : Data (coeff (E34P4.shiftMean c3))) (h : MidControlled ν (coeff (E34P4.shiftMean c3))) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Middle.solTorus_of_shear`
Module `E37P34_Physical_v1`
```lean
theorem solTorus_of_shear {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    {S R : Finset Mode} {V w : Mode → ℂ} (h : Shear S R V w) (e : coeff (E34P4.shiftMean c3) = shearD V w) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Middle.solTorus_synth_shear`
Module `E37P34_Synth_v1`
```lean
theorem solTorus_synth_shear {ν : ℝ} (hν : 0 < ν) {S R : Finset Mode} {V w : Mode → ℂ} (h : Shear S R V w) :
    Clay.NavierStokes.SolTorus ν (synth (shearD V w)) Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Middle.solTorus_example`
Module `E37P34_Synth_v1`
```lean
theorem solTorus_example {ν : ℝ} (hν : 0 < ν) (A B : ℝ) :
    Clay.NavierStokes.SolTorus ν (synth (shearD (exV A) (exW B))) Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Near.solTorus_near`
Module `E37P35_Near_v2`
```lean
theorem solTorus_near {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (D : Data (coeff (E34P4.shiftMean c3)))
    (small : gradSq (coeff (E34P4.shiftMean c3) - zav (coeff (E34P4.shiftMean c3)))
        * Real.exp (Kb ν (gradSq (zav (coeff (E34P4.shiftMean c3))))) < π ^ 2 * ν ^ 2) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Near.solTorus_synth_near`
Module `E37P35_Near_v2`
```lean
theorem solTorus_synth_near {ν : ℝ} (hν : 0 < ν) (D : Data u₀) (Da : Data a) (pl : Planar a)
    (small : gradSq (u₀ - a) * Real.exp (Kb ν (gradSq a)) < π ^ 2 * ν ^ 2) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Near.solTorus_synth_planar`
Module `E37P35_Planar2D_v2`
```lean
theorem solTorus_synth_planar (hν : 0 < ν) (D : Data a) (pl : Planar a) :
    Clay.NavierStokes.SolTorus ν (synth a) Clay.NavierStokes.zeroForce
```

## Restricted Statement A (whole-space data satisfying the stated hypothesis)

### `E37P22.solR3_compact`
Module `E37P22_Data_v2`
```lean
theorem solR3_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (144 * π^2) * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce
```

### `E37P22.solR3_strict`
Module `E37P22_Data_v2`
```lean
theorem solR3_strict {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (c0 : E → E) (h : SmoothDivFree c0)
    (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0) (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 144 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce
```

### `E37P22.solR3_decay`
Module `E37P22_Decay_v2`
```lean
theorem solR3_decay {ν : ℝ} (hν : 0 < ν) (c0 : E → E) (h : SmoothDivFree c0) (hd : Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 144 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce
```

### `E37P22.nonzero_solution`
Module `E37P22_Data_v2`
```lean
theorem nonzero_solution {ν : ℝ} (hν : 0 < ν) : ∃ c0 : E → E, (∃ x, c0 x ≠ 0) ∧ SmoothDivFree c0 ∧
    Clay.NavierStokes.Decay c0 ∧ Clay.NavierStokes.SolR3 ν c0 zeroForce
```

### `Jacobs.Geometry.Whole.solR3_old_boundary`
Module `E37P29_Boundary_v1`
```lean
theorem solR3_old_boundary {ν : ℝ} (hν : 0 < ν) (c0 : E37P22.E → E37P22.E)
    (h : Clay.NavierStokes.SmoothDivFree c0) (hd : Clay.NavierStokes.Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ 144 * π ^ 2 * ν ^ 4) :
    Clay.NavierStokes.SolR3 ν c0 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Whole.solR3_compact`
Module `E37P29_Whole_v4`
```lean
theorem solR3_compact {ν θ R : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (c0 : E → E)
    (h : SmoothDivFree c0) (hsupp : ∀ x, R ≤ ‖x‖ → c0 x = 0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 ≤ θ^4 * (512 / 3 * π^2) * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce
```

### `Jacobs.Geometry.Whole.solR3_sharp`
Module `E37P29_Whole_v4`
```lean
theorem solR3_sharp {ν : ℝ} (hν : 0 < ν) (c0 : E → E) (h : SmoothDivFree c0) (hd : Decay c0)
    (hsmall : E37P21.energyR3 c0 * E37P21.gradR3 c0 < 512 / 3 * π^2 * ν^4) :
    Clay.NavierStokes.SolR3 ν c0 zeroForce
```

## Conditional (the premise is an existing global solution)

### `Jacobs.Geometry.Middle.solTorus_of_global`
Module `E37P34_Physical_v1`
```lean
theorem solTorus_of_global {ν : ℝ} (hν : 0 < ν) (c3 : Clay.NavierStokes.E3 → Clay.NavierStokes.E3)
    (h1 : Clay.NavierStokes.SmoothDivFree c3) (h2 : Clay.NavierStokes.PeriodicDatum c3)
    (g : ∃ w : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (coeff (E34P4.shiftMean c3)) w) :
    Clay.NavierStokes.SolTorus ν c3 Clay.NavierStokes.zeroForce
```

### `Jacobs.Geometry.Middle.solTorus_synth_of_global`
Module `E37P34_Synth_v1`
```lean
theorem solTorus_synth_of_global {ν : ℝ} (hν : 0 < ν) {u₀ : Field} (D : Data u₀)
    (g : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce
```
