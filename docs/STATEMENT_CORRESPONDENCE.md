# Correspondence with Tao's paper

Source compared against: T. Tao, *A quantitative formulation of the global regularity problem for the periodic Navier-Stokes equation*, Dynamics of PDE 4 (2007), 293-302, arXiv:0710.1604 (v5, 21 May 2009).
What the paper's abstract states (read from arXiv): the global regularity problem for the periodic system (every smooth divergence-free datum has a global smooth solution) is equivalent to the existence of a non-decreasing `F` giving a local-in-time a-priori bound `||u(T)||_{H^1} <= F(||u0||_{H^1})` for all `0 < T <= 1` and all smooth solutions on `[0,T]`; and this local bound is equivalent to the corresponding global-in-time bound.

## What this package formalizes

One direction of that equivalence: `ShortBound -> (qualitative global regularity)` and onward to `GlobalRegularityTorus`. It does **not** formalize the converse, the global-in-time bound (the closest proved relation is `shortBound_iff_allTimes`, a bound at every time `t <= T <= 1`), or the paper's compactness argument.

## Differences between the Lean statements and the paper (read before relying on the theorem)

| Aspect | Paper | Lean (this package) |
|---|---|---|
| Solutions | smooth classical solutions `u` on `[0,T] x (R/Z)^3` | *mild* `H^2` solutions: coefficientwise Duhamel formulation (`MildSolution 2 nu T u0 u`); no pressure; no classical smoothness assumed of `u` |
| Viscosity | `nu = 1` | `ShortBound` and `Qualitative` use `nu = 1`; `GlobalRegularityTorus` quantifies over all `nu > 0` through `ViscosityScaling` (proved) |
| Data | smooth, divergence-free, real | same, plus `u0 0 = 0` (mean zero) inside `GlobalRegularityTorus` only |
| Bound function | non-decreasing `F : R+ -> R+` | `G : R -> R`, `Monotone G` |
| Norm | `H^1_x` | inhomogeneous Sobolev norm `hsNorm 1` (weight `(1+|k|^2)^(s/2)`) |
| Period convention | `(R/Z)^3`, Fourier transform written with `e^{-ik.x}` | 1-periodic torus, modes `exp(2 pi i k.x)`, heat rate `4 pi^2 nu |k|^2` |

## Builder-recorded fidelity rows (verbatim from the source docstring; not independently reviewed)

```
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
```

## Not established

- That the local definitions capture exactly the problem in the paper. The table above and the rows are the packager's and builder's reading; the checklist in `REVIEWER_CHECKLIST.md` lists what a reviewer should confirm.
- Any link to Fefferman's statements (A) or (B). In `OpenObligations/Torus/Core.lean` the reduction to (B) is a `sorry`-bodied open obligation and is not part of this release.
