# Provenance diff: builder-modified proof body and removed theorems (accepted source -> this release)

**Builder-modified:** `core_global_of_shortBound` (accepted name `shortBound_implies_core_global_unconditional`). Its proof body changed from `qualitative_implies_core_global viscosityScaling_holds (shortBound_implies_qualitative_unconditional hSB)` to `OpenObligations.Torus.Scaling.qualitative_implies_core_global (qualitative_of_shortBound hSB)`. The kernel accepts both; the edit was made by the package builder, not by CHAOS. `qualitative_of_shortBound` is a rename only.

**Removed (three theorems, all builder-authored in the accepted source):**
- `shortBound_implies_qualitative`: ECR battery `S_drop_0` proved: hypothesis `SubcriticalBootstrap` unused by the proof term.
- `qualitative_implies_core_global`: ECR battery `S_drop_0` proved: hypothesis `ViscosityScaling` unused.
- `shortBound_implies_core_global`: a composite of the two above, removed with them.
The accepted source and the library deposit (2026-10-22T19:24:10Z, 37 theorems) still contain these; the deposit is not changed.

Full diff (accepted source -> release candidate):

```diff
--- accepted/Tao_S547_filled.lean (deposited source)
+++ rc3/TaoShortBound/Tao_S547_filled.lean
@@ -509,37 +509,21 @@
 
 /-- ShortBound gives Qualitative, with NO bootstrap hypothesis: the monotone bootstrap is proved above from CHAOS's own proved witness; E1 and E2 are proved; K5-maximal, K6, K7 and Restart are the proved modules. -/
-theorem shortBound_implies_qualitative_unconditional : ShortBound → Qualitative :=
+theorem qualitative_of_shortBound : ShortBound → Qualitative :=
   shortBound_implies_qualitative_mono divFreePreserved_holds realPreserved_holds subcriticalBootstrapMono_holds
 
-/-- The easy direction of Tao's Theorem 1.4 in Core's terms. Its proof uses Core's K5_local_existence, K5_uniqueness, K5_maximal_exists, K6_smoothing and K7_blowup_alternative (each still `sorry` in Core) and the bootstrap above. Statement only. -/
-theorem shortBound_implies_qualitative : SubcriticalBootstrap → ShortBound → Qualitative := by
-  -- S547: FILLED. The statement is exactly as it was; the hypothesis `SubcriticalBootstrap` is not even needed (the monotone bootstrap is PROVED above), so it is ignored.
-  intro _ hSB
-  exact shortBound_implies_qualitative_unconditional hSB
-
-/-- Qualitative regularity (ν = 1, all smooth data) gives Core's `GlobalRegularityTorus` (all ν, mean-zero data) through the scaling. Statement only. -/
-theorem qualitative_implies_core_global : ViscosityScaling → Qualitative → GlobalRegularityTorus :=
-  -- S520: by citation of PRF-05 (S487, OpenObligations.Torus.Scaling.qualitative_implies_core_global). `Qualitative` and S487's `QualitativeUnit` are definitionally equal: the reader (Lean isDefEq on the node) returned CONFIRMED_EQUAL with `ShortBound` as the false negative control.
-  fun _ hQ => OpenObligations.Torus.Scaling.qualitative_implies_core_global hQ
-
-/-- The composite target: ShortBound (the single remaining hypothesis) reaches Core's `GlobalRegularityTorus` once K5, K6, K7, the bootstrap and the scaling are closed. Statement only. -/
-theorem shortBound_implies_core_global : ViscosityScaling → SubcriticalBootstrap → ShortBound → GlobalRegularityTorus :=
-  -- S520: the composition of the two statements above. It inherits `shortBound_implies_qualitative` (still `sorry`), so its axioms line shows sorryAx until that proof lands.
-  fun hS hB hSB => qualitative_implies_core_global hS (shortBound_implies_qualitative hB hSB)
+-- R112: three declarations of the accepted source are not part of this release: `shortBound_implies_qualitative`, `qualitative_implies_core_global` and the composite
+-- `shortBound_implies_core_global`. The ECR statement battery flagged the first two (each carries a hypothesis its proof does not use, so the statement can be strengthened)
+-- and the third only composed them. See docs/SOURCE_CHANGES.md. The single headline result of this release is `core_global_of_shortBound`.
 
 
 /-- (B)'s Core-side statement, with ShortBound the ONLY hypothesis: the scaling and the easy direction are proved. -/
-theorem shortBound_implies_core_global_unconditional : ShortBound → GlobalRegularityTorus :=
-  fun hSB => qualitative_implies_core_global viscosityScaling_holds (shortBound_implies_qualitative_unconditional hSB)
+theorem core_global_of_shortBound : ShortBound → GlobalRegularityTorus :=
+  fun hSB => OpenObligations.Torus.Scaling.qualitative_implies_core_global (qualitative_of_shortBound hSB)
 
 #print axioms bootPhi_mono
 #print axioms subcriticalBootstrapMono_holds
-#print axioms shortBound_implies_qualitative
-#print axioms shortBound_implies_core_global
-#print axioms shortBound_implies_core_global_unconditional
+#print axioms core_global_of_shortBound
 #print axioms mild_restrict
 #print axioms viscosityScaling_holds
-#print axioms qualitative_implies_core_global
-#print axioms shortBound_implies_core_global
 #print axioms shortBound_iff_allTimes
 
```
