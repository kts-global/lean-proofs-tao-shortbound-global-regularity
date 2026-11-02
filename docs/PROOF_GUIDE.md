# Proof guide

Names are in `OpenObligations.Torus.Tao` unless qualified. Source: `TaoShortBound/Tao_S547_filled.lean`.

1. `core_global_of_shortBound : ShortBound -> GlobalRegularityTorus := fun hSB => OpenObligations.Torus.Scaling.qualitative_implies_core_global (qualitative_of_shortBound hSB)`
   The scaling theorem is in `OpenObligations/Split/Scaling.lean`; `Qualitative` and that module's `QualitativeUnit` are definitionally equal (the source accepted this with the same term in earlier forms; Lean checks it on every build).
2. `qualitative_of_shortBound : ShortBound -> Qualitative := shortBound_implies_qualitative_mono divFreePreserved_holds realPreserved_holds subcriticalBootstrapMono_holds`
3. `shortBound_implies_qualitative_mono` iterates the bound over unit time steps (`h1_iterate`), using `DivFreePreserved`, `RealPreserved` and a monotone subcritical bootstrap (`BootPhi`, `bootPhi_bound`, `bootPhi_mono`, `subcriticalBootstrapMono_holds`) together with the `OpenObligations.K5.*` modules (Restart, Maximal, Smooth, Blowup, Bootstrap).
4. Supporting: `mild_restrict`, `shortBound_iff_allTimes`, `viscosityScaling_holds`, Leray algebra (`leray_algebra`, `leray_div`, `leray_field_div`), conjugation symmetry (`conjFlip`, `flip_mild`, `realPreserved_holds`).

The contents of the imported `K5` and `Split` modules were not re-read line by line by the packager; the guide claims nothing about their internals beyond what Lean checks (every project theorem depends only on the three standard axioms, `evidence/project-audit.txt`). Inspect any declaration with `#check` / `#print axioms` after building.
