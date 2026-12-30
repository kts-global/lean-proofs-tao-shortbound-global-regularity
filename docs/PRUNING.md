# What was removed from the originating files, and why

The previous candidate's import closure contained 19 declarations whose proofs are `sorry`. None was reached by a released result, but they were shipped. This release removes them.

| File | Removed | Reason |
|---|---|---|
| `OpenObligations/Torus/Core.lean` | 17 theorems (with their docstrings): K1_hs_iso_l2, K2_algebra, K3_leray_bounded, K4_heat_contraction, K4_heat_smoothing, K5_local_existence, K5_uniqueness, K5_maximal_exists, K6_smoothing, K7_blowup_alternative, K8_small_data_global, K9_synth_isOnePeriodic, K9b_synth_initialCondition, K10_analysis_of_authors_data, K11_galilean, K12_mild_is_classical, reduction_B_forward | open obligations of the originating project, stated there as `sorry`-bodied. Nothing in this package proves or uses them. |
| `ComparatorChallenges/NavierStokesComplete.lean` | `navier_stokes_clay_via_C`, `navier_stokes_clay_via_D` | the upstream's intentional challenge placeholders |
| `OpenObligations/K2/K2d.lean`, `OpenObligations/Closed/K3.lean`, `OpenObligations/K4s/K4s.lean` | one `example ... := rfl` each | the only code uses of the removed theorems (they stated that a removed obligation equals its closed counterpart) |

The same-named declarations used by the Tao proof (for example `Restart.K5_uniqueness`, `Maximal.K5_maximal_exists`, `Smooth.K6_smoothing`, `Blowup.K7_blowup_alternative`) are different, proved declarations in sub-namespaces and are untouched.

Checked by running the build: this release builds (8,959 jobs), all 47 declarations still depend only on `propext`, `Classical.choice`, `Quot.sound`, and the build log has 0 sorry warnings. `scripts/verify-online.sh` now fails if the build log has any.

What this changes for authorship and attribution: `Core.lean` and `NavierStokesComplete.lean` are no longer identical to the originating files. The originating project keeps the obligations; an earlier candidate still contained them. The removed text is not reproduced here.

## Version 0.2.0
`ComparatorChallenges/NavierStokesComplete.lean`, described above for version 0.1.0, is no longer shipped. It declared the same names as `NavierStokes/ComparatorDefinitions.lean`, so the two could not be imported together. `OpenObligations/Torus/Core.lean` now imports the latter.
