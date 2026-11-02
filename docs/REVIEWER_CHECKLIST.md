# Reviewer checklist

A passing build is not an encoding review. Please record which of these you actually checked.

- [ ] Rebuilt with `scripts/verify-online.sh` (or the offline asset) and saw `RESULT: PASS`.
- [ ] Read `docs/STATEMENTS.md` against `evidence/theorem-types.txt`.
- [ ] Compared `ShortBound`, `Qualitative`, `GlobalRegularityTorus`, `MildSolution` and the norms with Tao's paper (arXiv:0710.1604); decided whether the differences in `STATEMENT_CORRESPONDENCE.md` matter.
- [ ] Checked the period/Fourier convention and the heat rate `4 pi^2 nu |k|^2`.
- [ ] Checked that `ShortBound` quantifies over all mild `H^2` solutions on `[0,T]`, `0 < T <= 1`, as intended.
- [ ] Confirmed the build log has no sorry warnings and that `docs/PRUNING.md` lists exactly what was removed.
- [ ] Confirmed the Tao source is unchanged from the file recorded in `RELEASE_MANIFEST.json`.
