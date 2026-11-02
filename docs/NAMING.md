# Naming

Two declarations were renamed because their original names ended in `_unconditional`, which readers take to mean unconditional regularity. Both still take `ShortBound` as an explicit hypothesis.

| Name in the accepted source and internal records | Name in this release | Meaning |
|---|---|---|
| `shortBound_implies_core_global_unconditional` | `core_global_of_shortBound` | `ShortBound -> GlobalRegularityTorus` (the main result) |
| `shortBound_implies_qualitative_unconditional` | `qualitative_of_shortBound` | `ShortBound -> Qualitative` |

Only identifiers changed (word-boundary replacement in every file; statements and proof terms are the same, except that `core_global_of_shortBound` now cites the proved scaling theorem directly, `docs/SOURCE_CHANGES.md`). The internal acceptance records and the library deposit refer to the former names; `results.json` carries `former_name_in_internal_records` for these two.
