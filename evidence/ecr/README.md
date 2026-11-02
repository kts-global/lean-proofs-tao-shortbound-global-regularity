# ECR as a returned job, through the owner's record

Route: the statement battery's own submission route (`s554_gate_dc.py`, `DECLARATION_CHECK`), one job per root; the node runner elaborated the shipped file (Tao source of this release + `GATE_BATTERY_S577/BatteryMeta.lean` + one `ChaosBattery.run` call) in the pinned tree with Lean 4.34.1 and returned `ACCEPTED rc 0` (13 s and 14 s). The returned result, stdout and receipt are here. `ecr_battery.check_battery` was run WITH its returned-occurrence verification (the returned job's result, toolchain, source witness and every battery line must match). `ecr_crystal.ECRCrystal.register` then admitted each as a CLOSING record (the owner's single writer): the two `ECR-CLAY-3-*-v1.json` files.

Note on names: the briefing named `chaos_ecr_pipeline.py`. That file is an event-bus router (FP48) that forwards artifacts to the kernel path and emits verdicts; it writes no ECR record. The record owner is `ecr_crystal.py:register`, which requires the battery receipt this route produces.

A CLOSING record in ECR means a positive declaration-scope kernel verdict with a passing statement battery. It does not mean the problem it is filed under is closed; the records' scope notes say the results are conditional on `ShortBound` and are about mild solutions.

Note: the records name the package by its working name `tao-shortbound-global-regularity-lean`; it is released as `lean-proofs-tao-shortbound-global-regularity`.
