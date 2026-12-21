# Local verification

The Lake project was built with one Lean worker and a prebuilt cache of the external dependencies. The build log records the build and the follow-up compilation after source comment and whitespace edits. The 319 project modules all came from the sources in this archive. No compiled objects are included.

* `audit.log` records the results of `Check.lean`. The audit checks 30 declarations, rejects additional axioms and verifies that the previous graph hardness theorems and challenge module are absent.
* `replay.log` records the 20 main modules checked by `bash check.sh`. The full `replay-all.log` lists all 319 modules. The separate `replay-formatting.log` records a second check of six modules after whitespace cleanup. Each was checked against its imports by Lean’s `leanchecker`. Run `bash checks/replay.sh --all` after building to repeat the full replay.
* `statement.log` records a direct text comparison against the reference file at the commit in `statement.py`. The definitions and the theorem header agree. The proof bodies differ. No external comparison or registration service is used.
