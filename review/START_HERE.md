# Formal Verification of the Complex Double-Cap Conjecture and Sharp Geometric Volume Bounds

Independent review packet for `complex-double-cap-lean`. The source directory preserves the original proof checkpoint, including its historical README, module names and declaration names.

**Review question.** Do the Lean theorems capture the geometric statements on printed pp. 4–8 of Xyeoréxa v1.2 and [Montina’s Conjecture 2, p. 2](https://arxiv.org/pdf/1110.5944v2#page=2)? A counterexample to the intended interpretation, missing hypothesis or earlier reference is welcome. The communication theorems have no formal certification here.

## First reading without installing Lean

1. Open the [three-page brief](complex-double-cap-lean-review.pdf). The first two pages give the [technical introduction](INTRODUCTION.md). Page 3 is the [specialist guide](REVIEW_GUIDE.md), also available here with links to source lines.
2. In the ZIP, compare `Reference/Xyeorexa.pdf` with the short [sphere and incidence statements](../XyeorexaFormalization/DoubleCapSpec.lean) or the [volume targets](../XyeorexaFormalization/VolumeSpec.lean). [Comparator output](../independent-audit/comparator-run.log) and [exported terms](../independent-audit/nanoda/nanoda-audit.log) are readable without a toolchain.
3. Record any discrepancy before consulting the [statement comparison](../STATEMENTS.md), [proof decisions](../DECISIONS.md), [audit notes](../independent-audit/README.md) or [attribution and limits](PROVENANCE.md). The original informal report in `audit/pdf/Xyeorexa-audit.pdf` predates the Lean work.

The [packaging replay](REPLAY.txt) gives the results of a fresh build of the project from the extracted source with the nine pinned dependencies cached. Neither a new build of Mathlib from source nor a second full dependency replay was part of that packaging check.

## Exact inputs

The ZIP contains all 145 files of the verified proof tree at `0354011b89200cdd1c90bb1fe3227a9b18cd484b` (`phase-ii-verified`) under `Source/`. It adds the `independent-audit/` directory and `verification/opus-replay.log` from integration commit `f77a80e7539b72e5f5222e774f5871e8af8cb44b`. Only the private repository URL in the review copies of `AUDIT_REPORT.md` and `INITIAL_FINDINGS.md` is withheld. The original reports remain archived. The source inventory and historical review files retain their original bytes. Proof inputs do not depend on either audit.

The library uses Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the included [lock file](../lake-manifest.json). The packet includes source, the public reference PDF, review notes and verification records. It omits compiled dependencies and generated term exports. To rebuild, use Python 3, Git and [elan](https://github.com/leanprover/elan) with internet access for the pinned dependencies. Allow room for Mathlib and two proof exports of about 550 MB each. No private repository access is needed.

## Reproduce from the extracted ZIP

Run the following in `complex-double-cap-lean/` in a POSIX shell. On systems with GNU coreutils, `sha256sum -c` also works. The outer inventory covers every file except itself. The two inner checks cover the original proof and 17 informal audit inputs respectively. The outer inventory also covers the original 16-page report. Checksums detect changes relative to the supplied inventories.

```sh
shasum -a 256 -c SHA256SUMS
cd Source
shasum -a 256 -c verification/SHA256SUMS
shasum -a 256 -c verification/original-audit.sha256
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
lake exe cache get
python3 -u scripts/verify.py --replay --jobs 2
python3 -u scripts/nanoda.py
python3 -u independent-audit/replay.py
```

* **Lean.** Expect the volume audit of 441 declarations, the full audit of 1,628 declarations across 113 modules and replay of 112 mathematical modules. The library root is import-only. Use `--jobs 1` for serial replay. Compare [Phase II output](../verification/phase-ii.log).
* **Nanoda.** Compare [16 roots and 70,657 declarations](../verification/phase-ii-nanoda.log) and [30 roots and 70,788 declarations](../independent-audit/nanoda/nanoda-audit.log). Both runs restrict the allowed axioms to `propext`, `Classical.choice` and `Quot.sound`. Inspect the checker’s rendering, including the definitions of the audit statements. Differences in export order can change hashes. The [trust discussion](../DEPENDENCIES.md#trust-and-verification) describes remaining dependencies.
* **Optional paths.** For Theorem 2 alone, see [VOLUME.md](../VOLUME.md). To extend Lean replay to the dependencies, run `lake env leanchecker --fresh --verbose XyeorexaFormalization` from `Source/`. To inspect only the formal statements with the pinned packages available, run `lake build XyeorexaFormalization.Basic XyeorexaFormalization.DoubleCapSpec` followed by `lake env lean Comparator.lean`.

The packet's [license scope](../LICENSING.md) distinguishes the project's eligible original work from the reference PDF, archival audits, adapted code and fonts. The historical proof files retain their own notices.

The earlier audit’s numerical work is optional. Its instructions cover a separate third-party research archive. None of those programs is needed to reproduce a theorem here. Please identify the revision and distinguish a failed build, a formal statement discrepancy, an objection to an informal argument and a claim about the literature.
