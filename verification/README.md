# Verification records

The reports in this directory concern the source files in the parent directory. They record a local run on Apple Silicon using Lean 4.36.0. For the underlying mathematics and proof boundaries see [PROOF_STATUS.md](../PROOF_STATUS.md). For fresh instructions see [README.md](../README.md).

## Checkpoints

| Reference | What can be verified |
|---|---|
| `phase-i-verified` at `cf59048` | Original source, [original log](verified.log), documentation and pinned dependency versions. All 67 recorded input hashes matched this tree. |
| `theorem2-standalone` at `272e6c9` | Independent [volume entry point](../Volume.lean). The 35 hashes in [volume.log](volume.log) match this tree and the final Phase II inputs. |
| `b29ce96` | Actual two-step joint law, cutoff error, compactness and axial nonconstancy. |
| `eb231c5` | Full second variation. The partial reduction here has one remaining hypothesis. |
| `548188d` | Direct specification checks, dimension-three divergence and supporting analytic estimates. |
| `phase-ii-verified` | Complete instantiation, second kernel and reproducibility files. The original statements and the [dependency lock](../lake-manifest.json) are unchanged from Phase I. |

The three annotated checkpoint tags are available in the Git repository. Use `git fetch origin --tags` in a clone if the tags are missing. [Full commit IDs and archive boundaries](../RELEASE.md) allow historical checkout when the objects are available. The current repository has two inventories, both relative to its root. Check both with `python3 scripts/check_release.py` or use `shasum -a 256 -c verification/SHA256SUMS` followed by `shasum -a 256 -c review/SHA256SUMS`. The standalone and private archives have their own instructions. A checksum detects changes relative to an inventory and does not establish authorship.

## Replay after attribution

[The new replay record](attribution-replay.txt) identifies the inputs after adding the three-line [LeanShadow credit](../XyeorexaFormalization/HermitianFlow.lean#L1). Of the 120 inputs in [phase-ii.log](phase-ii.log), 119 remain byte-identical. The [release checker](../scripts/check_release.py) pins the complete annotated file and compares the body after the three lines with the earlier digest. The 35 standalone inputs remain identical. The earlier logs refer to their original trees.

## Independent audit of Phase II

The [Opus 5.5 report](../independent-audit/AUDIT_REPORT.md) refers to `0354011`. The [integration replay](opus-replay.log) records a separate local run of `python3 -u independent-audit/replay.py` against that proof tree. It includes the Lean warnings and axiom reports. The comparison export matched the auditor’s file byte for byte. The [guide](../independent-audit/README.md) documents the additional results, their scope and the archived files. This revision’s inventory includes these additions. The original inventory remains at `phase-ii-verified:verification/SHA256SUMS`.

## What was checked

* The Phase II [clean project log](phase-ii.log) records rebuilding project modules with the previously compiled local project removed from the search path. External dependencies were cached. The nine dependency checkouts matched the lock file and had no tracked changes. The axiom audit covers 1,628 project declarations in 113 modules including the import-only library root. All 112 mathematical modules passed individual kernel replay. The two declaration traversals reached 270 project declarations from the volume theorem and 1,116 from the combined projective and sphere theorem.
* The [Nanoda log](phase-ii-nanoda.log) records the independent Rust kernel checking 70,657 declarations reachable from 16 named results. Its command, root list, binary hashes, export digest and axiom policy are in the script and log. The [expanded rendering](exported-statements.log) uses [read-statements.json](read-statements.json) on that same export. Proof bodies are hidden by the printer. Both runs use a hard error on unpermitted axioms.
* The [standalone archive test](volume-from-archive.log) started from the 44 files of the extracted volume package, sharing only the installed toolchain and pinned dependency cache. It rebuilt and replayed 30 library modules, and checked the axioms of 441 project declarations. Its five-result Rust check gave the same export SHA-256 and byte-for-byte the same [Nanoda log](volume-nanoda.log) as in the full checkout.
* The [audit manifest](original-audit.sha256) is a separate inventory of the 17 original informal audit files. It is relative to the project root and can be tested only with the original sibling `../audit/` present. This sibling and the reference manuscript are excluded from the source distribution. The [upstream inventory](../third_party/LeanShadow/UPSTREAM.sha256) is relative to the pinned LeanShadow checkout. All 23 upstream hashes matched.

The two checkers process formal terms. Whether those terms express the intended statements is a separate issue. Consult the [comparison](../STATEMENTS.md) and [trust boundary](../DEPENDENCIES.md#trust-and-verification) for the precise interpretation and remaining limitations.
