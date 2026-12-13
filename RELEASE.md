# Revision and reproduction record

Prepared 13 December 2026 for independent review. This record identifies the checked inputs and the local distribution candidates. It makes no claim of publication or human peer review.

## Proof checkpoints

| Milestone | Commit | What the record identifies |
|---|---|---|
| `phase-i-verified` | `cf59048cc31e69605a37eb1ec4d8c58eb577d463` | 67 inputs in [verified.log](verification/verified.log), checked at that revision. The higher-dimensional reduction was still conditional. |
| `theorem2-standalone` | `272e6c99011414afba5b53dc0130de1ee046816e` | 35 inputs in [volume.log](verification/volume.log), also present unchanged here. |
| `phase-ii-verified` | `0354011b89200cdd1c90bb1fe3227a9b18cd484b` | 120 inputs in [phase-ii.log](verification/phase-ii.log), including all library modules, three drivers, dependency pins and the Lean verification script. All 120 are byte-identical here. |
| Audit integration | `f77a80e7539b72e5f5222e774f5871e8af8cb44b` | The 20 files under `independent-audit/` and [opus-replay.log](verification/opus-replay.log) are unchanged since integration. See the [archival adjustments](independent-audit/README.md#archive-boundaries). |
| Before license preparation | `f5b82a3a09e27c3004b2ddfb772847908868788a` | Descriptive project title and archive names. All Lean sources, dependency pins, replay drivers, historical logs, PDF and original LeanShadow notices retain their bytes from this revision. |

The annotated tags are local. Use full commit IDs when a clone contains the history. A source archive can be checked without tags. For a citation of the current distribution, also record `git rev-parse HEAD` or the archive digest. The proof checkpoint alone does not identify later documentation.

## Reproduction and evidence

Follow the [current instructions](README.md#reproduce-from-a-fresh-checkout-or-source-archive). The [verification index](verification/README.md) distinguishes archived evidence from instructions. During release preparation, the same 120 inputs were checked in two separate project directories on Apple Silicon using Lean 4.36.0.

* A fresh dependency fetch with `lake exe cache get` resolved all nine pinned revisions. The project built and the three direct Lean drivers passed. The comparator and volume outputs matched the auditor’s files. The saved Main output includes one extra shell timing line.
* A separate clean project build used the existing pinned dependency cache. Lean checked 1,628 project declarations and replayed 112 mathematical modules. The [16-root Nanoda](verification/phase-ii-nanoda.log) run checked 70,657 declarations. The statement printer reproduced [exported-statements.log](verification/exported-statements.log).
* The six Opus comparisons compiled and replayed. The [30-root export](verification/opus-replay.log) checked 70,788 declarations. Its digest matched the original. The integration log differs in trailing whitespace on three warning lines. The auditor's Rust log also includes timing and exit-status lines.
* The extracted standalone archive passed the 441-declaration audit, replay of 30 mathematical modules and [five-root Nanoda check](verification/volume-nanoda.log) of 64,171 declarations. All three export digests matched the archived values. The separate [numerical checks](independent-audit/checks/numeric_checks.py) reproduced their log and carry no proof obligation.

These runs used the installed Lean toolchain and compiled Mathlib dependencies. The separate from-source build and full dependency replay described by Opus were not repeated for release preparation. [Trust boundaries](DEPENDENCIES.md#trust-and-verification) include the translation into mathematics and faithful export of the terms.

The [GitHub workflow](.github/workflows/lean_action_ci.yml) is a build check. The previous successful jobs used the action revisions now pinned in the workflow. This revision makes repository access read-only and disables persistence of the checkout credential. Historical runs do not test these workflow edits or establish the local Lean and Nanoda replay claims.

## Files and hashes

Run `python3 scripts/check_release.py` from the repository root. [verification/SHA256SUMS](verification/SHA256SUMS) covers every tracked file outside `review/` except itself and also covers [review/SHA256SUMS](review/SHA256SUMS). The latter covers the remaining review files. Both use repository-relative paths. The script compares the inventory with the Git index when available, checks the two proof input lists and matches the independent specification to its recorded digest. It does not authenticate the inventories or inspect untracked extras. Use a clean checkout or a Git archive.

The previous Phase II inventory is preserved at `0354011:verification/SHA256SUMS` and inside the private packet. Its SHA-256 is `c2c9eac2a89329f9221f58922be20d517c16fe8192b020ef3c37381e27b7739d`. The 17 [informal audit inputs](verification/original-audit.sha256) and 23 [LeanShadow originals](third_party/LeanShadow/UPSTREAM.sha256) have external roots. Their recorded hashes were checked against the sibling audit and the pinned upstream source, respectively. They are unnecessary for running the formal proof checks.

The project [license](LICENSING.md), citation, attribution, font terms, reviewer instructions, workflow, packaging scripts and inventory checks change the distribution hashes. No mathematical source, internal namespace or earlier Git object changed.

| Local archive | Earlier SHA-256 | Licensing revision SHA-256 |
|---|---|---|
| `complex-double-cap-lean-volume.zip` | `0501917b0b6a584ad5b2dcb6ce2978c51e0ecfcf0387ebe77e862f68ea5e4dfb` | `d64606ffd71a52d2e7068d81f3aff8a13d14f97885c9355608fca3c5aadeb329` |
| `complex-double-cap-lean-review.zip` | `f72743a5ecb761e23e3a6714d07bfbb951547d8650d6888446672a81a5402350` | `142d4f4dd45f5c4dd4922ad9687b230c1a4dbf10f4c453f203dc9466b7d9dc6d` |

The [standalone packager](scripts/package_volume.py) now fixes member metadata, adds the license, scope, notice, citation and checksum inventory, and updates the standalone README. Its 49 files include 48 inventoried entries. The [private packet](review/README.md) grows from 192 to 196 files with license documents and font notices. Two introductory files and the outer inventory changed. All files under `Source/`, `audit/` and `Reference/` match the earlier packet. The two packet copies of the Opus reports still omit a private URL. The repository retains the originals.

The private packet includes separately sourced material. Its inclusion for review does not confer redistribution rights. Use the [attribution record](review/PROVENANCE.md) and [license scope](LICENSING.md) when choosing a distribution.
