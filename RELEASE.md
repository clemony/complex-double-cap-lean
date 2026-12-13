# Revision and reproduction record

Prepared 13 December 2026 for independent review. This record identifies the checked inputs and the local distribution candidates. It makes no claim of publication or human peer review.

The project name is **Complex Double-Cap Conjecture — Lean 4 Formalization**. The repository slug is `complex-double-cap-lean`. This presentation follows the proof and attribution revision `4db39a4ff8ddb15bd1051e0715a85b827e41d48f`. The proof sources, dependency pins, audit originals and earlier verification records retain their bytes. The [review PDF](review/complex-double-cap-lean-review.pdf) uses the new project title. Its proof reference remains the historical Phase II checkpoint.

## Proof checkpoints

| Milestone | Commit | What the record identifies |
|---|---|---|
| `phase-i-verified` | `cf59048cc31e69605a37eb1ec4d8c58eb577d463` | 67 inputs in [verified.log](verification/verified.log), checked at that revision. The higher-dimensional reduction was still conditional. |
| `theorem2-standalone` | `272e6c99011414afba5b53dc0130de1ee046816e` | 35 inputs in [volume.log](verification/volume.log), also present unchanged here. |
| `phase-ii-verified` | `0354011b89200cdd1c90bb1fe3227a9b18cd484b` | 120 inputs in [phase-ii.log](verification/phase-ii.log), including all library modules, three drivers, dependency pins and the Lean verification script. One of these inputs now carries an attribution notice. All proof bodies are unchanged. |
| Audit integration | `f77a80e7539b72e5f5222e774f5871e8af8cb44b` | The 20 files under `independent-audit/` and [opus-replay.log](verification/opus-replay.log) are unchanged since integration. See the [archival adjustments](independent-audit/README.md#archive-boundaries). |
| Before license preparation | `f5b82a3a09e27c3004b2ddfb772847908868788a` | Descriptive project title and archive names. |
| Initial licensing candidate | `8b906d29e4b6abffe70273e3dfc3d6a91c16dc7a` | Original licensing record, prior inventories and pre-notice release instructions. The 120 proof inputs at that revision matched Phase II byte for byte. |

The three annotated checkpoint tags are available from the Git remote. The commit IDs above identify their exact targets. A source archive can be checked without tags. For a citation of the current distribution, also record `git rev-parse HEAD` or the archive digest. The proof checkpoint alone does not identify later documentation.

## Reproduction and evidence

Follow the [current instructions](README.md#reproduce-from-a-fresh-checkout-or-source-archive). Compare the [earlier verification records](verification/README.md) with the [replay after attribution](verification/attribution-replay.txt).

The only changed proof input is [HermitianFlow.lean](XyeorexaFormalization/HermitianFlow.lean#L1). The new first three lines credit the determinant argument in LeanShadow’s `ExponentialDeterminant.lean`. The earlier source line numbers in that file increase by three. The [checker](scripts/check_release.py) requires both exact file digests below, then checks every other recorded input without adjustment.

| Bytes checked | SHA-256 |
|---|---|
| Entire annotated file | `3bc924e55b9ef849b25ee30d8213f3bd308391fed5bb75470c8f85362a977760` |
| Starting at the first import, identical to the original file | `f0c8e71800bc8ecf795d9ead509e2d66d3c5212193310851384e30ff9a61db50` |

The original license preparation included a fresh dependency fetch and the three Lean drivers. The attribution check used a clean project tree with all nine dependency revisions verified. The proof checkpoint tags, historical logs, [review PDF](review/complex-double-cap-lean-review.pdf), audit originals and dependency pins retain their original bytes.

The clean Lean check audited 1,628 declarations and replayed 112 mathematical modules. Nanoda checked 70,657 declarations for the 16 project roots, 70,788 for the 30 roots including the six audit comparisons, and 64,171 for the five standalone roots. All three exports reproduced the earlier SHA-256 values. The [exported statement rendering](verification/exported-statements.log) and [numerical check output](independent-audit/checks/numeric_checks.log) also matched. The numerical checks are independent of the proofs.

These checks used the installed Lean toolchain and compiled Mathlib dependencies. The separate from-source build and full dependency replay described by Opus were not repeated here. [Trust boundaries](DEPENDENCIES.md#trust-and-verification) include statement fidelity and faithful export of the terms.

The [GitHub workflow](.github/workflows/lean_action_ci.yml) is a build check. The previous successful jobs used the action revisions now pinned in the workflow. The current workflow requests read-only repository access and disables persistence of the checkout credential. Historical jobs do not test these edits or establish the local Lean and Nanoda replay claims.

The first four Linux Actions caches were disposable build products. A separate fetch resolved the pinned packages and retrieved compiled Mathlib dependencies without the Actions caches. Both distinct project versions, Phase I and Phase II, built from uncompiled project sources on Apple Silicon. The other two recorded commits had the same 120 Phase II inputs and passed `lake build` using that new local build. Removing the four remote caches preserved the runs and their logs. New CI runs can create new caches. The local checks do not claim byte-for-byte reproduction of Linux binaries.

## Files and hashes

Run `python3 scripts/check_release.py` from the repository root. [verification/SHA256SUMS](verification/SHA256SUMS) covers every tracked file outside `review/` except itself and also covers [review/SHA256SUMS](review/SHA256SUMS). The latter covers the remaining review files. Both use repository-relative paths. The script compares the inventory with the Git index when available, checks the two proof input lists and matches the independent specification to its recorded digest. It does not authenticate the inventories or inspect untracked extras. Use a clean checkout or a Git archive.

The original Phase II inventory is preserved at `0354011:verification/SHA256SUMS` and in the private packet at `Source/verification/phase-ii-original.sha256`. Its SHA-256 is `c2c9eac2a89329f9221f58922be20d517c16fe8192b020ef3c37381e27b7739d`. The 17 [informal audit inputs](verification/original-audit.sha256) and 23 [LeanShadow originals](third_party/LeanShadow/UPSTREAM.sha256) have external roots. Their recorded hashes were checked against the sibling audit and the pinned upstream source, respectively. They are unnecessary for running the formal proof checks.

## Distribution history

The [Opus 5.5 authorization](LICENSING.md#opus-55-redistribution) records Caitlin’s permission for public redistribution of the audit and accompanying verification artifacts to the extent permitted by applicable rights. The archived Opus materials and the integration log remain unchanged. The permission is separate from the project's Apache 2.0 grant. Caitlin separately [authorized distribution of the original informal audit](LICENSING.md#original-informal-audit), subject to applicable rights and preservation of attribution.

The [standalone volume archive](VOLUME.md) contains 49 files. The current revision updates the title in the citation and standalone README, the permission and attribution documents, and the archive inventory. The annotated file is outside the volume import closure.

The [private review packet](review/README.md) is built from the historical proof and audit commits. The packager verifies the historical inventory, checks the three-line addition against the original source and updates only the corresponding digest in the inner proof inventory. It includes both the original inventory and the new replay record. All files under `audit/` and `Reference/` remain unchanged. The same two private report copies withhold the historical repository URL. The repository preserves their original text.

Both archives reproduced byte for byte on two builds here. For the complete source archive, the Git revision and digest are recorded in the accompanying candidate inventory. The release checker also compares the combined digest of the 120 current input rows with the annotated replay record.

The retitled packet preserves the previous packet’s `Source/`, `Reference/` and `audit/` files byte for byte. The outer inventory includes updated presentation and permission records. Earlier release records remain available through the Git history.

| Current artifact | SHA-256 |
|---|---|
| `complex-double-cap-lean-volume.zip` | `04ec5d6a47e8351f4e576eef5ca9ce3c6c66b821734a304c9e84317fea9dd8a8` |
| `complex-double-cap-lean-review.zip` | `a7cf2704780572918cc1ecce1fb3f1133d60a3237e6f7f983d3fb22ae9b2ff1e` |
| `review/complex-double-cap-lean-review.pdf` | `7102367362bdb246a58c5f10604ba33a14e2816cb915fa5d024721998837063f` |

### Historical candidate hashes

| Archive | Attribution revision SHA-256 |
|---|---|
| `complex-double-cap-lean-volume.zip` | `39b592680dfba11f4874c9a1c9c3dcceeacd81a59cda4761a5ca6dc3cc982213` |
| `complex-double-cap-lean-review.zip` | `9ca1c95fc2f9197b3462e27a230d8eff7109ebac0765150854bee72da173c8cd` |

The following digests identify the two earlier revisions.

| Local archive | Before licensing | Initial licensing revision |
|---|---|---|
| `complex-double-cap-lean-volume.zip` | `0501917b0b6a584ad5b2dcb6ce2978c51e0ecfcf0387ebe77e862f68ea5e4dfb` | `d64606ffd71a52d2e7068d81f3aff8a13d14f97885c9355608fca3c5aadeb329` |
| `complex-double-cap-lean-review.zip` | `f72743a5ecb761e23e3a6714d07bfbb951547d8650d6888446672a81a5402350` | `142d4f4dd45f5c4dd4922ad9687b230c1a4dbf10f4c453f203dc9466b7d9dc6d` |
