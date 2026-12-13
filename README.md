# Complex Double-Cap Conjecture — Lean 4 Formalization

**How large can a set of complex unit vectors be if it contains no orthogonal pair?** In complex dimension $N \ge 1$, the Lean theorem gives the greatest normalized surface measure as $2^{1-N}$. For any unit vector $z$, the open cap $|\langle z,x\rangle|^2 > 1/2$ attains it. The set may be measurable in the completion and need not be invariant under phase rotations.

This independent Lean 4 project checks the geometry in [*Xyeoréxa v1.2*](https://doi.org/10.5281/zenodo.25132741), *The classical cost of a quantum state when the measurement comes later*, and the extremal claim in [Montina’s Conjecture 2 and equation (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2). **Human review is invited.** The proofs establish the formal statements below. Their correspondence to the original problems and the historical priority of the arguments remain questions for readers.

## First reading without Lean

Start with the [three-page brief](review/complex-double-cap-lean-review.pdf) or the [specialist guide with source links](review/REVIEW_GUIDE.md). Compare the hypotheses in the specification column with the papers before reading the proofs. Manuscript references use printed pages. [Edition details and source hashes](review/PROVENANCE.md) distinguish the two PDFs.

| Question | Specification to inspect | Proved declaration |
|---|---|---|
| Montina, p. 2. Is exclusion pointwise for every pair on the sphere? | [`DoubleCapSpec.sphere`](XyeorexaFormalization/DoubleCapSpec.lean#L20) defines the admissible volumes and exhibits a cap attaining the supremum. | [`Xyeorexa.montina_original`](XyeorexaFormalization/DoubleCap.lean#L20) |
| Theorem 3, p. 6. What makes incidence zero? | [`twoSets`](XyeorexaFormalization/DoubleCapSpec.lean#L12) uses the first two columns of **one Haar unitary**. For $d \ge 2$, the sum of the $(d-1)$st roots of the two ray masses is at most one. [Complementary open caps](XyeorexaFormalization/OtherStatements.lean#L21) attain equality. | [`theorem3_direct`](XyeorexaFormalization/DoubleCap.lean#L18) and [`projective_and_montina`](XyeorexaFormalization/DoubleCap.lean#L8) |
| Interior equality, p. 8. Which sets are rigid? | [`Rigidity`](XyeorexaFormalization/OtherStatements.lean#L29) requires $d \ge 3$ and both masses strictly between zero and one. Equality gives complementary caps about one axis up to null sets. | [`rigidity`](XyeorexaFormalization/DoubleCap.lean#L14) |
| Theorem 2, pp. 3–5. Does positivity on every finite nonempty subset imply a uniform lower bound? | [`VolumeSpec`](XyeorexaFormalization/VolumeSpec.lean#L15) treats arbitrary ray sets by outer measure for $d \ge 2$. A closed cap attains the fixed positive mass bound. The critical open cap attains $d^{1-d}$ under finite-subset positivity and has zero common mass as a whole. | [`theorem2`](XyeorexaFormalization/Theorem2.lean#L15) and [`critical_mass_zero`](XyeorexaFormalization/ExactDual.lean#L73) |

[Statement.lean](XyeorexaFormalization/Statement.lean) defines the sphere, rays and probability laws. [OtherStatements.lean](XyeorexaFormalization/OtherStatements.lean#L39) defines finite measurements and common mass. Compare the [statement analysis](STATEMENTS.md), [printed specifications](independent-audit/comparator-run.log) and [proof status](PROOF_STATUS.md).

## What the checks establish

The verified proof checkpoint is **`0354011b89200cdd1c90bb1fe3227a9b18cd484b`**. The only difference in the 120 proof inputs here is a [three-line LeanShadow credit](XyeorexaFormalization/HermitianFlow.lean#L1). The [release checks](RELEASE.md#reproduction-and-evidence) cover the annotated version. [DoubleCap.lean](XyeorexaFormalization/DoubleCap.lean#L8) supplies compactness, nonvanishing and the full second variation to [`full_reduction`](XyeorexaFormalization/Stationary.lean). [Proof choices](DECISIONS.md) explains the alternative analytic argument. No uniqueness of sphere maximizers, communication protocol, computational certificate from the manuscript or priority claim is certified here.

* **Lean** audited 1,628 project declarations in 113 modules and replayed all 112 mathematical modules. The remaining module contains imports only. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
* **Nanoda**, a separate Rust kernel, checked the exported dependencies of 16 named results, 70,657 declarations in all. [Verification records](verification/README.md) and the [trust assumptions](DEPENDENCIES.md#trust-and-verification) distinguish project replay, imported dependencies and export fidelity.
* **Opus 5.5** independently restated [six results](independent-audit/independent-lean/IndependentSpec.lean) and derived them **from the project proofs**. Its separate export has 30 roots and 70,788 declarations. Read the [scope and corrections](independent-audit/README.md) alongside the [AI audit](independent-audit/AUDIT_REPORT.md). Some comparisons restrict to Borel sets.

Caitlin initiated and supervised the project. Astra 6.3 and specialist AI agents developed the formalization, GPT-6.2 ChatGPT helped coordinate the research, and Opus 5.5 conducted the separate audit. See [contributor roles](review/PROVENANCE.md#who-did-what). No human peer review or institutional endorsement is claimed.

## Reproduce from a fresh checkout or source archive

Use Git, Python 3, [elan](https://github.com/leanprover/elan), a POSIX shell and internet access for the initial fetch. Run from the directory containing `lakefile.toml`. Keep [Lean 4.36.0](lean-toolchain) and the [lock file](lake-manifest.json) with [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Allow room for Mathlib and two exports of about 550 MB each.

```sh
python3 scripts/check_release.py
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
lake exe cache get
python3 -u scripts/verify.py --replay --jobs 2
python3 -u scripts/nanoda.py
python3 -u independent-audit/replay.py
```

The first command checks this distribution without Lean. Use `--jobs 1` for serial module replay. The pinned toolchain must include `leanchecker`, `leanexport` and `nanoda_bin`. The final command replays the audit comparisons separately. The [recorded output](review/REPLAY.txt) gives expected counts and export digests.

For a shorter inspection after fetching dependencies, run `lake build`, then `lake env lean Comparator.lean`, `lake env lean Volume.lean` and `lake env lean Main.lean`. These print the specifications, compare the volume statement and audit declaration dependencies. After the full Nanoda run, `"$(lean --print-prefix)/bin/nanoda_bin" verification/read-statements.json` prints the [exported statements](verification/exported-statements.log) with proof bodies hidden.

### Review Theorem 2 separately

[Standalone instructions](VOLUME.md) use only the 30 required library modules. After the dependency fetch, run

```sh
python3 -u scripts/verify.py --volume --replay --jobs 2
python3 -u scripts/nanoda.py --volume
```

To build that source subset, use `python3 scripts/package_volume.py complex-double-cap-lean-volume.zip` with an unused output path. It checks the 35 [pinned inputs](verification/volume.log). The [five-root replay](verification/volume-nanoda.log) includes finite duality and the zero-mass example.

## Citation and reuse

Use [CITATION.cff](CITATION.cff) and identify the Git revision inspected. Cite the manuscript and [LeanShadow](third_party/LeanShadow/README.md) separately. See the [release record](RELEASE.md) for checkpoint IDs, inventory boundaries and archive differences. The historical library `XyeorexaFormalization` and namespace `Xyeorexa` retain their names.

[Apache 2.0](LICENSE) applies to the project's original contributions where rights permit. Separate permissions cover the [original informal audit](LICENSING.md#original-informal-audit) and the [Opus 5.5 formalization audit](LICENSING.md#opus-55-redistribution). Preserve attribution and respect third-party rights. See [LICENSING.md](LICENSING.md) and [NOTICE](NOTICE) for the scope, credits and other materials.
