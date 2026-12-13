# Formal Verification of the Complex Double-Cap Conjecture and Sharp Geometric Volume Bounds

This independent Lean 4 project formalizes [Montina’s Conjecture 2](https://arxiv.org/pdf/1110.5944v2#page=2), a stronger two-set inequality on complex projective space and sharp volume bounds for quantum state exclusion.

**Start with the [technical introduction and specialist guide](review/complex-double-cap-lean-review.pdf)** or the [instructions for independent review](review/START_HERE.md). The source manuscript is [*Xyeoréxa v1.2*](https://doi.org/10.5281/zenodo.25132741), *The classical cost of a quantum state when the measurement comes later*. The [provenance record](review/PROVENANCE.md) distinguishes the manuscript’s contributors from the verification team and discloses the use of AI. The [statement review](STATEMENTS.md) identifies the supplied PDF. Citations use printed pages.

The repository is `complex-double-cap-lean`. The historical Lean library `XyeorexaFormalization` and namespace `Xyeorexa` retain their names so the checked imports and declaration references remain stable.

| Claim | Formal result |
|---|---|
| Theorem 3, §05, p. 6 | **Proved for all d ≥ 2.** For completed-measurable projective sets of zero Haar incidence the sum of the (d−1)-st roots of the masses is at most 1. Complementary open caps attain equality. |
| Interior equality, §07, p. 8 | **Proved for d ≥ 3** when both masses are in (0,1). The sets agree almost everywhere with complementary caps sharing an axis. |
| Montina, Conjecture 2 and (3) | **Proved for all N ≥ 1.** The greatest mass of a completed-measurable sphere set containing no Hermitian-orthogonal pair is 2^(1−N). Every strict cap with squared overlap greater than 1/2 attains it. No phase invariance is assumed. |
| Theorem 2, §§03–04, pp. 4–5 | **Proved for all d ≥ 2.** The sharp outer-volume bound includes the fixed-mass and finite-subset cases. The attaining critical open cap has common mass zero as a whole. |

## First review

Read [DoubleCapSpec.lean](XyeorexaFormalization/DoubleCapSpec.lean) and [VolumeSpec.lean](XyeorexaFormalization/VolumeSpec.lean) alongside the manuscript. The ambient measure and ray model are in [Statement.lean](XyeorexaFormalization/Statement.lean). The original targets also use [OtherStatements.lean](XyeorexaFormalization/OtherStatements.lean) and [Basic.lean](XyeorexaFormalization/Basic.lean). The specification modules import no solution files.

The final proofs in [DoubleCap.lean](XyeorexaFormalization/DoubleCap.lean) and [Theorem2.lean](XyeorexaFormalization/Theorem2.lean) have these types.

```lean
Xyeorexa.projective_and_montina : Xyeorexa.FullProjectiveClaim ∧ Xyeorexa.MontinaConjecture
Xyeorexa.theorem3_direct : DoubleCapSpec.twoSets
Xyeorexa.montina_original : DoubleCapSpec.sphere
Xyeorexa.theorem2 : Xyeorexa.Theorem2
```

All arguments of [`full_reduction`](XyeorexaFormalization/Stationary.lean) are supplied. The [status table](PROOF_STATUS.md) links individual lemmas. [DECISIONS.md](DECISIONS.md) explains where the proof uses a different argument, especially for nonvanishing. [DEPENDENCIES.md](DEPENDENCIES.md) records the dependency graph and trust assumptions. [ROADMAP.md](ROADMAP.md) records the milestones.

## Independent audit and expert review

The [Opus 5.5 audit](independent-audit/AUDIT_REPORT.md) examined the Phase II checkpoint `0354011`. Its [six Lean comparisons](independent-audit/independent-lean/IndependentSpec.lean) express the results in terms of cone volume, columns of unitary matrices and finite measurement assignments. Their proofs use the project theorems. The [review guide](independent-audit/README.md) lists the questions for a human reader, corrections to the report and instructions for replaying the comparisons. The audit is AI-generated and separate from the proof library.

## Reproduce from a fresh checkout or source archive

Use a machine with Python 3, Git, elan, network access for the first dependency fetch and disk space for the Lean and Mathlib caches. Run these commands in the directory containing `lakefile.toml`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
lake exe cache get
python3 -u scripts/verify.py --replay --jobs 2
python3 -u scripts/nanoda.py
```

Lean is pinned to `leanprover/lean4:v4.36.0`. Mathlib is pinned to [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Keep [lake-manifest.json](lake-manifest.json) for the transitive revisions. Both Python drivers use the standard library. The first driver accepts `--jobs 1` for serial replay. The second expects the pinned toolchain to include `leanexport` and `nanoda_bin`.

For a quicker inspection after fetching dependencies, run

```sh
lake build
lake env lean Comparator.lean
lake env lean Volume.lean
lake env lean Main.lean
```

[Comparator.lean](Comparator.lean) prints the specifications in isolation. [Volume.lean](Volume.lean) checks the second transcription of Theorem 2 by definitional equality and verifies the two attaining constructions. [Main.lean](Main.lean) checks the types and axiom reports, traverses the dependencies of both main results and audits every imported project declaration. Lake's module-system recommendations in the log are build warnings.

The [verification index](verification/README.md) lists the checkpoints, counts and file checks. The [clean project run](verification/phase-ii.log) records module coverage, axiom inspection, module-by-module Lean kernel replay and source hashes. [Nanoda](verification/phase-ii-nanoda.log) checks the transitive proof exports independently in Rust and prints the chosen roots. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The source archive omits build outputs and large exported term files. They are regenerated locally under `.lake/`.

For independent inspection of the exported definitions, after the full Nanoda run use

```sh
"$(lean --print-prefix)/bin/nanoda_bin" verification/read-statements.json
```

Compare the [Rust checker’s rendering](verification/exported-statements.log) with [the independent source specification](XyeorexaFormalization/DoubleCapSpec.lean). The configuration hides proof bodies when printing. The checker still checks the proof terms. The underscores in its rendered output are display placeholders.

## Review Theorem 2 separately

The annotated local tags `phase-i-verified` and `theorem2-standalone` preserve the original checkpoint and the isolated entry point. The [Phase I log](verification/verified.log) and the [manifest of the original sibling audit](verification/original-audit.sha256) are preserved. [VOLUME.md](VOLUME.md) gives standalone review instructions. With the pinned dependencies available, run

```sh
python3 -u scripts/verify.py --volume --replay --jobs 2
python3 -u scripts/nanoda.py --volume
```

To build a separate source archive, run `python3 scripts/package_volume.py complex-double-cap-lean-volume.zip` with an unused output filename. It verifies all 35 recorded inputs against the [standalone log](verification/volume.log) and includes just the 30 required library modules. The [volume export check](verification/volume-nanoda.log) covers the theorem, both parts, exact finite duality and the zero-mass endpoint distinction.

## Scope

The independent proof uses an analytic order argument on the open set of invertible operators. The alternative maximum-principle proof on p. 9 is discussed informally. The later communication protocols, computational programs and claims of priority are outside the formal theorem set. Correspondence between the original mathematics and the definitions still merits human review. See the [verification limits](DEPENDENCIES.md#trust-and-verification) and [LeanShadow attribution](third_party/LeanShadow/README.md).
