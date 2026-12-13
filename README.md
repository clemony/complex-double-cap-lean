# Xyeoréxa in Lean 4

This project independently formalizes the geometric claims in Xyeoréxa, revision 1.2. The reference copy is identified by its SHA-256 digest in [the statement review](STATEMENTS.md). Printed page numbers in the manuscript are one greater than the corresponding PDF page numbers in that copy.

| Question | Result in this checkpoint |
|---|---|
| Theorem 3, §05, p. 6 | **Open for d ≥ 3.** Proved for d = 2. Complementary cap examples, the correct incidence law, admissibility of projective deformations, stationarity and the moment bound are proved in general. [One premise remains](PROOF_STATUS.md#premises-of-full_reduction) for the inequality and interior rigidity. |
| [Montina, Conjecture 2 and (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2) | The implication from Theorem 3 to the original sphere maximum is proved. The maximum is unconditionally proved in dimensions one and two. Attainment of the proposed value is proved in every dimension. |
| Theorem 2, §§03–04, pp. 4–5 | **Proved for every d ≥ 2.** Both the fixed-mass bound and finite-subset endpoint include attainment. The critical open cap has zero common mass over the whole cap. The outer-measure estimates allow arbitrary sets. No open premise from Theorem 3 occurs in the proof. |

Start with [PROOF_STATUS.md](PROOF_STATUS.md) for a result-by-result account, [STATEMENTS.md](STATEMENTS.md) for the quantifiers and measures, [DEPENDENCIES.md](DEPENDENCIES.md) for the proof graph and trust assumptions, [DECISIONS.md](DECISIONS.md) for proof choices and [ROADMAP.md](ROADMAP.md) for the research plan.

## Review Theorem 2 alone

The annotated local tag `phase-i-verified` retains the initial checkout and its logs. The tag `theorem2-standalone` isolates the geometric result. With the pinned dependencies available, run

```sh
python3 -u scripts/verify.py --volume --replay --jobs 2
```

The minimal Lean commands are `lake build XyeorexaFormalization.VolumeSpec XyeorexaFormalization.ExactDual` followed by `lake env lean Volume.lean`. [VolumeSpec](XyeorexaFormalization/VolumeSpec.lean) restates the score, extremal statements and witnesses from the manuscript. [Volume.lean](Volume.lean) checks definitional equality, the two sharpness conclusions and the imported axioms. Its transitive imports omit the optimizer, the variations and the incidence operator. The [standalone record](verification/volume.log) includes 441 declarations and separate replay of 30 modules. The [original audit manifest](verification/original-audit.sha256) describes the untouched sibling directory, outside this repository.

## Reproduce the checks

Use a machine with Git, Python 3, elan, network access for the first dependency fetch, and space for the Lean and Mathlib caches. Run these commands from the directory containing `lakefile.toml`. The first Lean command can install the pinned toolchain via elan. The existing checkout here already has its cache.

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
lake exe cache get
python3 -u scripts/verify.py --replay --jobs 2
```

Lean is pinned to `leanprover/lean4:v4.36.0`. The Mathlib commit is [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The transitive revisions are in [lake-manifest.json](lake-manifest.json). Keep the lock file for this check. The Python driver uses the standard library. Set `--jobs 1` for serial replay. Setting the Lean thread count controls each Lean process, while the replay driver bounds concurrent checkers separately.

For a quick local review after fetching the dependencies, run the three checks directly.

```sh
lake build
lake env lean Comparator.lean
lake env lean Main.lean
```

[Comparator.lean](Comparator.lean) imports only the specification and prints the measures and propositions. [Main.lean](Main.lean) typechecks key results against those definitions, prints theorem types and axiom reports, walks local dependencies of Theorem 2, and scans declarations across the library. [scripts/verify.py](scripts/verify.py) additionally checks that every project module is included, verifies source hashes before and after the run and optionally invokes Lean's `leanchecker` in a separate process for each mathematical module. The library root contains imports only. Lake may recommend the newer module system for Mathlib imports. Those are build warnings.

The [Phase I verification record](verification/verified.log) includes the commands' results, audit coverage, replay status and SHA-256 hashes. It records one run. Re-execution from source is the way to verify it independently. The account of the package-level checker failure and the limits of the replacement checks is in [DEPENDENCIES.md](DEPENDENCIES.md#trust-and-verification).

## Reading the proofs

* [Theorem2.lean](XyeorexaFormalization/Theorem2.lean) closes the geometric bound. Start with `Xyeorexa.theorem2 : Xyeorexa.Theorem2`. [ExactDual.lean](XyeorexaFormalization/ExactDual.lean) also proves the exact finite dual maximum and the zero-mass endpoint distinction.
* [Stationary.lean](XyeorexaFormalization/Stationary.lean) closes the first-order condition and states `full_reduction` with its three premises. [Variation.lean](XyeorexaFormalization/Variation.lean) spells out the local hypotheses. [CapProbability.lean](XyeorexaFormalization/CapProbability.lean) proves the exact cap law. [Attainment.lean](XyeorexaFormalization/Attainment.lean) derives sharp pairs and the sphere implication.
* [Integrated.lean](XyeorexaFormalization/Integrated.lean) proves equation (1) for the stated gradient and Hessian integrals using a concrete weighted family. [SecondVariation.lean](XyeorexaFormalization/SecondVariation.lean) combines the full negative Hessian test with the gradient eigenvector calculation.

Adaptations from the real-sphere formalization LeanShadow have [source hashes, licensing and change notes](third_party/LeanShadow/README.md). No manuscript verification programs or external theorem certificates are used by the proofs. The project addresses the stated geometry and its implication for Montina. It does not attempt a Lean verification of the later communication protocols.
