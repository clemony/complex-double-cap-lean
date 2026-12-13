# Mathematical dependencies and trust boundary

The diagrams follow **proof dependencies**. Imported modules can contain other results that a given proof never uses. A question mark denotes an unproved mathematical step. The [status table](PROOF_STATUS.md) links the declarations.

## Complex orthogonality

```text
Statement + OtherStatements + Basic
   ├─ Rays → FrameLaw → Incidence → TwoSet in d = 2
   │                       ├─ Bounds → unconditional 1/d upper bound
   │                       ├─ Montina → upper bound given TwoSet
   │                       └─ coupling + L² → actual symmetric contraction F
   │                                            │
   │                        compact F²   ───────┘ → compact F
   │                                                    │
   │         weak limits + positive supports ←───────────┘
   │             → closed downward mass region → maximizer given a violation
   │
   ├─ Caps + Coordinates + CapLaw → CapProbability → Attainment → sharp pairs
   │                                  ├─ lower bound in Montina
   │                                  └─ Gram + GramLaw → conditional pair representation
   │
   ├─ Projective + GramLift + Transport + GramLaw → Paired → feasible changes
   │          └─ Axial + AxialDerivative + Dilation ─────────┘ → Stationary
   │
   ├─ Moment + Axis → trace, sharp moment inequality and saturation
   └─ Tilt + Curvature → strict comparison and equality algebra

HermitianAlgebra + FrameDual + HermitianPositive → Generators → Integrated
   └─ FrameIntegrals + ObjectiveForm → contracted negative Hessian
HermitianFlow + IntegratedVariation → PairedHessian → contact_psd
GradientAxis + EigenEvaluation + stationarity + contact_psd → second_variation

maximizer + nonzero moment ? + second variation + moment bound + strict tilt
   → twoSet_reduction → TwoSet above dimension two, conditionally
   + stationarity + moment saturation → interior_rigidity, conditionally
   + dimension two + cap examples + sphere comparison → full_reduction
```

The comparison uses F on real-valued L² functions. The underlying space and all orthogonality tests are complex. The off-diagonal law is singular with respect to the product of the marginals. Its realization via the orthogonal component of a second independent sphere point does not discard the incidence condition. The latter is imposed **after** Gram–Schmidt. This distinction is needed for both the operator and the paired change of measure.

The two logical entry points for conditional statements are [Attainment.lean](XyeorexaFormalization/Attainment.lean) and [Stationary.lean](XyeorexaFormalization/Stationary.lean). The older `rigidity_reduction` takes an explicit stationarity hypothesis. The later `interior_rigidity` supplies its proof. Both the inequality and the rigidity conclusion now use the same open premise after applying square_compact and second_variation. The upper bound on the original sphere requires only the two-set inequality once the quotient and cap work are in place.

## Geometric volume

```text
finite POVMs and Born rule → well-defined common mass, finite approximation
     + PSD cone of decompositions with assigned costs
       → positive extension → real functional → Hermitian representation
       → finite_sdp → spectral decomposition → positive diagonal witness
              ├─ compact intersection for positive mass
              └─ normalize first → closed compression → compact endpoint
                           ↓
              Schur inequalities and singular-coordinate cases
                           ↓
 diagonal complex scaling + cap measure → ellipsoid volume and outer bound
                           ↓
           AM–GM + exact scalar gap / normalized endpoint product
                           ↓
                fixed upper bound and endpoint upper bound
                           +
 weighted cap quadratic test → PSD Gram rows → lower mass on a closed cap
       → strict decrease of radius → exact mass, including m = 1
       → finite subsets of the critical open cap fit at some positive mass
                           ↓
                         theorem2
```

The fixed-mass proof uses only the needed finite implication `m ≤ commonMass F → ∃ Y, DualMatrix F m Y` for 0 < m ≤ 1. A direct positive-extension proof supplies it. The formal identity expressing arbitrary common mass as an infimum over finite subsets is also checked, although the upper bound only needs antitonicity for that passage. For the endpoint the compact limit has a normalized positive direction and a nonpositive compression on each orthogonal complement. It need not have positive trace.

The supplemental [ExactDual.lean](XyeorexaFormalization/ExactDual.lean) proves the dual maximum directly from the finite extension and a trace characterization of positive semidefiniteness. The separate theorem `critical_mass_zero` uses both sharp bounds and strict decrease of the radius. Neither result is a premise of `theorem2`.

[Main.lean](Main.lean) traverses the types and values of project constants reachable from `Xyeorexa.theorem2`, following Lean's `ConstantInfo.getUsedConstantsAsSet`. It requires the declared theorem target, the functional extension, Hermitian representation and cap test to appear. It rejects occurrences of `TwoSet`, `Theorem3`, `Montina`, `Nonvanishing`, `SecondVariation`, `Stationarity`, `funk` or `Rigidity`. The Phase I traversal reached 270 project declarations. The external libraries predate these local definitions and cannot import them. This syntactic check supports the separation of the two proofs. It cannot rule out an equivalent restatement by meaning. The explicit mathematical construction and hypothesis review matter for that question.

The `--volume` entry point discovers the import closure of [Volume.lean](Volume.lean) from the two specified build targets. It compares this against the modules actually loaded, checks all their axioms, hashes only the relevant sources, build metadata and verification script, and optionally replays precisely that closure. Shared descriptions of orthogonality and basic sphere lemmas occur among these imports. The later operator, optimizer, stationarity and reduction modules are absent. The status of Theorem 3 cannot change the proof in this checkpoint.

## Trust and verification

* **Lean kernel.** The toolchain is [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The kernel checks declarations in its type theory, including universes, inductives, definitional equality, proof irrelevance and built-in quotient rules. Elaboration, classical reasoning, automation, algebra normalization and arithmetic tactics construct terms. No external solver result is an input theorem. The project contains no added axioms, incomplete proof terms, native decision proofs or externally supplied certificates.
* **`propext`** permits equality of logically equivalent propositions. This supports reasoning about predicates and sets by their membership conditions.
* **`Classical.choice`** obtains an element from a nonempty type. Representative choices, existential constructions, orthonormal bases and much of classical real analysis use choice. It supplies no regularity for an arbitrarily selected function.
* **`Quot.sound`** identifies classes of related representatives. Quotients are foundational for standard constructions in the library, including almost-everywhere equality classes used by L². The ray space itself is modeled by projector arrays.
* **Dependency checks.** `#print axioms` records named proof dependencies. In addition `Lean.collectAxioms` checks all declarations reported by the imported project modules against exactly the above three names. The Python driver compares the module list to every library source on disk. It checks the imports-only root, snapshots the sources and lock files and runs a supplementary text search. These are audit mechanisms, separate from kernel typechecking. An implication can pass every check while a hypothesis remains unproved.
* **Replay.** During development, invoking `leanchecker` once on the entire package on this Apple Silicon host exited with a segmentation fault (shell status 139), including a serial attempt. This is a checker execution failure. I used a fresh `leanchecker --verbose XyeorexaFormalization.<module>` process for each mathematical module with one Lean thread and at most two simultaneous processes. The driver requires a successful exit and a replay line naming the requested module. The root is an imports-only file. `Main.lean` and `Comparator.lean` are separately elaborated review entry points. The [record](verification/verified.log) captures the module results.
* **Remaining trust.** Replay uses the pinned Lean implementation and imported environments. It is not an independently implemented kernel or a rebuild of every Mathlib declaration from source. This run used standard Mathlib cache artifacts for the locked revisions. The compiler, kernel binary, dependencies, caches and host remain part of the operational trust base. The log and SHA-256 digests document what was run and detect source changes. They are not independent mathematical proofs.
* **Specification review.** The targets import no proof modules. Their correspondence to Xyeoréxa and Montina is reviewed by reading the original formulas and [STATEMENTS.md](STATEMENTS.md). The comparator is local and shares definitions with the implementation. No external comparator service certified the translation.

The third-party proof sources and adaptations are listed in [third_party/LeanShadow](third_party/LeanShadow/README.md). The [Mathlib dependency](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) is used under its upstream license. The Lean toolchain and Lake packages are installed dependencies, excluded from the source archive.
