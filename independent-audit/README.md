# Opus 5.5 audit of the Phase II proofs

The [report](AUDIT_REPORT.md) and [initial findings](INITIAL_FINDINGS.md) are the AI auditor’s original files, dated 13 December 2026. The [audited commit](PINNED_REVISION) is `0354011b89200cdd1c90bb1fe3227a9b18cd484b` (`phase-ii-verified`). This guide and [replay script](replay.py) were added during integration. The proof library imports no audit files.

The auditor wrote [six statements](independent-lean/IndependentSpec.lean) using Mathlib primitives and proved them **from the project theorems**. These proofs check the translation into a different mathematical vocabulary. Human review is still needed to judge the correspondence to the papers. The audit leaves priority, the communication protocols and the manuscript’s computational programs outside its scope.

## Questions for a human reviewer

For an independent first reading, compare the original sources with the definitions below before reading the verdict in the report. [STATEMENTS.md](../STATEMENTS.md) identifies the manuscript by hash. All manuscript page references are printed page numbers.

| Source | Lean comparison | Question |
|---|---|---|
| [Montina, Conjecture 2 and (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2) | [MontinaRaw](independent-lean/IndependentSpec.lean#L34) and [sphere](../XyeorexaFormalization/DoubleCapSpec.lean#L20) | Does the statement allow every measurable sphere set without a Hermitian-orthogonal pair, including sets without phase symmetry? Does it give the attained maximum for each dimension? |
| Xyeoréxa §05, p. 6 and §07, p. 8 | [TwoSetRaw](independent-lean/IndependentSpec.lean#L59), [SharpPairRaw](independent-lean/IndependentSpec.lean#L621) and [RigidityRaw](independent-lean/IndependentSpec.lean#L243) | Does sampling two columns of a single Haar unitary give the intended incidence law? Are the equality cases, dimensions and null-set qualifications exact? |
| Xyeoréxa §§02–04, pp. 3–5 | [Theorem2RawUpper](independent-lean/IndependentSpec.lean#L330) and [Theorem2RawAttain](independent-lean/IndependentSpec.lean#L455) | Do the quantifiers over finite POVMs and outcome assignments capture common mass? Check the measurable hull and the distinction between positivity for each finite subset and positivity for the whole set. |

The sphere, two-set and rigidity comparisons use `MeasurableSet` in the ambient Borel spaces. Read the project’s [sphere and two-set specifications](../XyeorexaFormalization/DoubleCapSpec.lean) and [rigidity statement](../XyeorexaFormalization/OtherStatements.lean#L29) for the full completed-measurable scope. Theorem 2 allows an arbitrary set of projectors. The [formal proof choices](../DECISIONS.md) also matter for anyone assessing the manuscript’s arguments in §§06–07A separately.

## Reading notes on report §5

* **F1, cutoff error.** [`cutoff_error`](../XyeorexaFormalization/Cutoff.lean#L21) proves an upper bound of δ^(d−2). The exact quantity δ^(d−2) in [numerical check 4](checks/numeric_checks.py#L174) is the integral of the original kernel over s ≤ δ. The [cutoff](../XyeorexaFormalization/Cutoff.lean#L9) retains the value (d−2)/((d−1)δ) on that region, of [mass δ^(d−1)](../XyeorexaFormalization/RadialDensity.lean#L36). Subtracting the retained integral gives an L¹ error of δ^(d−2)/(d−1) for 0 < δ ≤ 1. This last equality is an informal calculation. The formal [operator estimate and compactness proof](../XyeorexaFormalization/CompactSquare.lean#L17) need only the upper bound.
* **F2, nonvanishing.** In [`nonvanishing`](../XyeorexaFormalization/Nonvanishing.lean#L11) the zero-gradient assumption and maximality give vanishing to every order by induction. [`flat`](../XyeorexaFormalization/Orders.lean#L100) uses those estimates **and** analyticity to infer local constancy.
* **F3, second variation.** The Hessian has a [finite generator index](../XyeorexaFormalization/ObjectiveForm.lean). [`contact_psd`](../XyeorexaFormalization/PairedHessian.lean#L29) tests [all real linear combinations](../XyeorexaFormalization/FrameDirections.lean#L9) of those generators.

## Reproduce the comparison

Use the [pinned toolchain and dependencies](../README.md#reproduce-from-a-fresh-checkout-or-source-archive). From the repository root, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 -u independent-audit/replay.py
```

The script builds the project, compiles the archived source as `AuditSpec`, prints the six axiom reports, runs `leanchecker` on that module and sends 30 roots with their dependencies to Nanoda. It writes the export and checker output under `.lake/independent-audit/`. The [full dependency replay](leanchecker-fresh.log) in report §4.1 is a separate, longer run. To repeat that step, use `lake env leanchecker --fresh --verbose XyeorexaFormalization`. The [numerical checks](checks/numeric_checks.py) are optional and run with `python3 -I independent-audit/checks/numeric_checks.py`.

The [integration replay](../verification/opus-replay.log) used the existing dependency cache. Its export matched the original file byte for byte, with SHA-256 `530304fa9c54dc7232f30d916ad4e4f2390caaec79acf1914d6cd0207935f85f`. Export order matters. The script requests project declarations first and prints audit declarations first, matching the [archived Nanoda output](nanoda/nanoda-audit.log). Nanoda checked 70,788 declarations with only `propext`, `Quot.sound` and `Classical.choice` permitted. The numerical output also matched the [archived log](checks/numeric_checks.log).

## Archive boundaries

* The reports, revision, Lean source, numerical checks and original logs retain their original bytes. The [Nanoda config](nanoda/audit-config.json) changes only the machine-specific export path to a relative path.
* The exploratory [Probe.lean.txt](independent-lean/Probe.lean.txt#L21) preserves the original probe as text. Line 21 asks for the unknown constant `Matrix.piLp_equiv_toEuclideanCLM`. The other probes ran successfully with that line omitted. The comparison uses [`Matrix.toEuclideanCLM`](independent-lean/IndependentSpec.lean#L148).
* The original workspace retains the build clones, toolchain, caches, duplicate `AuditSpec.lean`, generated 550 MB export and reference texts. They are excluded from this archive. The source manuscript is supplied separately. The auditor’s Montina PDF has SHA-256 `eea01fc9b47e6534ea3aa31112155ed49497b1842d0ac4677af32700f466099f`.
