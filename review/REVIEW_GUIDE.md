# Where to begin

Choose one question. A single mismatch between a hypothesis in the paper and a definition in Lean would be useful. Please record your reading before consulting the audit verdicts. Each reference below gives a file and first line. Library files are under `Source/XyeorexaFormalization/` in the ZIP and use the namespace `Xyeorexa` unless indicated.

## Extremal geometry and harmonic analysis

**Start with [Montina, p. 2](https://arxiv.org/pdf/1110.5944v2#page=2) and Xyeoréxa v1.2, pp. 6–8.** Compare [DoubleCapSpec.lean, 12 and 20](../XyeorexaFormalization/DoubleCapSpec.lean#L12) (`DoubleCapSpec.twoSets` and `.sphere`) with [Statement.lean, 67–84](../XyeorexaFormalization/Statement.lean#L67) (`pair`, `ν`, `TwoSet`, `Avoids`, `Montina`). Is this the intended incidence event? Does projecting compact cores in [Montina.lean, 59](../XyeorexaFormalization/Montina.lean#L59), `sphere_upper_of_twoSet`, cover every eligible sphere set?

**Then test the delicate steps.** [CompactSquare.lean, 12–23](../XyeorexaFormalization/CompactSquare.lean#L12) gives `twoStep_density` and `square_compact`. Examine d = 3. Trace [Nonvanishing.lean, 11](../XyeorexaFormalization/Nonvanishing.lean#L11), `nonvanishing`, and [PairedHessian.lean, 29](../XyeorexaFormalization/PairedHessian.lean#L29), `HermitianAlgebra.contact_psd`, into [SecondVariation.lean, 11](../XyeorexaFormalization/SecondVariation.lean#L11), `second_variation`. Does the contraction retain all required directions? Check the interior restrictions on `Rigidity` in [OtherStatements.lean, 29](../XyeorexaFormalization/OtherStatements.lean#L29).

## Quantum information theory

**Start with Xyeoréxa v1.2, pp. 3–5.** Compare [OtherStatements.lean, 39–70](../XyeorexaFormalization/OtherStatements.lean#L39) (`isPOVM`, `massValues`, `commonMass`, `finitePositive`) with [VolumeSpec.lean, 15–42](../XyeorexaFormalization/VolumeSpec.lean#L15) (`VolumeSpec.mass`, `.fixed`, `.endpoint`). Can the minimizing state vary by outcome? Is the finite-subset lower bound allowed to depend on the subset? Does the outer-measure conclusion still apply to an arbitrary S?

**Check a boundary example.** [Theorem2.lean, 15–20](../XyeorexaFormalization/Theorem2.lean#L15) gives `theorem2`, `fixed_mass` and `finite_endpoint`. Compare [ExactDual.lean, 52 and 73](../XyeorexaFormalization/ExactDual.lean#L52), `finite_dual_max` and `critical_mass_zero`. Can the critical open cap have zero common mass despite every finite nonempty subset having positive mass? Which extra argument would the communication converse still require?

## Lean and Mathlib

**Start with the specification.** [Comparator.lean](../Comparator.lean) prints the targets without importing the solutions. Check `σ`, `projector`, `μ` and `haar` in [Statement.lean, 25–55](../XyeorexaFormalization/Statement.lean#L25). Inspect `NullMeasurableSet`, real-valued outer measure and the inhabited, bounded sets underlying each infimum or supremum. [Volume.lean, 8](../Volume.lean#L8) checks `volume_statement_matches` by definitional equality.

**Trace the final terms.** [DoubleCap.lean, 8–20](../XyeorexaFormalization/DoubleCap.lean#L8) supplies all three arguments of [Stationary.lean, 38](../XyeorexaFormalization/Stationary.lean#L38), `full_reduction`, in `projective_and_montina`. Check `theorem3_direct`, `rigidity` and `montina_original`. Review [Main.lean, 82–124 and 187–210](../Main.lean#L82), then compare the six statements in [IndependentSpec.lean](../independent-audit/independent-lean/IndependentSpec.lean) with the printed Nanoda declarations. Which implications run only one way?

**Useful feedback** gives the source page, Lean declaration and a distinguishing example or missing implication. See [START_HERE.md](START_HERE.md) for inspection without a rebuild.
