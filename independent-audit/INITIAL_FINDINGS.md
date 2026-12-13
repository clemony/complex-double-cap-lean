# Initial findings (recorded before consulting any prior audit material)

Recorded 2026-12-13 03:30 CST. At this point I had NOT opened `../audit/`, `../output/`,
`../Xyeoréxa — Independent Review.md`, the two "Formalization" prompt notes in the parent
folder, or the repository's DECISIONS/PROOF_STATUS/STATEMENTS/ROADMAP/DEPENDENCIES markdown.
Sources consulted: the Lean source at the pinned revision, the manuscript PDF (v1.2,
text extracted with macOS PDFKit), Montina arXiv:1110.5944 (downloaded,
sha256 eea01fc9…099f), Mathlib source at the pinned revision.

## Revision
- Repository: https://github.com/clemony/XyeorexaFormalization, HEAD
  `0354011b89200cdd1c90bb1fe3227a9b18cd484b` (fresh clone; matches the local copy).
- Toolchain leanprover/lean4:v4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Reproduced personally
1. Toolchain integrity: official `lean-4.36.0-darwin_aarch64.tar.zst` downloaded from GitHub,
   sha256 49acada8…deabd = GitHub's published digest; recursive diff vs the local elan
   toolchain is empty (lean, leanchecker, leanexport, nanoda_bin, lean4lean identical).
2. `lake build` (Mathlib cache) — success, 1:48.
3. Independent from-source build in a second clone with an empty XDG cache: 8713 Mathlib
   modules compiled from source, project built — success, 28 min. All 9230 `.olean` files
   (Mathlib, deps, project) are byte-identical to the cache-based tree.
4. `lake env lean Main.lean` / `Volume.lean` / `Comparator.lean` (scripts read first):
   all exit 0; 92 `#print axioms` lines all `[propext, Classical.choice, Quot.sound]`;
   "AXIOM AUDIT PASSED for 1628 declarations in 113 modules".
5. `leanchecker --fresh --verbose XyeorexaFormalization`: replays Init + Mathlib + project
   from scratch in the Lean kernel — EXIT 0 (31 min).
6. Auditor-authored restatements (`independent-lean/IndependentSpec.lean`,
   sha256 660797ec…7540) written from the primary sources using only Mathlib primitives,
   proved from the project's theorems; all depend only on the 3 standard axioms:
   - `MontinaRaw` (any Haar measure on ℂ^N, cone construction, Hermitian ⟂, double cap
     attains for every axis) ← `Xyeorexa.montina`, `Xyeorexa.montina_original`
   - `TwoSetRaw` (Mathlib `Matrix.unitaryGroup`, ANY left-invariant probability measure,
     raw measurable sets of projector matrices) ← `Xyeorexa.theorem3`
   - `RigidityRaw` ← `Xyeorexa.rigidity`
   - `SharpPairRaw` ← `Xyeorexa.sharp_pair`
   - `Theorem2RawUpper`, `Theorem2RawAttain` (infimum-free POVM/assignment formulation,
     outer measure as measurable superset) ← `Xyeorexa.fixed_mass`, `Xyeorexa.finite_endpoint`
7. Audit module compiled to `.olean`; `leanchecker --verbose AuditSpec` EXIT 0.
8. Nanoda 0.4.17 (bundled, hash-verified) on my own export (leanexport 3.1.0) of 30 targets
   (all principal theorems + my 6 restatements and their statements): "Checked 70788
   declarations with no errors"; axiom inventory exactly {propext, Quot.sound,
   Classical.choice}. Export sha256 530304fa…f85f.

## Static findings so far
- No `sorry/admit/axiom/native_decide/implemented_by/extern/unsafe/opaque` or metaprograms
  in library sources; `run_cmd` only in the three driver files (read; benign).
- Statement-level checks: `volume` on `EuclideanSpace ℂ (Fin d)` is
  `measureSpaceOfInnerProductSpace` (a genuine Haar measure); `Ray d` and `UnitVec d` carry
  subtype Borel structures; `Frame d` uses an explicit Borel instance; `haar d` is
  `haarMeasure ⊤` (probability). The pair law uses two columns of ONE Haar unitary.
- Pitfall examined: in this Mathlib, `Measure.map f μ` for non-AE-measurable `f` is a
  junk Dirac measure (not 0). Not triggered: `ray`, `pair` are continuous and the
  repository proves `MeasurePreserving` for both.
- Pitfall examined: real `sInf` junk values in `commonMass`. Not triggered for nonempty
  sets (Born scores ≥ 0; mass set nonempty). My infimum-free restatement confirms.
- Montina 2011, Conjecture 2 (p. 2): supremum of volumes of measurable subsets of the
  complex unit sphere with no orthogonal pair equals the volume of {|x·s|² > 1/2}
  (= 2^{1-N}). The Lean `Montina k` (with attainment) and my `MontinaRaw` match it.
- Minor: `DoubleCapSpec.sphere` uses `sSup`, which by itself would be weak (junk 0 for
  unbounded sets), but it is derived from `IsGreatest` and is not the primary statement.
- Tooling quirk: the bundled `lean4lean` cannot read this toolchain's `.olean` files
  ("incompatible header"), so it was not usable as a third kernel.

## Provisional verdicts (to be refined)
- Montina's conjecture (`montina`, `montina_original`): faithfully stated and
  independently verified (two kernels), modulo trust in Lean/Mathlib foundations.
- Theorem 3 (`theorem3`, `theorem3_direct`), rigidity, Theorem 2: same.

## Addendum (still before consulting prior audits): premise review, §4
- A (compactness): `square_compact` (CompactSquare.lean:21) proves `F∘F` compact for every
  d = j+3 ≥ 3 via `compact_of_radial` (Cutoff.lean:69): bounded continuous cutoffs of the
  zonal kernel k(s) = (d-2)/((d-1)s); operator-norm error ≤ L¹(ρ) error ≤ δ^(d-2) by a
  Schur-type bound with constant row/column laws (ZonalCompactness.lean:97). No L² estimate
  of the untruncated kernel is used; `dimension_three_not_L2` (DimensionThree.lean:49)
  proves the d = 3 kernel is NOT in L², so the proof cannot be relying on Hilbert–Schmidt.
  F compact from F² compact by self-adjointness (`funk_compact_of_square`).
- B (nonvanishing): `nonvanishing` (Nonvanishing.lean:11) for every n > 0 (d ≥ 3), for every
  C² objective h with h' > 0 at the contact mass. Order-of-vanishing induction
  (`delta_two`, `order_step`, `moment_order`) plus analyticity (`massFn_analytic`) and
  non-flatness (`area_not_flat`). d = 2 is handled separately (`twoSet_two`, Incidence.lean:60).
- C (second variation): `contact_psd` (PairedHessian.lean:29) proves the full negative
  Hessian matrix PSD over all traceless Hermitian directions from the maximality property;
  `second_variation` (SecondVariation.lean:11) then contracts it at an extremal eigenvector.
  The `SecondVariation` predicate consumed by the reduction (Variation.lean:29) is only the
  scalar consequence at a maximal axis, which is all the curvature contradiction needs.
- `full_reduction` (Stationary.lean:38) is instantiated with all three premises in
  DoubleCap.lean, so `projective_and_montina` carries no hypotheses (confirmed by its type
  and axioms).
- Numerical sanity checks of the manuscript's informal ingredients
  (`checks/numeric_checks.py`, log `checks/numeric_checks.log`): identity (1) to 1e-14 for
  d = 3..7; the Jacobian gradient/Hessian formulas by finite differences; two-step law
  Beta(1, d-2) (KS ≤ 0.006 at N = 40000, d = 3,4,5); L¹ kernel mass 1 and L² divergence only
  at d = 3; Monte Carlo cap masses 2^(1-d) and r^(d-1); v(m) inverts the tilted-POVM score of
  the closed cap to 1e-13. No discrepancy found.
