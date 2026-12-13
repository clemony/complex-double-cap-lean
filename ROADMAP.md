# Research plan and milestones

The primary target is [Theorem 3 and Montina's sphere problem](STATEMENTS.md#complex-two-set-inequality-and-sharpness). The secondary target, Theorem 2, now has a complete proof in the independent specification. See [the dependency map](DEPENDENCIES.md) and [the status table](PROOF_STATUS.md) for the distinction between open premises and checked implications.

## Feasibility investigation

The supplied project was a starter library pinned to Lean 4.36.0. I retained this toolchain, locked the corresponding Mathlib release and fetched its compiled cache. I examined the available Mathlib sources and the related real proof before choosing representations. The source search was targeted. It did not identify a ready-made proof of the complex two-set inequality or a previous formalization of this manuscript. That search does not establish priority.

| Part | Available infrastructure | Development required here | Difficulty |
|---|---|---|---|
| Projective model | Complex Euclidean space, inner products, projectivization, compact subspaces, Haar and radial measure | Measured quotient by rank-one projectors, phase fibers, ordered two-column coupling, completed-measurable comparison | Moderate |
| Cap and ellipsoid laws | Polar coordinates, complex disk area, Fubini, Haar uniqueness | Transverse sections, anisotropic complex scaling, singular-coordinate cases | High |
| State exclusion | Matrix PSD order, spectral theorem, cone extension, compact sets | Dual construction for the exact nested infima, witness normalization, Schur analysis and endpoint sharpness | High |
| Hermitian contractions | Matrix units, trace and Gram factorization, Bochner integration | Centered weighted generators, two completeness formulas, positivity and the complex coefficient | High |
| Optimizer | L², compact operators, weak limits and abstract coupling results | Genuine incidence operator, downward closed mass region, tilt and interior selection | High, conditional on compactness |
| Legal variations | Radial Haar change of variables and differentiation on compact parameter spaces | Complex determinant, phase descent, Gram–Schmidt transport and the actual axial first derivative | High |
| Compactness of F² | Real-sphere proof strategy, one-step law and one-coordinate marginal | Complex two-step law with orbit identification, singular-kernel approximation on L² | Very high, open |
| Second variation and nonvanishing | Matrix identities, first derivative, smooth scalar tilt | Full C² group calculation, contracted second-order maximum test, barrier and nonconstancy | Very high, open |

The related real result is [Ibiapina et al., Theorem 1.1 and formalization discussion, pp. 2, 5](https://arxiv.org/pdf/2610.27523v1#page=5). Its [LeanShadow source](https://github.com/allenibiapina/LeanShadow/tree/19deb3ed555cc8404958c1804f9b29898a918d10) uses Lean 4.33.0. General arguments carried over after local adaptation and typechecking. The real latitude distribution, antipodal quotient, real Hessian factors and real orthogonality relation cannot be substituted for their complex counterparts. [Provenance and license](third_party/LeanShadow/README.md) cover the reused material.

## Implementation order

1. Specify the space, measure, pair law, two-set inequality, equality conditions, sphere maximum and volume problems in modules independent of proof files.
2. Test the interpretation by proving the low-dimensional cases, bounds from one Haar frame, the sphere reduction and the sharp cap constructions.
3. Develop the independent Hermitian and scalar calculations. Use the explicit cap distribution to prove the sharp moment bound with a saturation criterion. Prove the compactness-to-maximizer implication, construct the strict tilt and reduce the remaining problem to named propositions.
4. Close Theorem 2 using ordered extension, complex ellipsoids, normalized compact intersections and a cap test. Then prove the exact finite dual maximum, including mass zero, as a separate check.
5. Return to the primary target. Prove null-incidence transport by a conditional Gram–Schmidt construction and derive stationarity by differentiating actual axial image volumes. Integrate the matrix identity without presuming it is already the full Hessian.
6. Check the comparator, every library module, axiom dependencies, Theorem 2 independence, and source hashes. Preserve the verified source separately from build caches.

## Remaining work in priority order

These are proposed proof strategies. None supplies a theorem by assumption.

1. **Close compactness for d ≥ 3.** Use `gram_law` to describe the conditional step on the orthogonal complement. Identify the two-step law on continuous test functions by conditioning on the middle point and using transitivity on pairs of fixed squared overlap. The cap law in dimension d−1 gives the corresponding radial distribution. Extend the resulting pairing identity to L². For a cutoff δ near overlap one, prove a uniform row and column tail bound δ^(d−2) and compactness of the bounded truncations. This includes d = 3, where Hilbert–Schmidt integrability of the full kernel fails. A proof of `IsCompactOperator ((funk (j+1)).comp (funk (j+1)))` would make the maximization step unconditional.
2. **Close second variation at a contact.** Work on a finite real parameter space generated by the explicit trace-free Hermitian family. Prove the twice-differentiated volume identity for all generators and their sums and use polarization. Establish the negative objective Hessian as a PSD coefficient matrix, handle the real-to-complex positivity step and apply `explicit_positive` and `explicit_integral`. Identify the gradient pairing as the negative axis moment and show the chosen maximizing vector is a minimizing eigenvector. The required endpoint of this step is `SecondVariation (j+1)`.
3. **Close nonvanishing.** The §07A barrier is the preferred route. First prove nonconstancy of the volume under projective dilation for an interior Borel set. Establish smooth local charts and a uniform positive barrier on compact annuli. Prove the maximum and continuation argument with no regularity assumption on the eigenvector selection. The alternative analytic proof and its extra order estimates are discussed in [DECISIONS.md](DECISIONS.md). The target is `Nonvanishing (j+1)`.
4. **Discharge the three arguments of `full_reduction` and rerun the audit.** Before claiming completion, check that the resulting declaration states the full independent proposition with no mathematical hypotheses and that the standalone specification still agrees with both sources.
