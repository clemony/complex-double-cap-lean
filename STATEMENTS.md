# Statement review

The reference is **Xyeoréxa**, audit revision 1.2, 12 December 2026, SHA-256 `63c2b049583e0feeb4f28f923ef572e62544e4d91d5b093cce640236e2e0b5e0`. Page numbers below are printed page numbers. For §§02–07A subtract one from the printed page number to locate the corresponding page of the supplied PDF.

The comparator consists of [Statement.lean](XyeorexaFormalization/Statement.lean), [OtherStatements.lean](XyeorexaFormalization/OtherStatements.lean) and their [imports-only and target wrapper](XyeorexaFormalization/Basic.lean). These files depend on Mathlib and on no project proof. They include the elementary instance proofs needed to define Haar probability on the actual group. To inspect the propositions in isolation after building, run `lake env lean Comparator.lean`. The separate [audit entry point](Main.lean) checks that the named implementations have the indicated types.

## Conventions

* The manuscript writes n = d − 1. Most top-level Lean statements use a natural number `n` with **d = n + 2**. Thus the root exponent is 1/(n+1), the cap power is n+1, and d−2 = n. `Rigidity j` starts at d = j + 3. In `Montina k`, `cap k`, `radiusSq k` and the scalar calculation, d = k + 1. An unconstrained dimension argument `d` is the actual complex dimension.
* `Vec d` is ℂᵈ with its Hermitian Euclidean norm. Mathlib's complex inner product is conjugate-linear in the first argument. `UnitVec d` is the norm-one sphere with its induced Borel structure. The probability `σ d` is the normalized surface measure obtained by the real radial decomposition of volume on the underlying 2d-dimensional Euclidean space. The formal probability instances require positive dimension.
* The ray map sends x to the array (xᵢ conjugate(xⱼ))ᵢⱼ. `Ray d` is its range in the space of complex arrays with the subspace topology and Borel structure. This concrete quotient has the right fibers by `ray_eq_iff` and the quotient topology by `quotient_ray`. `μ d` is the pushforward of σ. The law agrees with that of any fixed column of a Haar unitary by `column_law`.
* `Frame d` is the unitary group of continuous complex linear endomorphisms. Haar measure is normalized using the whole compact group. `ν n` is the joint law of projectors onto columns 0 and 1 of **one** Haar draw. `fst_law`, `snd_law`, `swap_law`, `act_ortho` and `any_pair_law` check this convention. Orthogonality of independent points would be a different null event.
* `NullMeasurableSet A m` means membership in the completion of the Borel measure m. `m.real A` is the real value of the underlying measure on a set. Probability ensures finiteness. Applied to an arbitrary set without measurability, this is the outer measure. The two-set and sphere assertions impose completed measurability. The volume theorem imposes no measurability on S.

## Complex two-set inequality and sharpness

[Statement.lean](XyeorexaFormalization/Statement.lean), `TwoSet`, `Theorem3`. Theorem 3 (§05, p. 6) quantifies over every d ≥ 2 and every pair of completed-measurable ray sets A and B. If ν(A × B) = 0, the sum of the two (d−1)-st roots of their μ-masses is at most one. The condition allows pointwise orthogonal pairs on a set of incidence measure zero. Neither compactness, regular boundaries, positive masses, nor equality of the sets is required.

[OtherStatements.lean](XyeorexaFormalization/OtherStatements.lean), `SharpPair` and `Rigidity`. The open cap of squared radius r and axis z uses the strict inequality |⟨z,x⟩|² > 1−r. For all axes and every r ∈ [0,1], the proposed sharp pair uses r and 1−r. Its masses are r^(d−1) and (1−r)^(d−1). For d ≥ 3 and both masses strictly interior, equality forces such a pair modulo null sets (§07, p. 8). The quantified axis and radius are shared. The specification makes no uniqueness claim at the endpoints or in dimension two. `FullProjectiveClaim` groups these three assertions for comparison.

## Montina

[Montina, arXiv 1110.5944v2, Conjecture 2 and equation (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2). The assertion concerns the largest volume of a measurable subset of the unit sphere in ℂᴺ that contains no Hermitian-orthogonal pair. `Montina k` says the attainable real masses have greatest element (1/2)^k, where N = k+1. This proves both an upper bound and attainment whenever established. The k = 0 case is recorded separately. `Avoids` quantifies over every pair of points in S. S need not contain whole phase circles. This comparator targets the value and the proposed attaining shape. It does not add a classification of every maximizing sphere set.

The formal implication uses a compact K inside S, whose ray image is compact. The image contains no orthogonal ray pair because multiplying either representative by a unit scalar preserves zero inner product. Its incidence with itself vanishes. The image mass dominates σ(K), and inner approximation on the completed sphere recovers σ(S). The complementary lower bound comes from the strict cap of squared radius 1/2. This argument avoids making any claim about the measurability of the image of an arbitrary completed-measurable set.

## Independent volume theorem

A second transcription in [VolumeSpec.lean](XyeorexaFormalization/VolumeSpec.lean) imports only the shared ambient model and Mathlib. Compare its `mass` to §02 on printed p. 3 and its `fixed` and `endpoint` to §§03–04 on printed pp. 4–5. It expands the POVM conditions, both infima, radius and ray images in place. Its k is d−2. [Volume.lean](Volume.lean) checks `Theorem2 = VolumeSpec.target` by reflexivity and instantiates both parts separately. Shared choices for the complex sphere, projectors, probability and outer measure still require human review.

[OtherStatements.lean](XyeorexaFormalization/OtherStatements.lean), `FixedMass`, `FiniteEndpoint`, `Theorem2`. Theorem 2 (§§03–04, pp. 4–5) starts at d ≥ 2. The finite-measurement convention is stated in §02, p. 3. `isPOVM E` means an arbitrary finite family of positive semidefinite complex matrices with sum I. Indexing by Fin k loses no finite family. For d > 0 the zero-slot family cannot sum to I. `born x E` is the real part of tr(E Pₓ). `born_ray_eq_quadratic` identifies it with the conventional quadratic form. The real order on Hermitian matrices is expressed by positive semidefiniteness. No rank-one or projective restriction is imposed on the effects.

For nonempty S, `commonMass S` takes first the infimum over x ∈ S for each effect, then the sum of those infima, then the infimum over all finite POVMs. There is no attainment assumption. Nonemptiness and lower bounds for these sets of scores are verified in [CellMass.lean](XyeorexaFormalization/CellMass.lean). The endpoint quantifies over nonempty finite F ⊆ S, precisely where the manuscript defines m(F). For the empty S the endpoint volume bound follows immediately.

* For every 0 < m ≤ 1, the target is that m(S) ≥ m implies μ*(S) ≤ v(m)^(d−1), with v(m) = ((√(d−m) − √((d−1)m))/d)². The claimed sharp construction is the **closed** cap with this squared radius. The target checks its mass equals m, including m = 1.
* If every nonempty finite F ⊆ S satisfies m(F) > 0, the bound is (1/d)^(d−1). It is attained by the **open** cap of squared radius 1/d. No uniform lower bound over finite subsets is required. The inequality m(S) ≥ 0 is insufficient.

The semantic comparison from formulas in the papers to these Lean types is a human mathematical judgment. Typechecking the comparator guards against substituting a different proposition downstream. It does not itself verify the translation or serve as an independent external comparison certificate.

## Direct dimension and supremum checks

[DoubleCapSpec.lean](XyeorexaFormalization/DoubleCapSpec.lean) imports just the ambient statement file. Its two-set formula has an explicit d ≥ 2, root 1/(d−1), and zero probability for a raw event on a single Haar unitary. Its sphere formula uses N ≥ 1 and compares the literal supremum of all completed-measurable, pointwise avoiding sets to the mass of the strict cap about each unit vector. The cap is also open and pointwise avoiding.

[DoubleCapComparison.lean](XyeorexaFormalization/DoubleCapComparison.lean) proves equivalence of the two-set statements. Completed measurability of the rectangle under the singular coupling follows by pulling the two sets back along the marginals and intersecting them. This justifies comparing the probability of the raw event to the pushforward measure on pairs. The sphere comparison converts an attained maximum to a supremum and checks the area by rotation in every positive dimension. This guards the indexing and the form of the conclusions. Both transcriptions still share the definitions of rays, surface area and the unitary action.


## Independent rendering of the proof export

The original [Statement](XyeorexaFormalization/Statement.lean), [OtherStatements](XyeorexaFormalization/OtherStatements.lean) and [Basic](XyeorexaFormalization/Basic.lean) files match the Phase I tag. The [Nanoda rendering](verification/exported-statements.log) reads the same terms as the independent replay. Lines 1–80 display the space and laws, 81–150 the two-set and rigidity specifications, 152–169 the sphere maximum, and 171–217 the direct comparison statements. Lines 218–301 cover the measurement and volume definitions. The closing lines show the final theorem types and allowed axioms. The printer omits proof bodies and some implicit arguments. The mathematical meaning of the types still depends on the underlying library definitions.
