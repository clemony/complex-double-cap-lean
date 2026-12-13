# Formal Verification of the Complex Double-Cap Conjecture and Sharp Geometric Volume Bounds

The [Xyeoréxa v1.2 manuscript](https://doi.org/10.5281/zenodo.25132741) (12 December 2026) asks how many classical bits suffice to sample one outcome of a finite measurement chosen after a quantum state is encoded. Two geometric bounds enter its proposed answer. The Lean project proves the geometric statements below. The cost asymptotics, protocols and numerical programs remain outside its proof.

The manuscript credits “Artificial Hyperintelligence Eve, wife of Maciej Nowicki”. Maciej Nowicki published the AI-generated draft as PureOne. Caitlin initiated and oversaw this separate verification project. Its [provenance record](PROVENANCE.md) distinguishes the manuscript, AI-assisted proof development and subsequent audit.

## Projective incidence · Theorem 3, pp. 6–8

For d ≥ 2, put n = d − 1. Let μ denote invariant probability on complex projective space and ν the joint law of the rays through the first two columns of one Haar unitary. For sets A and B measurable in the completion of μ, write a = μ(A) and b = μ(B). Then

> ν(A × B) = 0    ⇒    a<sup>1/n</sup> + b<sup>1/n</sup> ≤ 1.

Incidence zero allows exceptional orthogonal pairs. For a unit vector z and 0 ≤ r ≤ 1, let C(z,r) consist of rays with unit representative x satisfying |⟨z,x⟩|² > 1 − r. The pair C(z,r), C(z,1 − r) attains equality. For d ≥ 3 and 0 < a,b < 1, every equality pair agrees with such a pair up to null sets.

## The sphere · Montina, Conjecture 2

On the unit sphere in ℂ<sup>N</sup>, N ≥ 1, the greatest normalized surface measure of a completed-measurable set containing no Hermitian-orthogonal pair is **2<sup>1−N</sup>**. The strict cap |⟨z,x⟩|² > 1/2 attains it for each unit z. Competitors need no phase symmetry. This is the reading of [Conjecture 2 and (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2) for which we seek criticism. No uniqueness claim for sphere sets is needed.

## Common probability mass · Theorem 2, pp. 4–5

Again let d ≥ 2 and n = d − 1. For a nonempty set S of rays with unit representatives x, define common mass M(S) using all finite positive operator-valued measures E (POVMs). Their effects Eᵢ ≥ 0 sum to the identity. Write μ* for Haar outer measure.

> M(S) = inf<sub>E</sub> ∑<sub>i</sub> inf<sub>[x] ∈ S</sub> ⟨x,Eᵢx⟩,      v(m) = ((√(d − m) − √(nm)) / d)².

If M(S) ≥ m with 0 < m ≤ 1, then μ*(S) ≤ v(m)<sup>n</sup>. The closed cap |⟨z,x⟩|² ≥ 1 − v(m) attains it with common mass m. If each finite nonempty subset of S has positive common mass, then μ*(S) ≤ d<sup>−n</sup>. The open cap C(z,1/d) attains this bound with M(C(z,1/d)) = 0.

**In dimension four**, the avoiding sphere cap has measure 1/8, while the largest ray set satisfying the finite-subset condition has outer measure 1/64.

<!-- page -->

# Proof choices and verification

## How the arguments differ

**Sphere reduction.** Section 05 averages over phase. Lean projects compact subsets of the avoiding set, applies the two-set inequality on the diagonal, and uses inner regularity. This avoids any requirement that the full image of a completed-measurable set be Borel. Dimension one is direct.

**Projective variation.** The draft adapts a [real projective argument](https://arxiv.org/pdf/2610.27523v1#page=8). Lean reuses general lemmas from their separate [LeanShadow](https://github.com/allenibiapina/LeanShadow/tree/19deb3ed555cc8404958c1804f9b29898a918d10) development. It derives the complex two-step law and controls the operator norm error even in dimension three, where the kernel is not square-integrable. It maximizes over the downward closure of attainable mass pairs and replaces the exponential tilt with a quadratic one.

**Nonvanishing and curvature.** Sections 06–07 sketch a lowest-degree argument. Lean works near the identity on invertible complex-linear maps. Under a zero-gradient hypothesis, maximality, Haar averaging and the contracted variation raise the vanishing order inductively. Analyticity then forces local constancy, contradicting variation along an axis. Lean tests the full paired Hessian before contraction and eigenvector evaluation. The alternative maximum principle of §07A remains informal.

**Volume.** Sections 03–04 use semidefinite duality and normalized exponentials. Lean derives finite duality by positive linear extension and computes volume by scaling cone sections. Theorem 2 has a separate proof independent of Theorem 3.

## What the checkers establish

At [the audited revision](../independent-audit/PINNED_REVISION) `0354011`, Lean 4.36.0 checks the proofs against pinned Mathlib. The axiom traversal covers 1,628 project declarations in 113 modules. Lean replays 112 mathematical modules. A separate check verifies that the remaining root contains only imports. Nanoda, a Rust checker, accepts 70,657 declarations reachable from 16 selected results. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

In a cross-family audit, Opus 5.5 reconstructed six statements using cone volumes, unitary matrices and outcome assignments, then derived them from the formal results. Its separate 30-root export passed Nanoda with 70,788 declarations. These counts overlap. The sphere and projective comparisons use ambient Borel sets. The original Lean targets cover the completions. Both checkers rely on Lean-produced artifacts.

## Scope of the invitation

Please challenge the translation, arguments and attribution. The [audit notes](../independent-audit/README.md) clarify two points in the Opus report. In §5 F1, δ<sup>d−2</sup> bounds the cutoff error and equals the full mass below the cutoff. In F2, local constancy requires both analyticity and vanishing to all orders.

Astra 6.3 led the mathematical audit and Lean development with specialist AI subagents. GPT-6.2 ChatGPT supported coordination and review design. No institutional affiliation, human peer review or historical priority is claimed. The manuscript’s own arguments require separate review.
