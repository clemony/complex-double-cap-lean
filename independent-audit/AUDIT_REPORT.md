# Independent adversarial audit of the Xyeoréxa Lean formalization

**Repository:** https://github.com/clemony/XyeorexaFormalization at commit `0354011b89200cdd1c90bb1fe3227a9b18cd484b` (fresh clone; the user's local checkout was not modified)
**Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
**Primary sources:** Xyeoréxa audit revision 1.2 (local `Xyeorexa.pdf`), Montina arXiv:1110.5944v2
**Audit date:** 13 December 2026. Workspace: `independent-audit/`

I recorded my initial findings in `INITIAL_FINDINGS.md` before I opened any earlier review material. Nothing I read afterwards (`../audit/`, the repository's markdown) changed them.

---

## 1. Executive verdict

| Principal result | What it states (in the manuscript's terms) | Classification |
|---|---|---|
| `Xyeorexa.projective_and_montina` (DoubleCap.lean:8) | Theorem 3 for all d ≥ 2; the sharp cap pair; interior rigidity for d ≥ 3; Montina's Conjecture 2 for all N ≥ 1, including attainment | **Faithfully stated and independently verified** |
| `Xyeorexa.theorem3_direct` (DoubleCap.lean:18) | Theorem 3 in the raw form "Haar event of the first two columns" with exponent 1/(d−1) | **Faithfully stated and independently verified** |
| `Xyeorexa.montina_original` (DoubleCap.lean:20) | Montina's Conjecture 2 as a supremum, attained by the open double cap, value 2^(1−N) | **Faithfully stated and independently verified** |
| `Xyeorexa.rigidity` (DoubleCap.lean:14) | Interior equality forces complementary caps on a common axis (d ≥ 3) | **Faithfully stated and independently verified** |
| `Xyeorexa.theorem2` (Theorem2.lean:15) | Theorem 2: the fixed-mass outer-volume bound v(m)^(d−1), the finite-subset endpoint d^(−(d−1)), and both attaining caps | **Faithfully stated and independently verified** |

**Bottom line.** I found no defect in the statements or in the verification. These are kernel-checked theorems of Lean and Mathlib, with no hypotheses, and they use only the three standard axioms. Each one says what the manuscript and Montina's paper say. The project does formally prove Montina's 2011 complex double-cap conjecture, in the strong form: every measurable subset of the unit sphere in ℂ^N with no Hermitian-orthogonal pair has normalized measure at most 2^(1−N), and the open double cap attains this. I did not disprove the claim.

"Independently verified" rests on four things:
- I rebuilt everything from source, and the result is byte-identical to the cache build.
- The Lean kernel replayed the full environment from scratch.
- A second, independent Rust kernel (Nanoda) checked my own export.
- I wrote six restatements myself from the primary sources, using only Mathlib primitives and none of the project's definitions. Each is proved from the project's theorems and was checked by both kernels.

**Scope.** The communication-complexity results (Theorem 1 and Theorems 4–11 and onward), the computational programs and the priority claims are **not** formally verified. They are outside this formalization, and nothing in this report should be read as verifying them.

---

## 2. Statement-equivalence assessment

### 2.1 The model, checked against Mathlib's actual instances

The probe file `independent-lean/Probe.lean` confirms each of these with `#synth`/`#check`.

| Ingredient | Lean (Statement.lean) | Assessment |
|---|---|---|
| Sphere | `UnitVec d = sphere (0 : EuclideanSpace ℂ (Fin d)) 1` (l. 22) | Hermitian norm. Mathlib's `inner ℂ` is conjugate-linear in the first slot, so orthogonality and \|⟨z,x⟩\|² are the standard notions. |
| Sphere measure | `σ d` = `volume.toSphere`, normalized (l. 25) | `volume` resolves to `measureSpaceOfInnerProductSpace`, a genuine additive Haar measure. My `cone_eq` proves that σ(s)·ℓ(ball) = ℓ((0,1)·s) for **every** Haar measure ℓ, so σ is the unique rotation-invariant probability. |
| Projective space | `Ray d` = range of x ↦ (x_i·conj x_j) as a subtype with Borel structure (l. 29–35) | The fibers are exactly the phase circles (`ray_eq_iff`), and the topology is the quotient topology (`quotient_ray`). |
| μ | `(σ d).map ray` (l. 37) | One pitfall: in this Mathlib, `map` of a non-AE-measurable function is a junk Dirac measure, not 0. It cannot trigger here because `ray` is continuous and `ray_preserving` holds. |
| Haar on U(d) | `Frame d = unitary (Vec d →L[ℂ] Vec d)` with an explicit Borel structure; `haar = haarMeasure ⊤` (l. 39–55) | Compact group, normalized to 1. My `map_Φ` shows that **any** left-invariant probability on Mathlib's `Matrix.unitaryGroup` pushes forward to `haar d`, so the choice of model of U(d) does not matter. |
| Incidence law | `pair n U = (column 0 U, column 1 U)`; `ν n = haar.map (pair n)` (l. 67–70) | **Two columns of the same Haar unitary.** It is not a product measure and not "orthogonal independent points". |
| Measurability | `NullMeasurableSet A (μ d)`, i.e. the completion | Satisfies the requirement for completed-measurable sets. Theorem 2 imposes no measurability on S, and `μ.real S` is then the outer measure (Mathlib's measure-of-any-set convention). |

### 2.2 Theorem 3 and sharpness

`TwoSet n` (Statement.lean:72) says: for null-measurable A, B ⊆ Ray(n+2), if ν n (A ×ˢ B) = 0 then μ(A)^(1/(n+1)) + μ(B)^(1/(n+1)) ≤ 1. With d = n+2, the exponent is 1/(d−1) = 1/n_ms. This matches manuscript §05, p. 6 ("µ(A)^{1/n} + µ(B)^{1/n} ≤ 1", n = d−1). It quantifies over all d ≥ 2, and zero incidence is the hypothesis, which is weaker than pointwise avoidance, as in the manuscript. `SharpPair` (OtherStatements.lean:21) covers the open caps of squared radius r and 1−r: zero ν-incidence and masses r^(d−1) and (1−r)^(d−1).

`DoubleCapSpec.twoSets` (DoubleCapSpec.lean:12) is a second transcription. It uses the raw Haar event {U | ray(U e₀) ∈ A ∧ ray(U e₁) ∈ B} and the exponent 1/((d:ℝ)−1). It is proved equivalent to `Theorem3` (`double_cap_comparison`, DoubleCapComparison.lean:21).

**My own restatement** is `Audit.TwoSetRaw` (IndependentSpec.lean:59). It uses no project definitions: any additive Haar measure ℓ on ℂ^d, measured through cone ratios ℓ((0,1)·M)/ℓ(ball); **any** left-invariant probability measure η on `Matrix.unitaryGroup`; and raw measurable sets of projector matrices. It is proved from `Xyeorexa.theorem3` (`twoSetRaw`, l. 232).

### 2.3 Montina's Conjecture 2

Montina (arXiv:1110.5944v2, p. 2) conjectures that the largest volume of a measurable subset of the unit sphere in ℂ^N with no orthogonal pair is attained by {x : |x·s|² > 1/2}, with value U_N = 2^(1−N). He notes that N = 2 is special.

`Montina k` (Statement.lean:81) is `IsGreatest {a | ∃ S, NullMeasurableSet S σ ∧ Avoids S ∧ σ.real S = a} ((1/2)^k)` with N = k+1. That is both the bound and attainment.
- `Avoids` quantifies over every pair of points of S, so no phase invariance is assumed.
- S is any completed-measurable sphere set, so it is not restricted to compact, open or phase-saturated sets.
- It holds for all N ≥ 1, and N = 2 is included.

`DoubleCapSpec.sphere` (DoubleCapSpec.lean:20) states:
- for every axis z, the cap C is open and avoiding;
- `sSup volumes = σ(C)`;
- `σ(C) = (1/2)^(N−1)`.

I checked whether `sSup` could produce a junk value. It cannot: the set of volumes is nonempty (∅ gives 0) and bounded above by 1. Since C itself is in the set, the statement includes attainment.

**My own restatement** is `Audit.MontinaRaw` (IndependentSpec.lean:34). It covers any Haar measure on ℂ^N and any measurable M on the sphere with pairwise `inner ℂ x y ≠ 0`, and states ℓ((0,1)·M) ≤ 2^(1−N)·ℓ(ball). For every unit s, the cap {‖x‖ = 1, 1/2 < ‖⟨s,x⟩‖²} is measurable, avoiding, and attains equality. It is proved (`montinaRaw`, l. 111) from `Xyeorexa.montina` and `montina_original`.

### 2.4 Rigidity

`Rigidity j` (OtherStatements.lean:29) is stated for d = j+3 ≥ 3. It assumes zero incidence, both masses in (0,1), and equality in Theorem 3. The conclusion is that there exist a unit z and r ∈ (0,1) with A =ᵐ rayCap z r and B =ᵐ rayCap z (1−r), with one shared axis and complementary radii. This matches manuscript p. 8 ("For an interior equality in dimension d ≥ 3 … A is a cap up to null sets … The axes agree"). My own `RigidityRaw` (IndependentSpec.lean:243) states the conclusion as ℓ-null symmetric differences with raw sphere caps. It is proved as `rigidityRaw` (l. 286).

### 2.5 Theorem 2

The manuscript (§§02–04, pp. 3–5) defines m(S) = inf over POVMs M of Σᵢ inf_{x∈S} x*Eᵢx. Its Theorem 2 says:
- if m(S) ≥ m > 0, the Haar outer measure is at most v(m)^n, with v(m) = ((√(d−m) − √(nm))/d)², and a closed cap attains this;
- if all finite subsets have positive mass, the outer measure is at most d^(−n), and the open cap of squared radius 1/d attains this.

Here is how the Lean definitions correspond (OtherStatements.lean:37–70):
- `born` = Re tr(E·P), and the repository proves it equals the quadratic form.
- `isPOVM` means arbitrary finite families of PSD matrices summing to I, with no rank-one restriction.
- `commonMass` = sInf over POVMs of Σᵢ sInf over x∈S, in the same order of infima as the manuscript.
- `radiusSq (n+1) m` = v(m) with d = n+2.
- The exponent is n+1 = d−1.

On junk values: `sInf` over ℝ returns junk only for empty or unbounded-below sets. The statement only uses it for nonempty S, scores are ≥ 0, and the mass set is nonempty, so no junk value arises. To remove any doubt, my restatements `Theorem2RawUpper` and `Theorem2RawAttain` (IndependentSpec.lean:330, 455) contain **no infimum at all**:
- "m ≤ m(S)" becomes "for every POVM and every assignment f of outcomes to points of S, m ≤ Σᵢ Re tr(Eᵢ·f(i))". The two are equivalent.
- "outer measure ≤ b" becomes "there is a measurable T ⊇ S with cone ratio ≤ b". This is equivalent through measurable hulls.
- Finite-subset positivity becomes "∃ ε > 0 such that every POVM and every assignment into F scores ≥ ε". This is equivalent for finite F.
- Attainment by the closed cap also includes a sharpness clause: for every m′ > m there is a POVM and assignment scoring < m′. So the cap's common mass is exactly m, which is stronger than the manuscript's "attains".

Both restatements are proved from `Xyeorexa.fixed_mass` and `Xyeorexa.finite_endpoint`.

### 2.6 Things that could make a statement weaker, vacuous or different

I checked each of these and found none applies.
- No hypotheses in principal results. The types of all principal theorems are closed propositions; `full_reduction` is instantiated with proved premises.
- No exponent or indexing slip: d = n+2 throughout, `Montina` uses N = k+1, `Rigidity` uses d = j+3. I checked every case against the manuscript's n = d−1.
- No wrong incidence law, such as independent pairs or a product measure.
- No vacuous measurability: completed σ-algebras are used, and Theorem 2 has no measurability assumption at all.
- No junk-value `sSup`/`sInf` or junk `Measure.map`; see above.
- The statement and attainment for Montina are both present.
- `Avoids` is defined with ⟨x,y⟩ ≠ 0 for all pairs in S, including x = y, which holds trivially for unit vectors. It is not defined with a real inner product.

---

## 3. Dependency and axiom assessment

- **Axioms.** `#print axioms` for all 92 checked declarations, including `projective_and_montina`, `theorem3`, `theorem3_direct`, `montina`, `montina_original`, `rigidity`, `theorem2`, `fixed_mass`, `finite_endpoint`, `sharp_pair` and the three premises, gives exactly `[propext, Classical.choice, Quot.sound]`. The repository's whole-library audit (Main.lean) reports "AXIOM AUDIT PASSED for 1628 declarations in 113 modules". Nanoda's axiom inventory over the transitive closure of my 30 roots is exactly those three.
- **No escape hatches.** A static scan of every library `.lean` file found no `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `extern`, `unsafe`, `opaque`, or custom elaborators, macros or syntax.
  - `run_cmd` appears only in the drivers Main.lean and Volume.lean. I read both: they call `collectAxioms` and traverse dependencies.
  - The `set_option`s present are `maxHeartbeats`, `synthInstance.*`, `maxRecDepth`, `autoImplicit`, a linter switch, and `backward.isDefEq.respectTransparency false`. The last one affects only the elaborator; the kernel rechecks every term.
- **Premises discharged, no circularity.**
  - `projective_and_montina := full_reduction square_compact (fun j => nonvanishing (Nat.succ_pos j)) (fun _ => second_variation _)` (DoubleCap.lean:8).
  - `theorem2 := volume_of_finite_sdp finite_sdp (fun n => cap_test (n+2))` (Theorem2.lean:15).
  - The specification modules (Statement, OtherStatements, DoubleCapSpec, VolumeSpec, Basic) import only Mathlib and each other. I checked this by reading their import lines; it is not a runtime check. Separately, Main.lean traverses the dependency closures of both results; its output is "THEOREM 2 DEPENDENCY CHECK PASSED for 270" and "DOUBLE-CAP DEPENDENCY CHECK PASSED for 1116".
- **Trusted libraries unmodified.**
  - `lakefile.toml` requires only Mathlib at the pinned revision.
  - `third_party/LeanShadow` contains only LICENSE, README and a hash. The adapted LeanShadow code lives in `XyeorexaFormalization/Upstream/` and is compiled and kernel-checked like the rest of the project; it adds no trust.
  - Because my from-source Mathlib build is byte-identical to the downloaded cache, the Mathlib binaries used were not altered.
- **Toolchain integrity.** I downloaded the official `lean-4.36.0-darwin_aarch64.tar.zst`; its sha256 `49acada8…deabd` matches GitHub's published digest. A recursive diff against the installed elan toolchain is empty, including `lean`, `leanchecker`, `leanexport` and `nanoda_bin`.

---

## 4. Reproduction results

### 4.1 Reproduced personally

| Check | Command (summary) | Result |
|---|---|---|
| Pinned fresh clone | `git clone`, `git rev-parse HEAD` | `0354011b…484b` (= origin HEAD) |
| Cache build | `lake exe cache get && lake build` | exit 0, 18,476 jobs, 1 min 48 s (`build.log`) |
| **From-source build** | second clone, empty `XDG_CACHE_HOME`, `lake build` | exit 0, 8,713 Mathlib modules compiled locally, 28 min (`build-src.log`) |
| Build reproducibility | compared every `.olean` | **all 9,230 `.olean` files byte-identical** between the cache tree and the source tree |
| Repository drivers (read first) | `lake env lean Main.lean / Volume.lean / Comparator.lean` | all exit 0; 92 axiom reports, all standard; "AXIOM AUDIT PASSED for 1628 declarations in 113 modules", "VOLUME AUDIT PASSED for 441", dependency checks passed (`main-run.log`, `volume-run.log`, `comparator-run.log`) |
| **Full Lean-kernel replay** | `lake env leanchecker --fresh --verbose XyeorexaFormalization` | **exit 0**; replays Init, Mathlib and the project from scratch, 31 min (`leanchecker-fresh.log`) |
| My restatements | `IndependentSpec.lean` (sha256 `660797ec…7540`), compiled as module `AuditSpec` | all six theorems compile; axioms `[propext, Classical.choice, Quot.sound]`; `leanchecker --verbose AuditSpec` exit 0 |
| **Nanoda (Rust kernel)** | `leanexport AuditSpec -- <30 roots>` → `nanoda/audit.ndjson` (549,761,679 bytes, sha256 `530304fa…f85f`), then `nanoda_bin nanoda/audit-config.json` | **"Checked 70788 declarations with no errors"**; permitted axioms only; hard error on any other axiom; pretty-printed statements match the source |

The 30 Nanoda roots are:
- all six of my raw statements and their proofs;
- `projective_and_montina`, `theorem3`, `theorem3_direct`, `montina`, `montina_original`, `rigidity`, `theorem2`, `fixed_mass`, `finite_endpoint`, `sharp_pair`;
- the three premise theorems;
- the definitions `Montina`, `TwoSet`, `Rigidity`, `haar`, `pair`.

**Do the exported terms match the source?** I compiled the export myself from my own build of the pinned source, so there is no third-party export file in the chain. Nanoda's pretty-printer shows the exported statements of the principal theorems and definitions, and they match the source. My restatements are among the exported roots, so the semantic bridge from primitive Mathlib notions to the project's results is itself checked by the second kernel.

### 4.2 Established by static inspection

- Statement equivalence (§2) comes from reading the primary sources and the Lean definitions, made concrete through my restatements.
- The structure of the premise proofs (§5) and the drivers' behaviour.
- The absence of escape hatches (§3).

### 4.3 Supported only by existing logs (not relied upon)

I did not rely on the repository's `verification/*.log` files, `scripts/verify.py --replay` or `scripts/nanoda.py`. Every claim those logs make that matters here, I reproduced with my own commands above. `lean4lean`, which is bundled with the toolchain, rejects this toolchain's own `.olean` files ("incompatible header"), so it could not serve as a third kernel. Neither I nor, as far as I can tell, the repository used it.

---

## 5. Findings, including the adversarial premise review

No finding below is a material statement or verification defect. The informational ones are listed so a reader can check the reasoning.

**F1. Premise A, compactness in d = 3, is sound and does not rely on L².**
- `square_compact` (CompactSquare.lean:21) proves F∘F compact for every d = j+3 ≥ 3 via `compact_of_radial` (Cutoff.lean:69).
- The kernel of F² relative to μ×μ is k(s) = (d−2)/((d−1)s), where s = 1 − |⟨x,y⟩|² (`radialKernel`, RadialDensity.lean:137; `twoStep_density`, CompactSquare.lean:12).
- The proof approximates k by bounded continuous cutoffs (Cutoff.lean:9). The operator-norm error is bounded by the **L¹(ρ)** error, using a Schur-type bound for kernels with constant row and column laws (`Zonal.norm_error`, ZonalCompactness.lean:97). That error equals δ^(d−2) (`cutoff_error`, Cutoff.lean:21).
- Continuous kernels on a compact space give compact operators, and norm limits of compact operators are compact.
- Crucially, `dimension_three_not_L2` (DimensionThree.lean:49) proves that the d = 3 kernel is **not** in L²(μ×μ). So the proof provably cannot be using a Hilbert–Schmidt argument for the untruncated kernel, which was the worry raised in the brief.
- F is compact because F² is compact and F is self-adjoint (`funk_compact_of_square`, Optimizer.lean:27).
- This matches manuscript p. 6 ("Truncations are Hilbert–Schmidt … The Schur test gives compact F²").
- The operator F is the genuine coupling operator P₁*P₂ of ν on L²(μ) (Upstream/CouplingOperator.lean:37), with the pairing ⟨u, Fv⟩ = ∫ u(z₁)v(z₂) dν.

**F2. Premise B, nonvanishing, is proved for all d ≥ 3 and every admissible objective.**
- `Nonvanishing n` (Variation.lean:19) quantifies over **every** C² objective h with h′ > 0 at the contact mass and every maximizing pair with interior masses. It asserts that the gradient (`axisMoment`) is nonzero along some axis.
- `nonvanishing` (Nonvanishing.lean:11) proves it for n > 0 by an order-of-vanishing induction:
  1. `delta_two` starts the induction at order 2.
  2. `order_step` and `moment_order` raise the order by one, using hn : 0 < n, i.e. d ≥ 3.
  3. `massFn_analytic` gives real-analyticity of the volume function, so it is flat.
  4. `area_not_flat` contradicts flatness.
- d = 2 never needs this premise: `twoSet_two` (Incidence.lean:60) proves that case directly from the marginal identity, which is the manuscript's "for d = 2 … the inequality is direct".
- DECISIONS.md documents that the formal route differs from the manuscript's §06 Taylor-degree sketch. It works on the open set of invertible operators. That difference is legitimate because the formal statement is what was checked.

**F3. Premise C, second variation, is proved in all directions, then contracted.**
- The predicate `SecondVariation` consumed by the reduction (Variation.lean:29) is only the scalar inequality at an extremal axis: −h″(a)·β² − 2n·h′(a)·β ≥ 0. That is all `curvature_contradiction` needs.
- It is **derived** from a full test. `contact_psd` (PairedHessian.lean:29) proves that the entire negative-Hessian matrix, indexed by all traceless Hermitian directions, is positive semidefinite, using the maximality property in every direction.
- `second_variation` (SecondVariation.lean:11) then contracts this via the Hermitian identity (1) and evaluates at the eigenvector (`evaluation`, EigenEvaluation.lean:9).
- `stationarity` (Stationary.lean:21) supplies G_B = h′(a)·G_A.
- So positivity is established in every direction where the manuscript requires it (p. 7: "the negative Hessian is positive semidefinite. Applying Ψ …").

**F4. The maximization runs over sets, not functions.** The manuscript (p. 6) maximizes over [0,1]-valued functions, then passes to positive supports. The formal `Maximum` (Optimizer.lean:99) is a maximum over null-measurable **sets** with zero incidence. It is obtained from compactness of the achievable region (`compact_region`, `maximum_of_compact`). This is a legitimate alternative route, kernel-checked, and it does not change the theorem.

**F5. Informational: weaker auxiliary forms exist but are not the main statements.**
- `SecondVariation` (F3) is weaker than full positivity. It is a proved consequence, not an assumption.
- `DoubleCapSpec.sphere` uses `sSup`, but it is not weaker in practice; see §2.3.
- The principal statements use `IsGreatest` and the full Theorem 2 conditions.

**F6. Manuscript-level remarks.** These do not affect the formal results.
- The manuscript's arguments for nonvanishing (pp. 6–7) and existence of a maximizer (p. 6) are compressed. For example, "Maximality gives U(e^H) ≤ O(‖H‖^{2m}) … averaging … gives zero exactly" leaves the reader to reconstruct the bookkeeping.
- The Lean development supplies complete, checked substitutes: F2, F4, and the paired-Hessian construction.
- A reader who wants the informal proof alone should treat §§06–07A as a sketch whose conclusions are confirmed by the formalization, not as a self-contained rigorous proof. The formal theorems do not depend on those sentences.

**F7. Cosmetic issue in my own audit file.** In `IndependentSpec.lean`, the docstring placed immediately before `SharpPairRaw` ("The other direction: every assignment dominates the common mass.") is misplaced; it belongs with `commonMass_le_assign`. It has no semantic effect. I left it unchanged so the recorded hash and the Nanoda export stay valid.

---

## 6. Counterexample search and reproducible checks

**No counterexample exists to find.** A kernel-checked proof of the stated universal propositions rules out counterexamples to them, unless Lean's kernel, Nanoda and Mathlib's foundations are all wrong in the same way. My adversarial effort therefore went into:
1. whether the propositions are the right ones (§2);
2. whether the proofs are genuinely closed (§3–4);
3. whether the informal ingredients are numerically consistent (below).

`checks/numeric_checks.py` uses pure Python and a fixed seed. Run it with `python3 -I checks/numeric_checks.py`; its output is in `checks/numeric_checks.log`, and it takes about 4 s. These checks test the manuscript's informal identities, not the formal proof:

| # | Check | Result |
|---|---|---|
| 1 | Identity (1), p. 7: Ψ(Q_x) = 2(d−2)(dP_x − I) with the orthonormal traceless-Hermitian basis | max error ≤ 3.2·10⁻¹⁴ for d = 3…7 |
| 2 | Gradient and Hessian of the Jacobian ‖e^H x‖^(−2d) against G_x and Q_x, by finite differences | agree to finite-difference accuracy (d = 3, 4, 5) |
| 3 | Two-step law t = \|⟨x,z⟩\|² ~ Beta(1, d−2), and independent law ~ Beta(1, d−1) | KS ≤ 0.0056 against the 95% threshold 0.0068 (N = 40,000); the wrong law is rejected with KS 0.10–0.25 |
| 4 | Kernel k = (d−2)/((d−1)s): L¹ mass 1; L² mass infinite only for d = 3; truncation tail δ^(d−2) | exact; matches `dimension_three_not_L2` and `cutoff_error` |
| 5 | Monte Carlo cap masses: P(\|x₁\|² > 1/2) = 2^(1−d), P(\|x₁\|² > 1−r) = r^(d−1) | agree within sampling error (N = 200,000, d = 2…6) |
| 6 | v(m) inverts the score of the closed cap under the extremal tilted POVM family | error ≤ 1.0·10⁻¹³ (d = 2, 3, 4, 6, 9); v(0⁺) = 1/d, v(1) = 0; d = 4 example values 1/8 and 1/64 match manuscript p. 8 |

The formal artifacts are reproducible with the commands in §4.1. My restatements, the Nanoda configuration and the logs are in the workspace (see Artifacts).

---

## 7. Remaining uncertainties

1. **Trusted base.**
   - Correctness rests on the Lean 4 kernel, on Nanoda as an independent second kernel, and on the meaning of the Mathlib definitions used in the statements: `EuclideanSpace`, `inner`, `IsAddHaarMeasure`, `Matrix.unitaryGroup`, `IsMulLeftInvariant`, `NullMeasurableSet`, set scalar multiplication and `ball`.
   - My raw restatements narrow the trusted vocabulary to these primitives; they do not eliminate it.
   - The independence of the two kernels is a design property I did not audit. Both consumed artifacts that my own Lean build produced.
2. **A third kernel was not available.** The bundled `lean4lean` could not read this toolchain's `.olean` format.
3. **Statement faithfulness is a human judgment.** I am confident in it for Theorem 3, rigidity and Montina. Theorem 2 involves more definitional choices: the order of infima, outer measure, and finite-subset positivity. I resolved these with infimum-free restatements and a numerical check of v(m). A second expert reading of manuscript pp. 3–5 against `Theorem2RawUpper/Attain` would still add assurance.
4. **Montina's wording.** His paper speaks of "volume" and "measurable subsets", and he states his Conjecture 2 informally. I read "measurable" as Lebesgue, which corresponds to completed-measurable sets on the sphere. The Lean statement covers that, and hence Borel sets as well.
5. **No informal-proof certification.** I did not check every sentence of manuscript §§05–07A, and the formalization uses alternative routes for nonvanishing and maximizer existence. The verdicts concern the theorems, not the manuscript's exposition.
6. **Out of scope:**
   - the communication-complexity theorems, which are not formally verified;
   - the computational programs;
   - the ancillary projects;
   - the novelty and priority claims.
7. **Platform.** All runs were on macOS arm64 (Darwin 27.0.0) with the official v4.36.0 binaries. I did not test on other platforms.

---

## Artifacts (in `independent-audit/`)

- `PINNED_REVISION`, `repo/` (pinned clone), `repo-src/` (from-source build clone)
- `INITIAL_FINDINGS.md`: findings recorded before consulting prior audits
- `independent-lean/IndependentSpec.lean` (= `auditpkg/AuditSpec.lean`): my restatements and bridge proofs; `independent-lean/Probe.lean`: instance probes
- `nanoda/audit-config.json`, `nanoda/nanoda-audit.log`, `nanoda/export-stderr.txt`; the 550 MB `nanoda/audit.ndjson` export
- `leanchecker-fresh.log`, `leanchecker-auditspec.log`, `build.log`, `build-src.log`, `main-run.log`, `volume-run.log`, `comparator-run.log`
- `official-toolchain/`: the official release used for the integrity comparison
- `checks/numeric_checks.py`, `checks/numeric_checks.log`
- `sources/`: manuscript text extraction, Montina PDF (sha256 `eea01fc9…`) and its text
