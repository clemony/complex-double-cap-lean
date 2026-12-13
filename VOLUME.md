# Sharp Geometric Volume Bounds

Standalone Theorem 2 review from *Formal Verification of the Complex Double-Cap Conjecture and Sharp Geometric Volume Bounds*.

This package isolates the volume theorem in Xyeoréxa v1.2, printed pp. 4–5, with the finite-measurement convention on p. 3. The reference PDF has SHA-256 `63c2b049583e0feeb4f28f923ef572e62544e4d91d5b093cce640236e2e0b5e0`. The 30 library modules and the driver, build metadata and verification script are pinned by [verification/volume.log](verification/volume.log) from the `theorem2-standalone` milestone. No optimization over avoiding pairs, second-variation argument or compactness of the incidence operator is needed.

## Reproduce

In the standalone archive, check the included files with `shasum -a 256 -c SHA256SUMS` from its root. In the full project, use `python3 scripts/check_release.py` instead.

Use Python 3 and elan with Git and Internet access to fetch pinned dependencies on the first run. From this directory run

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
lake exe cache get
python3 -u scripts/verify.py --volume --replay --jobs 2
python3 -u scripts/nanoda.py --volume
```

The short version after fetching dependencies is `lake build XyeorexaFormalization.VolumeSpec XyeorexaFormalization.ExactDual` followed by `lake env lean Volume.lean`. The import-only library root in the standalone archive is generated from the two project imports in [Volume.lean](Volume.lean). All mathematical files are unmodified.

## Compare

[VolumeSpec.lean](XyeorexaFormalization/VolumeSpec.lean) contains a separate transcription of the formula and witnesses. Its integer k denotes d−2. The sphere is the norm-one sphere in complex d-space, with normalized radial surface measure. Each ray is the projector xx*, and ray probability is the pushforward. The outer measure is evaluated on arbitrary sets. The common mass takes the infimum over all finite POVMs of the sum of the individual outcome infima over the given nonempty set. No rank restriction is imposed.

For positive mass threshold m ≤ 1, the sharp outer measure is the (d−1)-st power of ((√(d−m) − √((d−1)m))/d)². The **closed** cap attains this bound with common mass exactly m. For positivity on each nonempty finite subset the maximum is d^(1−d). The attaining **open** cap of squared radius 1/d has zero common mass as a whole. [Volume.lean](Volume.lean) checks definitional equality to the proved statement, as well as each conclusion separately.

## Check dependencies

[Theorem2.lean](XyeorexaFormalization/Theorem2.lean) assembles the proof from positive-functional extension, Hermitian representation, normalized compact intersections, the ellipsoid volume calculation and the sharp cap test. [ExactDual.lean](XyeorexaFormalization/ExactDual.lean) checks the finite dual optimum and the critical zero-mass example. Source attribution is in [third_party/LeanShadow](third_party/LeanShadow/README.md).

The Lean audit permits only `propext` for propositional extensionality, `Classical.choice` for classical existence arguments, and `Quot.sound` for quotients. The bundled `leanchecker` replays individual project modules with imported dependencies. The separate [Nanoda run](verification/volume-nanoda.log) checks the exported dependency closure of five results using a Rust kernel and the same axiom allowlist. Exports remain under `.lake/replay/`. The toolchain, the compiled dependency cache and the accuracy of the human transcription still require trust or independent inspection. Logs alone do not certify the source.

## Citation and license

[CITATION.cff](CITATION.cff) identifies the parent project. Specify the standalone checkpoint `272e6c99011414afba5b53dc0130de1ee046816e` and the distribution revision used. See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [license scope](LICENSING.md).
