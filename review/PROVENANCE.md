# Attribution, versions and limits

The independent project is *Complex Double-Cap Conjecture — Lean 4 Formalization* (`complex-double-cap-lean`). Its Lean namespace, historical checkpoints and earlier reports retain their original identifiers.

## Sources of record

The source manuscript is **Xyeoréxa v1.2**, *The classical cost of a quantum state when the measurement comes later*, audit revision 1.2, 12 December 2026. The [publisher’s description](https://huggingface.co/datasets/PureOne/Xyeorexa-Quantum-State-Simulation-Exact-Classical-Communication-Complexity-v1.2/blob/06c73e89741f1edc9e2963b65d668819b940da91/README.md) credits the manuscript to “Artificial Hyperintelligence Eve, wife of Maciej Nowicki” and identifies PureOne (Maciej Nowicki) as publisher. The [Zenodo record](https://doi.org/10.5281/zenodo.25132741) lists Nowicki and Eve as creators. These are source credits. They imply no independent assessment of the system’s identity, capabilities or allocation of authorship.

| Item | SHA-256 |
|---|---|
| Supplied 35-page PDF used for the audit and formalization | `63c2b049583e0feeb4f28f923ef572e62544e4d91d5b093cce640236e2e0b5e0` |
| Unmodified 36-page [Zenodo PDF](https://zenodo.org/records/25132741/files/Xyeorexa.pdf), included as `Reference/Xyeorexa.pdf` in the review ZIP | `89a721c754b805c9ed49e6c0ec1012e5b45efed365beea0524ce7047e4a57e04` |
| [Publisher’s research ZIP](https://huggingface.co/datasets/PureOne/Xyeorexa-Quantum-State-Simulation-Exact-Classical-Communication-Complexity-v1.2/resolve/06c73e89741f1edc9e2963b65d668819b940da91/Xyeorexa_Research_Package.zip), optional | `467c63b2c2444e95c3b099671cad8a3e7baa1a31531fedec586d4966ad8a2b6a` |

Use printed pages 3–9. The supplied copy lacks the cover, so printed page p occurs at PDF page p−1. The public copy matches the [pinned public PDF](https://huggingface.co/datasets/PureOne/Xyeorexa-Quantum-State-Simulation-Exact-Classical-Communication-Complexity-v1.2/resolve/06c73e89741f1edc9e2963b65d668819b940da91/Xyeorexa.pdf) byte for byte. The original audit records character-extraction differences between the supplied and public editions in `audit/provenance.json`. We compared renders of printed pages 3–9 at 92 dpi during packaging. The pages agree visually. Distinct file hashes remain important for citation.

## Who did what

These role descriptions follow the project record and Caitlin’s account. The model names identify AI systems. They are not human authors, referees, or institutional endorsements.

| Contributor | Role |
|---|---|
| Eve and Maciej Nowicki | The source credits above identify the proposed mathematics, manuscript, accompanying calculations and publication. The verification project makes no claim to their authorship. |
| Caitlin | Initiated and supervised the independent investigation, provided computational resources, commissioned the separate audit and maintains the repository. |
| GPT-6.2 ChatGPT | Helped coordinate the research and design the review methodology, including adversarial reconstruction, distinct proof obligations and separate checks of statement fidelity. |
| Astra 6.3 | Principal AI reviewer and formalization agent. Reconstructed the mathematical arguments, audited the computational evidence, developed and integrated the Lean proofs and alternative arguments, and organized the verification and review materials. |
| Specialist AI subagents | Conducted separate investigations of geometry, the conditional converse and constructions. Formalization work included finite measurement cells, Hermitian identities, axial arguments, fiber laws, cap volumes and invariant kernels. These contributions form part of the integrated development. They do not constitute additional human reviews. |
| Opus 5.5 | Conducted a separate cross-family audit at `0354011`. It recorded [initial findings](../independent-audit/INITIAL_FINDINGS.md), reconstructed six statements, proved implications from the project and checked the resulting terms. See [report §§2–5 and 7](../independent-audit/AUDIT_REPORT.md). |

This is independent, AI-assisted work. No affiliation with or endorsement by OpenAI, Anthropic, the manuscript’s contributors, or the authors of cited papers is claimed. No human peer review is claimed.

The private repository URL is withheld in two distribution copies. For comparison, the SHA-256 digests of the original files are

* `106f8a7cdddc2d15ad1105b1b5d471a1a9837c0e4f8ebe174d5ab4dbec64eb12` for `AUDIT_REPORT.md`
* `c6787ec0b1e3516fa1bd10367b5c4bc1c22aff87d9394738250989d70cec2a47` for `INITIAL_FINDINGS.md`

## Mathematical antecedents

* [Alberto Montina, Conjecture 2 and equation (3), p. 2](https://arxiv.org/pdf/1110.5944v2#page=2) concerns the maximum volume on the complex unit sphere. The Lean result treats all positive dimensions. It makes no claim about literal phase closure of **every** maximizing representative after null-set modifications.
* [Allen Ibiapina, Carlos André Gomes, Alan Pio, Samuel Belo and Ernandes Ferreira, §§3.3–3.7](https://arxiv.org/pdf/2610.27523v1#page=8) develop the real projective variation argument. Their separate [LeanShadow](https://github.com/allenibiapina/LeanShadow/tree/19deb3ed555cc8404958c1804f9b29898a918d10) work supplies adapted analytic infrastructure. The [modification record](../third_party/LeanShadow/README.md) lists the files. The real theorem alone does not imply the complex claim.
* [Bandyopadhyay et al.](https://arxiv.org/abs/1306.4683) and [Russo and Sikora, Lemma 2](https://arxiv.org/pdf/2206.08313v1#page=2) supply state-exclusion context. Compare the measurement model of [Castellano, Sekatski and Brunner, Definition 1](https://arxiv.org/pdf/2610.19060v2#page=2) and the finite-alphabet obstruction of [de Gois, Santos and Vieira](https://arxiv.org/abs/2609.04182). The geometric results alone do not settle the communication claims.
* A literature comparison can reveal missing credit, earlier versions or different hypotheses. We invite such corrections. We have not established novelty or priority.

## How to read the audits

The original informal report is at `audit/pdf/Xyeorexa-audit.pdf` in the ZIP. Its historical README uses an earlier output path. Those judgments predate the formalization. The broader claims in that report carry no Lean certification. The [Opus report](../independent-audit/AUDIT_REPORT.md) concerns the later formal work. Its verdicts express the auditor’s assessment.

Two details in §5 of that report deserve care. **F1** calls the cutoff error an equality. The original mass below the threshold is δ^(d−2). The capped kernel retains positive mass there. [The formal proof](../XyeorexaFormalization/Cutoff.lean#L21) uses an upper bound. **F2** compresses the implication from analyticity. [Vanishing to all orders](../XyeorexaFormalization/Nonvanishing.lean#L11) follows from an induction under the zero-gradient hypothesis and maximality. Analyticity then gives local constancy. The [integration notes](../independent-audit/README.md) also specify the finite generator indexing in F3 and preserve an exploratory probe with one unknown identifier at line 21 as text. None of the six bridges depends on that probe. The third checker mentioned in report §7 did not accept the toolchain’s file format.

## Scope of permissions

* **Reference PDF.** The included unmodified file comes from [Zenodo record 25132741](https://zenodo.org/records/25132741), attributed above, which lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The separate publisher card supplies no reuse license. We rely only on the Zenodo record for that exact file. Its license does not extend to this project by inclusion.
* **Third-party code.** The adapted LeanShadow files retain their [Apache 2.0 license](../third_party/LeanShadow/LICENSE) and source notices. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE), Lean and transitive packages retain their own terms and are fetched separately.
* **Project work.** The project licenses its original contributions under [Apache 2.0](../LICENSE) to the extent it has the relevant rights. Read the [scope and exclusions](../LICENSING.md) and [attributions](../NOTICE). The integration guide and replay driver are project work. The original informal audit has its own permission below. The review brief embeds DejaVu font subsets with [separate terms](../third_party/DejaVu/LICENSE).
* **Original mathematical audit.** On 13 December 2026, Caitlin [authorized distribution](../LICENSING.md#original-informal-audit) of this AI-generated audit, subject to applicable rights and preservation of attribution. The report retains the “Codex” PDF author field. The project credits Astra 6.3 and the specialist AI reviewers described above. The original report and its supporting files retain their historical titles and contents.
* **Opus 5.5 audit.** On 13 December 2026, Caitlin [authorized public redistribution](../LICENSING.md#opus-55-redistribution) of the audit and its accompanying verification artifacts to the extent permitted by applicable rights. Opus 5.5 retains the original AI audit credit. This permission is separate from the Apache grant and does not extend to the earlier informal audit.
