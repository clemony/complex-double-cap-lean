# License and attribution

The original contributions to **complex-double-cap-lean** are licensed under the [Apache License, Version 2.0](LICENSE) to the extent the contributors hold the relevant rights. This covers the project's own Lean development, verification and packaging scripts, review text and documentation. The [NOTICE](NOTICE) records credits and changes. No claim is made to exclusive rights in mathematical results, material in the public domain or material outside the contributors’ control.

## Scope by source

| Material | Applicable terms and attribution |
|---|---|
| LeanShadow | The [adaptation record](third_party/LeanShadow/README.md) identifies the source files, authors and modifications. The [upstream license](third_party/LeanShadow/LICENSE) is reproduced verbatim. Its text and local source notices remain in effect. The [upstream hashes](third_party/LeanShadow/UPSTREAM.sha256) identify the originals at [19deb3e](https://github.com/allenibiapina/LeanShadow/tree/19deb3ed555cc8404958c1804f9b29898a918d10). |
| Typeset review brief | The project license covers original text and layout. Embedded DejaVu font subsets retain the [upstream font terms](https://github.com/dejavu-fonts/dejavu-fonts/blob/version_2_37/LICENSE). The distribution containing the brief includes `third_party/DejaVu/LICENSE`. |
| Opus 5.5 audit | [Public redistribution is authorized within the steward’s rights](#opus-55-redistribution). The supplied audit materials retain their attribution and are outside the project’s Apache grant. The project’s own integration guide and replay driver (`independent-audit/README.md` and `independent-audit/replay.py`) are covered by Apache 2.0. |
| Historical informal audit | [Distribution of the original informal audit](#original-informal-audit) is authorized subject to applicable rights and preservation of attribution. This separate permission applies to the audit as supplied in the review packet. It is outside the Apache grant. |
| Logs and exports | Checksums and counts record observations. Third-party text, source excerpts and generated representations of dependency code retain their original terms. The project grant covers only original contributions to these records. |
| Xyeoréxa v1.2 | The [Zenodo record](https://doi.org/10.5281/zenodo.25132741) credits Maciej Nowicki and Artificial Hyperintelligence Eve and lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The private packet contains the unchanged Zenodo PDF. The repository omits it. No license is inferred for a different manuscript copy, the research ZIP or its programs. |
| Other dependencies and cited works | Lean, Mathlib, the other pinned packages, checking tools and referenced papers retain their own terms. The source archives omit dependency checkouts and tool binaries. |

The full repository records contributor roles, source editions and hashes in `review/PROVENANCE.md`. The private packet places that record at its top level and places the proof tree and LeanShadow notices under `Source/`. The standalone volume archive includes only the applicable proof subset, its records and supporting files.

When redistributing covered work, follow [Apache 2.0 §4](https://www.apache.org/licenses/LICENSE-2.0#redistribution), including supplying the license, preserving applicable notices and marking modified files. Check the separate terms or permissions for any excluded material you include. Neither model names nor software citations imply endorsement by a provider or institution.

## Original informal audit

On 13 December 2026, Caitlin authorized distribution of the original informal AI-generated audit, subject to applicable rights and preservation of attribution. This is the earlier mathematical review, distinct from the later Opus 5.5 audit of the Lean formalization.

The review packet preserves the original 16-page report (`audit/pdf/Xyeorexa-audit.pdf`, SHA-256 `16d2ebad73be2a535408d5e985e3b33dd83f47da2247d3773571e3f03d8d799f`) and its 17 inventoried audit inputs. The original PDF author field is “Codex”. The project credits Astra 6.3 for the independent mathematical audit, with contributions from specialist AI reviewers. Preserve those credits and the accompanying attribution record when distributing the audit. This permission leaves third-party rights intact, including those in the source manuscript and the publisher’s research materials.

## Opus 5.5 redistribution

On 13 December 2026, Caitlin, the project steward, gave the following authorization.

> I authorize public redistribution of the Opus 5.5 audit and its accompanying verification artifacts to the extent permitted by applicable rights.

The audit is credited to **Opus 5.5**, an AI system. The supplied materials include the reports, independent Lean comparisons, numerical checks, configurations and verification records archived under `independent-audit/` at integration commit `f77a80e7539b72e5f5222e774f5871e8af8cb44b`. They concern proof revision `0354011b89200cdd1c90bb1fe3227a9b18cd484b`. The repository preserves those files and their original attribution. The private packet continues to withhold the repository URL in its two report copies.

Caitlin cited [Anthropic’s Consumer Terms of Service, §4](https://www.anthropic.com/legal/consumer-terms) (version effective 8 October 2025). Subject to compliance, that section assigns Anthropic’s interests, if any, in outputs to the user. This record does not determine which agreement governed a particular session, establish ownership of every artifact or grant rights belonging to others. The authorization covers redistribution within its stated scope. It leaves third-party terms intact and makes no claim of Anthropic endorsement.
