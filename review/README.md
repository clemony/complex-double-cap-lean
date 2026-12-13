# Formal Verification of the Complex Double-Cap Conjecture and Sharp Geometric Volume Bounds

## Independent expert review materials

Prepared 13 December 2026. The [three-page PDF](complex-double-cap-lean-review.pdf) combines the [introduction](INTRODUCTION.md) and the [specialist guide](REVIEW_GUIDE.md). The [entry point](START_HERE.md) describes the layout inside the distribution ZIP. The [attribution record](PROVENANCE.md) distinguishes authorship of the research from review, implementation and coordination.

## Distribution check

The purpose-built archive is `complex-double-cap-lean-review.zip`. Its SHA-256 is `f72743a5ecb761e23e3a6714d07bfbb951547d8650d6888446672a81a5402350`. It is prepared for privately invited criticism. No publication, external contact or change to repository visibility was part of this preparation.

| Item | Finding |
|---|---|
| Proof identity | All 145 files at `0354011b89200cdd1c90bb1fe3227a9b18cd484b` match their extracted counterparts. The supplemental audit comes from `f77a80e7539b72e5f5222e774f5871e8af8cb44b`. Its isolated comparisons do not enter the original library. |
| Review archive | Two builds produced identical bytes. The outer manifest covers 191 files. The two inner inventories cover 144 proof files and 17 historical audit inputs. The original 16-page informal report was checked separately against its initial archive. |
| Fresh test | All 166 files under `Source/` match the input archive used for the clean rebuild. All nine dependency revisions matched the lock and showed no tracked changes. See [selected output](REPLAY.txt). The short comparator command was tested separately and reproduced the archived output. |
| Limits | This run used cached dependencies on Apple Silicon. The prior Opus report describes a separate from-source dependency build and a full Lean replay. No new cross-platform or clean-network installation test was performed. |
| Navigation | The distribution’s 339 relative Markdown file targets were checked, including source line anchors where specified. The original informal README refers to a prior output path. Use `audit/pdf/Xyeorexa-audit.pdf` in the ZIP. |
| Privacy | The private repository URL in two Opus reports is withheld only in distribution copies. The Git history, working directories, account paths, compiled products, local package checkouts, outreach drafts and contact list are excluded. The package retains the steward’s first name, requested AI disclosures, public attribution and platform versions used for verification. The public PDF keeps its embedded content credentials. A pattern scan and inspection of PDF metadata and links found no further private contact or machine identifiers. These checks are not a guarantee against reidentification. |
| Licensing | The unchanged reference PDF has its own Zenodo license. Adapted code retains its Apache 2.0 notices. The repository has no project-wide license for its original materials. No new terms are assigned. Choose terms and review third-party obligations before a public release. |

The ZIP preserves the historical proof inventories. The current repository manifest reflects the new title and volume packaging. The files under `Source/`, `Reference/` and `audit/` match the earlier packet byte for byte. [SHA256SUMS](SHA256SUMS) in this directory covers the added materials and uses paths relative to the repository root.

## Rebuild the distribution locally

Run from a checkout containing both commits above. The publisher’s [Zenodo copy](https://zenodo.org/records/25132741/files/Xyeorexa.pdf) is separate from the 35-page PDF originally supplied for review. The archived audit directory is a sibling of the repository. The packaging script uses the standard library, verifies the source digests and requires an unused ZIP output name. It draws inputs from an explicit list.

```sh
shasum -a 256 -c review/SHA256SUMS
python3 review/package.py review-copy.zip --manuscript path/to/Zenodo-Xyeorexa.pdf --audit ../audit
```

To recreate the typeset brief after editing the Markdown, use `python3 review/render.py path/to/dejavu-fonts` with ReportLab 4.4.9 and the DejaVu Serif, Sans and Sans Mono TTF families. The prebuilt PDF suffices for packaging. Local release outputs live outside Git under `../output/`. The professional contact research and unsent drafts remain outside Git under `../outreach-private/`.
