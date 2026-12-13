# Independent expert review materials

The [three-page brief](complex-double-cap-lean-review.pdf) combines the [technical introduction](INTRODUCTION.md) and the [specialist guide](REVIEW_GUIDE.md). The [reading instructions](START_HERE.md) describe the layout in the private packet. The [provenance record](PROVENANCE.md) distinguishes the source manuscript, AI contributions, human oversight and limits of the audits.

## Private review packet

The packet is a separate distribution for invited criticism. Its extra contents have distinct licensing considerations. [Release notes](../RELEASE.md) distinguish the package revisions. The repository itself includes neither the source manuscript nor the original informal report.

| Check | Result for the licensing revision of the packet |
|---|---|
| Identity | `complex-double-cap-lean-review.zip`, SHA-256 `142d4f4dd45f5c4dd4922ad9687b230c1a4dbf10f4c453f203dc9466b7d9dc6d`. Two builds matched on the preparation host. |
| Proof tree | All 145 files at `0354011b89200cdd1c90bb1fe3227a9b18cd484b` match their extracted counterparts. The 21 supplemental files come from `f77a80e7539b72e5f5222e774f5871e8af8cb44b`. Two copies of the Opus reports omit a private URL. No supplemental files enter the library. |
| Inventories | The outer manifest covers 195 other files. Inner inventories cover 144 original project files and 17 historical audit inputs. The packager separately verifies the 16-page report and the unmodified reference PDF. |
| Navigation | All 349 relative Markdown links in the extracted packet resolve, including 181 line anchors and nine headings. The earlier informal README mentions an old output path in prose. Use `audit/pdf/Xyeorexa-audit.pdf` inside the packet. |
| Evidence | [Selected output](REPLAY.txt) records the clean project rebuild with cached dependencies. The 166 files under `Source/` have the same bytes as that packet. The [release record](../RELEASE.md) describes the additional checks. |
| Scope | The archive omits Git history, working directories, dependency caches, compiled products and private correspondence. The steward’s first name, AI credits, public source attributions, reference PDF metadata and verification platforms remain. Consult the [license boundaries](../LICENSING.md) before any redistribution. |

## Rebuild locally

To check the **repository** review files, run `shasum -a 256 -c review/SHA256SUMS` from the repository root. Its entries use repository-relative paths. To reproduce the **private packet**, use a Git checkout containing both commits, the exact [Zenodo PDF](https://zenodo.org/records/25132741/files/Xyeorexa.pdf), and the separate historical audit directory. A repository-only checkout can reproduce the formal results without those external inputs.

```sh
python3 review/package.py review-copy.zip --manuscript path/to/Zenodo-Xyeorexa.pdf --audit ../audit
```

The script uses the standard library and requires an unused output filename. The `--source-only` option builds a smaller historical source packet without the external inputs or reviewer brief. In the full packet, paths to the proof files are adjusted for the `Source/` prefix. All files use fixed archive metadata. ZIP compression can vary across implementations, so compare the included file hashes as well.

To regenerate the typeset brief, run `python3 review/render.py path/to/dejavu-fonts` with ReportLab 4.4.9 and DejaVu 2.37 Serif, Sans and Sans Mono TTFs. The [font license](../third_party/DejaVu/LICENSE) accompanies the prebuilt brief.
