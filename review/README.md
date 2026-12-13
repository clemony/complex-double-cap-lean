# Independent expert review materials

The [three-page brief](complex-double-cap-lean-review.pdf) combines the [technical introduction](INTRODUCTION.md) and the [specialist guide](REVIEW_GUIDE.md). The [reading instructions](START_HERE.md) describe the layout in the private packet. The [provenance record](PROVENANCE.md) distinguishes the source manuscript, AI contributions, human oversight and limits of the audits.

## Private review packet

The packet is a separate distribution for invited criticism. Its extra contents have distinct licensing considerations. [Release notes](../RELEASE.md) distinguish the package revisions. The repository itself includes neither the source manuscript nor the original informal report.

| Check | Retitled review packet |
|---|---|
| Identity | `complex-double-cap-lean-review.zip`, SHA-256 `a7cf2704780572918cc1ecce1fb3f1133d60a3237e6f7f983d3fb22ae9b2ff1e`. Two builds matched on the preparation host. |
| Proof tree | The packager verifies the original 145 files of `0354011b89200cdd1c90bb1fe3227a9b18cd484b`. It adds the [LeanShadow credit](../XyeorexaFormalization/HermitianFlow.lean#L1) and updates the corresponding line in the proof inventory. The 21 supplemental files come from `f77a80e7539b72e5f5222e774f5871e8af8cb44b`. The two report copies withhold the original URL. |
| Inventories | The outer manifest covers 197 other files. Inner inventories cover 144 annotated project files and 17 historical audit inputs. The original Phase II inventory and the new replay record are included separately. The packager verifies the 16-page report and the unmodified reference PDF. |
| Navigation | All 357 relative Markdown links in the extracted packet resolve, including 182 line anchors and 15 headings. The earlier informal README mentions an old output path in prose. Use `audit/pdf/Xyeorexa-audit.pdf` inside the packet. |
| Evidence | Compare the [earlier excerpts](REPLAY.txt) with the [annotated replay](../verification/attribution-replay.txt). All 120 proof inputs in the new packet match the new run. See the [release record](../RELEASE.md). |
| Scope | The archive omits Git history, working directories, dependency caches, compiled products and private correspondence. It retains the steward’s first name, AI credits, public source attributions, reference PDF metadata and verification platforms. The [Opus authorization](../LICENSING.md#opus-55-redistribution) covers the specified audit. The [informal audit](../LICENSING.md#original-informal-audit) has separate permission subject to applicable rights and preserved attribution. The reference PDF retains its own terms. |

## Rebuild locally

To check the **repository** review files, run `shasum -a 256 -c review/SHA256SUMS` from the repository root. Its entries use repository-relative paths. To reproduce the **private packet**, use a Git checkout containing both commits, the exact [Zenodo PDF](https://zenodo.org/records/25132741/files/Xyeorexa.pdf), and the separate historical audit directory. A repository-only checkout can reproduce the formal results without those external inputs.

```sh
python3 review/package.py review-copy.zip --manuscript path/to/Zenodo-Xyeorexa.pdf --audit ../audit
```

The script uses the standard library and requires an unused output filename. The `--source-only` option builds a smaller historical source packet without the external inputs or reviewer brief. In the full packet, paths to the proof files are adjusted for the `Source/` prefix. All files use fixed archive metadata. ZIP compression can vary across implementations, so compare the included file hashes as well.

To regenerate the typeset brief, run `python3 review/render.py path/to/dejavu-fonts` with ReportLab 4.4.9 and DejaVu 2.37 Serif, Sans and Sans Mono TTFs. The [font license](../third_party/DejaVu/LICENSE) accompanies the prebuilt brief.
