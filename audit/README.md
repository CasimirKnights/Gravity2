# Gravity 2 audit

**[Open the complete review](Gravity_2_Review.pdf)** for an interactive index, priority edits, annotated papers, technical audit and the original 12 figures at full size. This edition works as a single PDF. Use the bookmarks or select **GRAVITY 2** on any review page to return to the index. The running footers on checklist and audit pages link to each paper. The printed audit page numbers have an A prefix in the PDF navigator. The other labels are C for the checklist, M and D for the annotated papers, MF and DF for their figures.

**Recommendation — major revision.** The two manuscripts contain substantial finite mathematics and reproducible circuit results. The passage from the filled cell to a forced gravitational wall and a stable dark-matter particle is unproved. Read the [annotated copy](Reading_Copy.pdf) for three source-linked comments per manuscript page. The [revision checklist](Revision_Checklist.pdf) gives the immediate edits. The [technical audit](Gravity_2_Audit.pdf) gives the evidence, line references, counterexamples and limits.

The [reading copy](Reading_Copy.pdf) places each submitted page at its original size next to a review panel. Its 75 entries are available as a [tab-separated index](notes.tsv). Each review panel names the section and printed page of the technical audit. Keep the three PDFs together for links between them. Viewers that block local file links can use the printed numbers. Use the submitted PDFs for any original annotations or bookmarks. The [comparison record](reader.json) covers the visible page contents.

The original [main PDF](../a_sphere_doubling.pdf), [main TeX](../a_sphere_doubling.tex), [companion PDF](../the_dark_cell.pdf), [companion TeX](../the_dark_cell.tex) and [12 figure files](../figures/) are unchanged. Everything newly written for this review is contained here. M and D locators count source lines starting at one.

In the portable PDF the 75 note links open the cited audit pages directly. Figure links open the full-size originals. The web citations remain active. Teal references to code, data or TeX are intended for use with the local files. Open the separate technical audit alongside this directory for links to those files.

## Reading guide

| Audit pages | Question | Evidence |
|---|---|---|
| [1–4](Gravity_2_Audit.pdf#page=1) | Which claims survive? | [Geometry and clock](cap_and_clock.pdf) · [Counts and fit](counts_and_fit.pdf) |
| [5–10](Gravity_2_Audit.pdf#page=5) | What follows from doubling, and what enters the precision comparisons? | [Products](structure.json) · [Planes](planes.json) · [Spin](spin.json) · [Flavour](flavour.json) |
| [11–18](Gravity_2_Audit.pdf#page=11) | Does the selector yield a real spacetime and a controlled gravity limit? | [Selection](selection.json) · [Frames](frame_test.json) · [Transport](transport.json) · [Balance](balance.json) · [Vertex](vertex_modern.json) · [Response](response.json) · [Running](ultraviolet.json) |
| [19–29](Gravity_2_Audit.pdf#page=19) | Do the wall, mass, lifetime and merger follow? | [Geometry and spectra](model.json) · [Shell and cap](junction.json) · [Stiffness](stiffness_coverage.pdf) · [Couplings](window.json) · [Scattering](wall.json) |
| [30–42](Gravity_2_Audit.pdf#page=30) | What was measured and what was computed on the host? | [Batch bounds](batch_order.json) · [Jobs](jobs.csv) · [Counts](hardware.json) · [Contrasts](contrast.json) · [Paired errors](paired_medians.pdf) · [Timing](timing.json) |
| [43–52](Gravity_2_Audit.pdf#page=43) | Which observations could test the claims? | [Fits](observations.json) · [Tracks](detector.json) · [Sensor bounds](sensor_bounds.json) · [Replotted comparison](sky_and_noise.pdf) · [Scoring](ledger.json) · [Box threshold](BOX.md) |
| [53–57](Gravity_2_Audit.pdf#page=53) | Which figures and formal statements need changes? | [Publication](publication.json) · [Lean labels and types](lean_references.csv) · [Module checks](lean_checks.json) · [Theorem inventory](lean_inventory.tsv) · [Independent proofs](review_proofs.json) |
| [58–59](Gravity_2_Audit.pdf#page=58) | Where is the clock transition? | [Derivation](THRESHOLD.md) · [Numerical check](clock.json) · [Formal proof](ClockAudit.lean) |

[Report text](REPORT.md) · [Checklist text](FIXES.md) · [File digests](manifest.json). The PDF includes the clock appendix. Its references are linked in context. The standalone audit PDFs can be read away from this workspace. File links to local experiments require the original project layout.

## Verified results

The [run record](runs.json) covers 36 numerical and publication result sets. The full replay, including both optional modes, matched 18,587 non-timing values, the job ledger and all five diagnostic PNGs. The supplied manuscripts and figures have their own comparison record in [publication.json](publication.json).

All 121 project modules built in isolation. Their individual elapsed times sum to 20,237.9 seconds, about 5 hours 37 minutes. This excludes setup, the final inspection and the independent proofs. The 74 [compiler warnings](lean_checks.json) include 40 unused simplification arguments and nine deprecations. The query output from the fresh build matched that of the existing environment byte for byte. All 41 additional review results passed with the freshly built project available.

Two documentation files changed during the build. The research log gained 100 lines after line 33,033. The experiment index changed its log length, count and one entry in parts 4 and 5. Its processor register in part 1 is unchanged. The [two sets of hashes](input_updates.json) and the read-only verifier check both earlier versions by reconstructing them in memory. The full replay passed with both versions and produced identical logs. The final manifest covers the later versions. The other 420 workspace inputs stayed unchanged, including both papers, all their figures and the job records.

## Read-only checks

Run these commands from this directory with Python 3.9 or later and Poppler's `pdftotext`, `pdftoppm` and `pdfinfo` on the path. Use ordinary Python mode with assertions enabled.

```sh
python3 -B verify.py --package
```

This checks 422 pinned workspace inputs, the audit files, relationships between the calculated quantities, the theorem map, the PDF page counts, local references, embedded web addresses and the 125 reading-copy links. It also compares renders of the 25 manuscript panels directly to the original PDFs at 108 dpi. The inputs include original publication assets, selected source versions, 144 chain files and 120 associated metadata records, the SQLite data, device records and test results. Paths in `manifest.json` are relative to the project root for `inputs` and to this directory for `audit`. The manifest excludes itself. File digests check for change relative to this snapshot. They cannot authenticate a remote job or establish archive completeness.

The [portable PDF checks](collection.json) also cover all 106 bookmarks, 385 internal links, 38 link annotations for 31 distinct web destinations and 100 page renders. The Lean source tree is a separate local project. To compare all 121 imported source files and the declared toolchain as well, set `LEAN_ROOT` to the directory containing `Realization.lean` and `lean-toolchain`.

```sh
python3 -B verify.py --package --lean-root "$LEAN_ROOT"
```

## Repeat the calculations in temporary storage

[replay.py](replay.py) validates hashes, copies the selected inputs and audit programs into a private temporary project, and generates fresh results. It compares the data to the saved audit results in the original directory. It does not write to that directory. Allow at least 1 GB of scratch space and several minutes on comparable hardware.

```sh
python3 -B replay.py
```

This runs the standard numerical and archive checks, including the track reconstruction, and redraws the diagnostic figures. To include both numerical environments for YM192, the sensitivity tests and all publication comparisons, use the second interpreter's absolute path as `PYTHON_MODERN`.

```sh
python3 -B replay.py --modern "$PYTHON_MODERN" --vertex --figures
```

| Component | Standard environment | Second environment |
|---|---|---|
| Python on Apple silicon | 3.9.6 | 3.12.12 |
| NumPy · SciPy | 2.0.2 · 1.13.1 | 2.4.6 · 1.18.1 |
| SymPy · mpmath | 1.14.0 · 1.4.1 | 1.14.0 · 1.3.0 |
| Matplotlib · Pillow | 3.9.4 · 11.3.0 | 3.10.8 · 12.1.0 |

The publication replay also uses TeX Live 2025 with pdfTeX 1.40.27 and Poppler 26.02.0. The first five graphics use the second Matplotlib version. The remaining seven use the standard one. [publication.py](publication.py) makes three passes over each TeX source using the submitted figures, then regenerates the figures separately from the three original drawing programs and their data. The paper comparisons cover layout text and 108 dpi pixels. The separate figure comparisons also inspect plot coordinates and embedded sign arrays where needed.

The replay compares JSON keys, shapes and values with runtime seconds omitted. It compares the job ledger and diagnostic PNGs byte for byte. It is intentionally strict. A different BLAS, font, renderer, random-number implementation or optimizer version can change the result. See sections 6A–6B for the two solver environments. Figure and manuscript PDF timestamps are outside the regeneration comparison.

The chain reader disables pickle. The numerical readers use the existing database in read-only mode. [flavour.py](flavour.py) and [vertex.py](vertex.py) extract selected numerical definitions from hash-checked sources. The other reconstructions and sensitivity calculations are identified in the report. There are no cloud submissions, account calls, external downloads or live experiments in these checks.

## Rebuild the formal evidence

[lean_recheck.py](lean_recheck.py) expects the project's own Lean 4.29.0-rc8 distribution and local Lake dependencies to be available. The audited Lean build reports commit `513160ea59dfd60defec325636bbc5215a8a6e7e`. The script copies the transitive project sources into a fresh directory, excludes the project's existing compiled objects from the search path, keeps external dependencies, and elaborates one project module at a time with `-t2 -DautoImplicit=false`. This can take several hours.

```sh
python3 -B lean_recheck.py "$LEAN_ROOT"
```

The first line names the scratch directory, retained for inspection. It contains the source copies, per-module logs, compiled objects, `rebuild.json` and the results from [inspect.lean](inspect.lean) in `inspect.log`. The inspection traverses axiom dependencies and reports the complete and filtered counts. The inventory maps every theorem constant to its defining module, records the YM194 filters, and matches explicit source headings including inline attributes. A blank source line means that no explicit theorem or lemma heading was matched. It does not recompile Mathlib. The label map preserves unresolved shorthand and records the exact type printed by Lean for each identified declaration.

To regenerate the three Lean project result files and check the independent review proofs in a working copy, set `BUILD_DIR` to that scratch directory and run both commands.

```sh
python3 -B proof_map.py "$BUILD_DIR"
python3 -B review_proofs.py "$LEAN_ROOT" "$BUILD_DIR"
```

Section 25A identifies the scope of the 41 public theorems in [FrameAudit.lean](FrameAudit.lean), [BoundaryAudit.lean](BoundaryAudit.lean), [ClockAudit.lean](ClockAudit.lean) and [BoxAudit.lean](BoxAudit.lean). The [review runner](review_proofs.py) checks the scratch sources and objects, then records the [axiom dependencies](review_proofs.json) separately. The first two files use the project’s own definitions. The third starts from the spectral reduction of the two-slice clock and proves the threshold in real arithmetic. The fourth checks the [box bound](BOX.md) at 0.01468 under the stated transfer and exchange hypotheses. [Rational intervals](box.py) compare the original and improved recursions in [box.json](box.json). Python handles the numerical comparison to the full projected matrix and reads the archived observations.

## Recording another run

[record.py](record.py) summarizes one observed execution. It is optional. Save the console output of the isolated build and of the full replay in separate files. Keep the build directory for the comparison. To inspect the existing installation separately, set AUDIT_DIR to this directory’s absolute path. From the Lean project run the first command, then run the second from the audit directory, using absolute paths for the three logs. The second command replaces runs.json in the working copy.

```sh
lake env lean -t2 -DautoImplicit=false --stdin < "$AUDIT_DIR/inspect.lean" > "$INSTALLED_LOG"
python3 -B record.py "$BUILD_LOG" "$INSTALLED_LOG" "$REPLAY_LOG"
```

The recording requires identical outputs from the two inspections. The read-only verifier checks the stored hashes for equality, matches the module list to the source inventory and counts the fields again in every saved result. Repeating the build and the replay remains the way to check the computations independently.

## Typeset the review

[render.py](render.py) builds the two review PDFs using Pandoc 3.9.0.2, XeTeX 0.999997, Poppler, Avenir Next, Menlo and TeX Gyre Pagella. [report.tex](report.tex) is the review template. [reader.py](reader.py) links each note to the current section page and rechecks the original panels before replacing the reading copy. The original papers use their own TeX sources. Run these commands in a working copy since they replace the audit graphics and review PDFs there.

```sh
python3 -B diagnostics.py
python3 -B render.py
python3 -B reader.py
python3 -B collection.py
```

[collection.py](collection.py) typesets the [index](index.tex), joins the PDFs with Poppler’s `pdfunite` 26.02.0, sets page labels and retargets links. Its PDF routines are limited to the specific object layout generated here. The comparison checks the visible pages, annotations and navigation of this edition.

Individual calculation programs also write their named audit outputs. For example, `model.py` supplies the geometry consumed by `detector.py`. The temporary replay handles dependencies automatically. Regeneration can change file hashes, especially for typeset PDFs. Keep the delivered snapshot for byte-level verification.
