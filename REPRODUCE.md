# Reproducing the risk bounds

This version uses a fresh destination for each run and never downloads data automatically. Work from the root of the extracted release or checkout. Use paths outside the source tree for the inputs and generated files. Run Python without optimization so that numerical assertions remain enabled.

## 1. Finite mathematical checks

The scripts were tested with Python 3.13.18, NumPy 2.4.6 and SciPy 1.17.1. A standard installation with those packages suffices for the synthetic checks. Lean is optional. The following shell example uses the current Python environment.

```sh
scratch="$(mktemp -d)"
python3 -ISB code/row_region.py
python3 -IB replay.py --math-only "$scratch/geometry"
```

The first command needs only the standard library. The second checks interval placements, directed costs, overlapping summaries, partial orders, the two-coordinate witnesses and the direct convex-hull controls. No spreadsheets are needed.

For the proof checks set SDK to the root of a native Lean 4.33.1 installation, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, containing bin/lean and bin/leanchecker. The program checks the exact source hashes, types, expected output and axiom dependencies. Each compiled module is replayed separately.

```sh
python3 -ISB formal/check.py "$SDK" "$scratch/lean"
```

No mathlib download is required. Three declarations with an extra hypothesis are deliberately checked for rejection. The software expects the pinned compiler and its diagnostic text. See [the formal statements](FORMAL.md).

## 2. Reanalysis from one public workbook

The [input record](DATA.md) gives source links and the exact checksums. Download the original longitudinal workbook according to the source terms. Place it under its original name in a separate directory. Set INPUTS to that directory. Verify that Rscript is available, or provide its absolute path with `--rscript`. The reference run used base R 4.6.2.

```sh
python3 -IB replay.py --weights-only --inputs "$INPUTS" "$scratch/weights"
```

This rebuilds the 45 numerical files needed for the study, including the individual intermediate arrays used to check the curves. It skips the independent comparison against two annual workbooks. The source log explicitly reports the omission. It includes separate base-R reconstructions of the principal contrasts, lower supports and the robustness and exclusion checks.

## 3. Full input audit

To check 11 fields of all 4,956 records in the two annual survival files, put C2009.xlsx and C2015.xlsx next to the longitudinal workbook. Do not rename a later data revision or bypass its checksum. Omitting the two files in this mode is an error.

```sh
python3 -IB replay.py --inputs "$INPUTS" --sdk "$SDK" "$scratch/complete"
```

Remove the optional SDK argument if only the data analysis is needed. This run verifies 46 result files, including annual.csv, against [the reference digests](reference/outputs.sha256). The difference between the two empirical modes is the source comparison. Both analyses use the same weights, outcomes and stratum definitions.

The output contains a checks directory and a results directory. The latter includes record-level intermediate files. Keep these outputs in your own research environment and check the source terms before sharing anything. The distribution contains only selected aggregate tables, mathematical witnesses, code and hashes.

## 4. Optional figures

The paper’s three figures can be generated as vector PDFs from the new results. This step was checked using Matplotlib 3.11.2 for font files and ReportLab 4.4.10 for rendering. The optional script may use a separate Python environment.

```sh
fonts="$(python3 -IB -c 'import matplotlib; print(matplotlib.get_data_path()+"/fonts/ttf")')"
python3 -IB code/plots.py "$scratch/weights/results" "$fonts" "$scratch/figures"
```

For the full run substitute `$scratch/complete/results` as the first argument. File hashes can vary with platforms, numeric libraries, serialization or solver tie-breaking. A byte mismatch should be investigated using the first mismatched file and the numerical bounds. A successful arithmetic check is conditional on the workbook, design and tolerances. It does not validate the biological meaning of the endpoints.
