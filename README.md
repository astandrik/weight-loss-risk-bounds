# Weight-loss risk bounds

Reproducibility software and Lean proofs for **Can a weight-loss score match mortality across treatment groups?** by [Anton Standrik](https://orcid.org/0009-0004-3091-4951).

A marker may predict mortality within each arm of a study while failing to reproduce the difference between arms. This package asks how well any nondecreasing score could match the observed group means, even when fitted after observing the outcomes. A shared curve can vary by sex and study site. The analysis also explores how the answer changes if two groups may use different curves or if a curve may decrease by a bounded amount.

## Main comparisons

The input consists of mice observed beyond day 730 with body weights at nominal ages 18 and 24 months. The marker is relative weight loss. The outcome is the Interventions Testing Program mortality endpoint by day 1,000. The numbers below describe the reviewed samples of 573 and 531 mice in two cohorts. All entries are percentage points.

| Quantity | C2009, high concentration | C2015, continuous regimen |
|---|---:|---:|
| Minimum observed control-minus-treatment contrast | 43.29 | 20.02 |
| Maximum attainable contrast of the shared monotone score | 8.43 | 5.55 |
| Minimum contrast error | 34.86 | 14.47 |
| Minimum worst error across the two means | 17.85 | 7.23 |

The estimates concern selected records. Eligibility and withdrawal can depend on treatment and health. These calculations do not establish a causal mechanism, the number of days a treatment adds to life or an effect in humans.

## Run the checks

Use [the reproduction guide](REPRODUCE.md) for required versions and full commands. For a first check the following takes no data or network access.

```sh
python3 -ISB code/row_region.py
```

- [Numerical results](reference/). The [exact primary certificates](reference/exact_primary.csv) and [stratum counts](reference/empirical_cells.csv) let readers inspect the two central fits. For the joint comparison in C2007, [all 15 pairs](reference/C2007_exact.csv) fit separately, while the [six-arm vector](reference/C2007_joint.json) does not.
- [Formal scope](FORMAL.md). The [proof checker](formal/check.py) verifies rational statements for the group-mean region, fitted record values and a criterion for detecting a change in projected means. It also checks control examples, types and axiom lists.
- [Distance between regions](reference/summary_distance.csv). After ties can separate, reassigning five points of tolerance between the curve constraints changes the feasible regions of ten summary means by 2.219394 and 2.208147 percentage points. The calculation concerns possible means, independent of mortality labels.
- [Data and terms](DATA.md). The program accepts external inputs and verifies their SHA-256 digests. No original spreadsheets, mouse-level outcome arrays, private review messages or working directories are included.
- [Provenance and AI disclosure](NOTICE.md). The paper and the software have distinct citation targets. The repository contains the computational materials for software version 1.0.0.

## Reading the certificates

The empirical program proposes candidate fits with linear programming. A separately evaluated feasible solution supplies an upper bound. A separating functional and its support supply the lower bound. Exact fractions avoid treating a solver tolerance as mathematical equality. The [overlap verifier](code/check_distance.py) checks all four two-bin cases and 64 binary assignments directly, without importing the optimizer.

The source exposes three modes. The synthetic checks need no animal data. A pinned longitudinal workbook suffices for all 45 analysis files. A separate comparison to the original annual survival workbooks adds the 46th file. The full reference run included 428 main and 280 subgroup certificates, and an independent reconstruction in R. [Expected output digests](reference/outputs.sha256) cover all 46 files.

## Citation

Cite the paper for the analysis and the versioned software for the programs and Lean formalizations.

- Anton Standrik (2026). [Can a weight-loss score match mortality across treatment groups?](https://doi.org/10.83249/nx86-sc24) alphaXiv AI Track.
- Anton Standrik (2026). [Weight-loss risk bounds — software and Lean proofs for group risk compatibility](https://doi.org/10.5281/zenodo.25564461). Version 1.0.0.
