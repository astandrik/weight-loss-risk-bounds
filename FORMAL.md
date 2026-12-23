# Scope of the Lean checks

[Running the proof checks](REPRODUCE.md) requires Lean 4.33.1 and its native checker, without Mathlib. There are 18 modules and four main target types. The expected transcripts give the exact declarations and list the standard axiom dependencies. The replay program also checks rejection of three changes that add an extra assumption.

## 1. Mean-risk region on fixed support

[Statement.lean](formal/Statement.lean) defines the target. [Region.lean](formal/Region.lean) proves `RiskRegion.region`. The averaging operator is normalized, additive and preserves nonnegative bounds. The finite ordered support is fixed. Simultaneous placement of unknown real measurements is a separate argument in the paper.

## 2. Individual predictions

[RowStatement.lean](formal/RowStatement.lean) and [Rows.lean](formal/Rows.lean) state and prove `Prediction.compatible`. Each record has an interval, an arm and a proposed value. Within a stratum, every pair of inputs ordered under every realization imposes a difference constraint. A forced equality of two point inputs removes the allowance for a within-curve drop. Pairwise arm bounds need a directed triangle inequality.

The formal construction uses rational values and rational endpoint ranks separated by at least three units when distinct, as specified in the type. A finite list of observed endpoints admits this order representation. Passing back to the original real inputs and using continuous interpolation are analytical steps. This rank trick applies to ordinal restrictions. It does not preserve arbitrary distances, slopes or errors in grams.

[RowControls.lean](formal/RowControls.lean) includes counterexamples concerning zero-width intervals and an unobserved arm when the triangle inequality fails.

## 3. A criterion for aggregating predictions

The mathematical input to [Design.lean](formal/Design.lean) is a finite preorder after merging records forced to the same input in the same arm and stratum. A column equals its positive mass times its normalized vector. Row purity means that a summary takes observations from only one treatment arm. For an ordinary matrix, list each record and summary once.

- [Allocation.lean](formal/Allocation.lean) proves `Summaries.criterion`. Compare any two distinct nonnegative allocations with the same total no greater than one. The regions agree precisely when there are no forced cross-arm ties and each forced ordered pair in the same arm has equal normalized columns.
- [Pooling.lean](formal/Pooling.lean) proves `Summaries.formula`. Under both conditions the region has a two-term decomposition for arbitrary nonnegative tolerances, including saturation.
- [Across.lean](formal/Across.lean), [Within.lean](formal/Within.lean) and [Prices.lean](formal/Prices.lean) construct separating directions. [Separation.lean](formal/Separation.lean) uses a repeated strict improvement and boundedness, avoiding an appeal to real compactness.
- [Examples.lean](formal/Examples.lean) checks violations of both conditions and shows why equal capped totals do not suffice for the necessity claim.

The [main](formal/expected.txt), [individual](formal/row-expected.txt) and [aggregation](formal/allocation-expected.txt) transcripts are checked separately. The quantitative Hausdorff-distance statements use additional arguments and row normalization. They are supported by the paper and the [exact numerical verifier](code/check_distance.py). The formal proofs do not certify the original records, the biological meaning of the endpoint, statistical assumptions, numerical implementation or priority.
