# Data sources and terms

This software reanalyses publicly described mouse studies. Third-party workbooks are not distributed. Each source retains its own terms. The [input SHA-256 list](input.sha256) records the original workbook bytes. The implementation reads numeric and text cells, without running macros or formulas. No account credentials are needed by the analysis programs.

## Longitudinal weights

Use **ITP_bodyweight_all_cohorts.xlsx** from the [pinned upstream release](https://github.com/QuantCell/body-weight-geroprotector-efficacy/tree/97a655660de7aaf6a25e3f5e7e3802d20762fe19), also available as a [direct link to the workbook](https://raw.githubusercontent.com/QuantCell/body-weight-geroprotector-efficacy/97a655660de7aaf6a25e3f5e7e3802d20762fe19/data/inputs/ITP_bodyweight_all_cohorts.xlsx). See Bouvet and Partridge, [Body weight modifies the efficacy of lifespan-extending interventions in ad libitum-fed mice](https://doi.org/10.64898/2026.11.10.765234), the [upstream data terms](https://github.com/QuantCell/body-weight-geroprotector-efficacy/blob/97a655660de7aaf6a25e3f5e7e3802d20762fe19/DATA_LICENSE.md) and the [source study references](https://github.com/QuantCell/body-weight-geroprotector-efficacy/blob/97a655660de7aaf6a25e3f5e7e3802d20762fe19/data/inputs/itp_experiment_references.csv).

The workbook contains 36,973 distinct cohort and mouse identifier pairs. The source field for paired records in the two principal comparisons identifies GeneNetwork or the Mouse Phenome Database. It does not independently establish the date or origin of every individual weighing. The combined workbook is a dependency of the analysis.

## Optional annual validation

The [Mouse Phenome Database ITP1 project](https://phenome.jax.org/projects/ITP1) provided the [C2009 annual file](https://phenome.jax.org/getcurationfile?id=798&mode=download) and [C2015 annual file](https://phenome.jax.org/getcurationfile?id=748&mode=download). Save the original files as C2009.xlsx and C2015.xlsx. The analysis used preserved snapshots. Availability at the provider may change. If they cannot be retrieved, use the [single-workbook procedure](REPRODUCE.md).

These annual files confirm shared fields of the survival records. They cannot verify the longitudinal weights. The principal studies are [Miller et al., 2014](https://doi.org/10.1111/acel.12194) and [Strong et al., 2020](https://doi.org/10.1111/acel.13269). The recorded event is the ITP endpoint, including protocol-defined euthanasia. A removal from follow-up has a different interpretation.

## Provenance and reuse

The software was written for this reanalysis. No upstream analysis code or raw workbooks are bundled. Cite the original studies and providers when reusing their data. The license for this software does not grant rights to third-party inputs.
