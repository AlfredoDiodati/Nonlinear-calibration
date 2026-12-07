/*
The bias-corrected grids of montecarlo/bias_corrected_true_configuration_recovery.c
against the two Seri grids they are to be compared with, on the benchmarks
every grid with rows holds, into bias_corrected_recovery_report.txt in the
directory of montecarlo/bias_expansion_files.h's setting:

  naive          bin/naive_true_configuration_recovery,
                 the squared error with nothing subtracted, 999 loss rows
  adjusted       bin/adjusted_true_configuration_recovery,
                 the variance term removed with the mean of runs 900 to 999,
                 899 loss rows
  bias corrected the variance term and the finite-sample biases removed,
                 the same rows as adjusted
  weighted bias corrected
                 the same, each entry weighted by its inverse response
                 variance averaged over the configurations
                 (montecarlo/weighted_bias_corrected_loss.h)

A grid with no rows is left out. The two bias-corrected grids are read from
their result or, while they run, from their progress file. Per model (the linear projection and both states under the
causal HP cycle at the estimated lambda) and grid: the share of benchmarks
whose confidence set holds the benchmark's configuration, the share where it
is the only member, the share where it has the smallest mean loss, its mean
rank by mean loss (1 the smallest, out of 1000), and the mean and median set
size. Then, per pair of grids, the share where both, only the first, only the
second and neither set holds the configuration. Then the bootstrap of the
benchmarks' own bias (benchmark_bootstrap_settings.i32): the quantiles of the
block length, the mean number of draws and the share whose stopping rule was
met before the largest number of draws.

The naive and adjusted grids are the ones on each horizon's own rows. On common
rows the comparison therefore sets them against another estimator than the
bias-corrected grid's, which the report says, until those two grids exist on
common rows too.

The same shares go to bias_corrected_identification_table.tex in the same
directory, one block per grid stacked vertically: per model, the share of
benchmarks whose set holds the benchmark's configuration, the share where it has
the smallest mean loss and the median set size, over the benchmarks every grid
with rows holds.

Reads only the grids' rows.
*/

#include "montecarlo/bias_expansion_files.h"
#include <et_al./frame/gzip.h>

#define N_GRIDS 4
static const char *const grid_name[N_GRIDS] = { "naive", "adjusted", "bias corrected", "weighted bias corrected" };

typedef struct {
    signed char in_set;
    unsigned char alone, first;
    short rank, set_size;
} Row;

static int compare_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

/* The rows of a grid as text, from the gzip result at result_path, else from
   the plain progress file at progress_path (NULL for none); NULL when neither
   exists. */
static char *read_rows(const char *result_path, const char *progress_path, const char **source) {
    FILE *f = fopen(result_path, "rb");
    int compressed = f != NULL;
    *source = result_path;
    if (!f && progress_path) {
        f = fopen(progress_path, "rb");
        *source = progress_path;
    }
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long length = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *bytes = malloc((size_t)length + 1);
    assert(bytes);
    size_t n_read = fread(bytes, 1, (size_t)length, f);
    assert(n_read == (size_t)length);
    (void)n_read;
    fclose(f);
    if (!compressed) {
        bytes[length] = 0;
        return (char *)bytes;
    }
    size_t text_length;
    unsigned char *text = gzip_inflate(bytes, (size_t)length, &text_length);
    free(bytes);
    char *out = malloc(text_length + 1);
    assert(out);
    memcpy(out, text, text_length);
    out[text_length] = 0;
    free(text);
    return out;
}

int main(void) {
    int n_samples = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_samples);
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    const int n_benchmark_runs = n_replicates - REFERENCE_RUNS;
    int highest = 0;
    for (int i = 0; i < n_samples; i++) if (samples[i].index > highest) highest = samples[i].index;
    int *sample_of_cop = malloc((size_t)(highest + 1) * sizeof(int));
    assert(sample_of_cop);
    for (int c = 0; c <= highest; c++) sample_of_cop[c] = -1;
    for (int i = 0; i < n_samples; i++) sample_of_cop[samples[i].index] = i;

    char bias_result[640], bias_progress[640];
    snprintf(bias_result, sizeof bias_result, "%s/true_configuration_recovery.csv.gz", BIAS_EXPANSION_DIR);
    snprintf(bias_progress, sizeof bias_progress, "%s/true_configuration_recovery_progress.csv", BIAS_EXPANSION_DIR);
    char weighted_result[640], weighted_progress[640];
    snprintf(weighted_result, sizeof weighted_result, "%s/weighted_true_configuration_recovery.csv.gz",
             BIAS_EXPANSION_DIR);
    snprintf(weighted_progress, sizeof weighted_progress, "%s/weighted_true_configuration_recovery_progress.csv",
             BIAS_EXPANSION_DIR);
    const char *result_path[N_GRIDS] = {
        "out/montecarlo/seri_uncorrected_true_configuration_recovery.csv.gz",
        "out/montecarlo/seri_held_out_mean_true_configuration_recovery_100_mean_runs.csv.gz", bias_result,
        weighted_result
    };
    const char *progress_path[N_GRIDS] = { NULL, NULL, bias_progress, weighted_progress };

    const size_t per_grid = (size_t)BIAS_N_MODELS * n_samples * n_benchmark_runs;
    Row *rows = malloc((size_t)N_GRIDS * per_grid * sizeof(Row));
    assert(rows);
    for (size_t i = 0; i < N_GRIDS * per_grid; i++) rows[i].in_set = -1;
    const char *source[N_GRIDS];
    int present[N_GRIDS];
    for (int grid = 0; grid < N_GRIDS; grid++) {
        char *text = read_rows(result_path[grid], progress_path[grid], &source[grid]);
        present[grid] = text != NULL;
        if (!text) continue;
        char *line = strchr(text, '\n');
        while (line && *++line) {
            char *end = strchr(line, '\n');
            if (!end) break;
            *end = 0;
            char label[MODEL_LABEL_CAPACITY];
            int cop, run, in_set, rank, set_size, converged, dropped, lowest;
            double pvalue, final_pvalue;
            if (sscanf(line, "%63[^,],%d,%d,%d,%d,%lf,%d,%d,%lf,%d,%d", label, &cop, &run, &in_set, &rank, &pvalue,
                       &set_size, &converged, &final_pvalue, &dropped, &lowest) == 11
                && cop >= 0 && cop <= highest && sample_of_cop[cop] >= 0 && run >= 0 && run < n_benchmark_runs)
                for (int model = 0; model < BIAS_N_MODELS; model++)
                    if (strcmp(label, grid >= 2 ? bias_expansion_model_label(model)
                                                          : model_label[bias_expansion_cache_model[model]]) == 0) {
                        Row *r = &rows[grid * per_grid
                                       + ((size_t)model * n_samples + sample_of_cop[cop]) * n_benchmark_runs + run];
                        r->in_set = (signed char)in_set;
                        r->alone = in_set && set_size == 1;
                        r->first = lowest == cop;
                        r->rank = (short)rank;
                        r->set_size = (short)set_size;
                    }
            line = end;
        }
        free(text);
    }

    char report_path[640];
    snprintf(report_path, sizeof report_path, "%s/bias_corrected_recovery_report.txt", BIAS_EXPANSION_DIR);
    FILE *report = fopen(report_path, "w");
    assert(report);
    fprintf(report, "True configuration recovery, naive, adjusted, bias-corrected and weighted bias-corrected losses, "
                    "seri_mcs at alpha 0.05,\n"
                    "over the benchmarks (runs 0 to %d of %d configurations) all grids with rows hold.\n",
            n_benchmark_runs - 1, n_samples);
    if (BIAS_EXPANSION_ROWS == LP_ROWS_COMMON)
        fprintf(report, "The bias-corrected grid is on common rows, the naive and adjusted grids on each horizon's "
                        "own rows:\nthe comparison is across estimators.\n");
    fprintf(report, "\n");
    for (int grid = 0; grid < N_GRIDS; grid++)
        fprintf(report, "%s: %s\n", grid_name[grid], present[grid] ? source[grid] : "no rows");
    int *sizes = malloc((size_t)n_samples * n_benchmark_runs * sizeof(int));
    assert(sizes);
    long table_n[BIAS_N_MODELS] = { 0 };
    double table_in_set[BIAS_N_MODELS][N_GRIDS], table_first[BIAS_N_MODELS][N_GRIDS],
        table_median[BIAS_N_MODELS][N_GRIDS];
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        const size_t offset = (size_t)model * n_samples * n_benchmark_runs;
        long n_common = 0;
        for (size_t i = 0; i < (size_t)n_samples * n_benchmark_runs; i++) {
            int all = 1;
            for (int grid = 0; grid < N_GRIDS; grid++) all = all && (!present[grid] || rows[grid * per_grid + offset + i].in_set >= 0);
            n_common += all;
        }
        fprintf(report, "\n%s, %ld benchmarks held by all grids with rows\n", bias_expansion_model_label(model), n_common);
        if (!n_common) continue;
        fprintf(report, "grid, in set, alone, first, mean rank, mean size, median size\n");
        for (int grid = 0; grid < N_GRIDS; grid++) {
            if (!present[grid]) continue;
            long n = 0, in_set = 0, alone = 0, first = 0;
            double rank = 0, size = 0;
            for (size_t i = 0; i < (size_t)n_samples * n_benchmark_runs; i++) {
                int all = 1;
                for (int g = 0; g < N_GRIDS; g++) all = all && (!present[g] || rows[g * per_grid + offset + i].in_set >= 0);
                if (!all) continue;
                const Row *r = &rows[grid * per_grid + offset + i];
                sizes[n++] = r->set_size;
                in_set += r->in_set;
                alone += r->alone;
                first += r->first;
                rank += r->rank;
                size += r->set_size;
            }
            qsort(sizes, (size_t)n, sizeof(int), compare_int);
            double median = n % 2 ? sizes[n / 2] : 0.5 * (sizes[n / 2 - 1] + sizes[n / 2]);
            table_n[model] = n;
            table_in_set[model][grid] = 100.0 * in_set / n;
            table_first[model][grid] = 100.0 * first / n;
            table_median[model][grid] = median;
            fprintf(report, "%s, %.1f%%, %.1f%%, %.1f%%, %.1f, %.2f, %.1f\n", grid_name[grid], 100.0 * in_set / n,
                    100.0 * alone / n, 100.0 * first / n, rank / n, size / n, median);
        }
        for (int a = 0; a < N_GRIDS; a++)
            for (int b = a + 1; b < N_GRIDS; b++) {
                if (!present[a] || !present[b]) continue;
                long n = 0, both = 0, only_a = 0, only_b = 0;
                for (size_t i = 0; i < (size_t)n_samples * n_benchmark_runs; i++) {
                    int all = 1;
                    for (int g = 0; g < N_GRIDS; g++) all = all && (!present[g] || rows[g * per_grid + offset + i].in_set >= 0);
                    if (!all) continue;
                    int in_a = rows[a * per_grid + offset + i].in_set, in_b = rows[b * per_grid + offset + i].in_set;
                    n++;
                    both += in_a && in_b;
                    only_a += in_a && !in_b;
                    only_b += !in_a && in_b;
                }
                fprintf(report, "%s against %s: both %.1f%%, only the first %.1f%%, only the second %.1f%%, "
                                "neither %.1f%%\n", grid_name[a], grid_name[b], 100.0 * both / n, 100.0 * only_a / n,
                        100.0 * only_b / n, 100.0 * (n - both - only_a - only_b) / n);
            }
    }

    BiasExpansionFile settings = bias_expansion_open_unfinished(BIAS_EXPANSION_BOOTSTRAP_SETTINGS, 0, n_samples,
                                                                n_benchmark_runs, BIAS_N_MODELS * 4, sizeof(int));
    if (settings.mapping) {
        fprintf(report, "\nBootstrap of each benchmark's own bias, over the benchmarks done so far:\n");
        for (int model = 0; model < BIAS_N_MODELS; model++) {
            long n = 0, met = 0;
            double draws = 0;
            for (size_t i = 0; i < (size_t)n_samples * n_benchmark_runs; i++) {
                const int *s = (const int *)settings.data + i * BIAS_N_MODELS * 4 + model * 4;
                if (s[1] == 0) continue;
                sizes[n++] = s[0];
                draws += s[1];
                met += s[3];
            }
            if (!n) continue;
            qsort(sizes, (size_t)n, sizeof(int), compare_int);
            fprintf(report, "%s: %ld benchmarks, block length 5%% %d, median %d, 95%% %d, largest %d; mean draws %.0f; "
                            "stopping rule met %.1f%%\n", bias_expansion_model_label(model), n, sizes[n / 20],
                    sizes[n / 2], sizes[n * 19 / 20], sizes[n - 1], draws / n, 100.0 * met / n);
        }
        bias_expansion_close(&settings);
    }
    fclose(report);
    fprintf(stderr, "wrote %s\n", report_path);

    /* The Seri et al. set is M^(2) in the paper, so the table keeps index 2. */
    char table_path[640];
    snprintf(table_path, sizeof table_path, "%s/bias_corrected_identification_table.tex", BIAS_EXPANSION_DIR);
    FILE *table = fopen(table_path, "w");
    assert(table);
    static const char *const row_label[BIAS_N_MODELS] = { "LP", "NLP" };
    static const char *const block_label[N_GRIDS] = { "Naive", "Variance-corrected", "Bias-corrected", "Weighted bias-corrected" };
    fprintf(table, "\\begin{table}[t]\n\\centering\n");
    fprintf(table, "\\caption{Recovery Study for Simulated Validation Data, Bias-Corrected Loss}\n");
    fprintf(table, "\\label{tab:identification_table}\n");
    fprintf(table, "\\begin{tabular}{l rrr}\n\\toprule\n");
    /* One block per grid, stacked, each with its own heading and column labels. */
    for (int grid = 0; grid < N_GRIDS; grid++) {
        if (!present[grid]) continue;
        if (grid > 0) fprintf(table, "\\addlinespace\n");
        fprintf(table, " & \\multicolumn{3}{c}{%s} \\\\\n\\cmidrule(lr){2-4}\n", block_label[grid]);
        fprintf(table, "\\rule{0pt}{3ex} & $\\params^*_2 \\in \\mathcal{M}\\explab{2}$ & "
                       "$\\params^*_2=\\params\\udagg_2$ & $\\text{Med}|\\mathcal{M}\\explab{2}|$ \\\\\n");
        fprintf(table, "\\cmidrule(lr){2-2}\\cmidrule(lr){3-3}\\cmidrule(lr){4-4}\n");
        for (int model = 0; model < BIAS_N_MODELS; model++) {
            if (table_n[model] > 0)
                fprintf(table, "%s & %.2f\\%% & %.2f\\%% & %g \\\\\n", row_label[model], table_in_set[model][grid],
                        table_first[model][grid], table_median[model][grid]);
            else
                fprintf(table, "%s & - & - & - \\\\\n", row_label[model]);
        }
    }
    fprintf(table, "\\bottomrule\n\\end{tabular}\n");
    fprintf(table, "%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%\n");
    fprintf(table, "\\begin{tablenotes}\n");
    fprintf(table, "\\item \\footnotesize \\textit{Note:} share of the Monte Carlo runs whose \\mcs holds the true "
                   "configuration $\\params^*_2 \\in \\mathcal{M}\\explab{2}$; share where the true configuration "
                   "has the smallest mean loss $\\params^*_2=\\params\\udagg_2$; and median size of the final MCS "
                   "$\\text{Med}|\\mathcal{M}\\explab{2}|$; at a 5\\%% confidence level for the procedure of "
                   "\\cite{Seri-et-al-ES-2021}. Naive column uses squared error as loss; adjusted column uses "
                   "squared error minus the variance contribution correction; bias-corrected column additionally "
                   "removes the finite-sample bias of each configuration's impulse response and of the "
                   "benchmark's%s.\n", present[3] ? "; weighted bias-corrected column weights each response by "
                   "its inverse variance, averaged over the configurations, instead of averaging the responses" : "");
    fprintf(table, "\\end{tablenotes}\n\\end{table}\n");
    fclose(table);
    fprintf(stderr, "wrote %s\n", table_path);
    free(sizes);
    free(rows);
    free(sample_of_cop);
    lp_free_samples(samples, n_samples);
    return 0;
}
