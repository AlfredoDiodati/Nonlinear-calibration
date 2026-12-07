/*
The Seri true configuration recovery grids: does the model confidence set
hold the configuration a benchmark run was simulated from? By default the
grid under loss (3.3) of docs/bias_expansion_requirements.md
(montecarlo/bias_corrected_loss.h): the variance term removed, each
configuration's responses less its simulation bias, and the benchmark's
responses less their own bias from the circular block bootstrap of the
benchmark's series (montecarlo/lp_benchmark_bias.c).

The reference runs are the last
REFERENCE_RUNS = 100 of every configuration (runs 900 to 999), which give the
mean response and the simulation bias and nothing else; the benchmarks are
runs 0 to 899 of every configuration; the benchmark's run index is held out of
every column; a run with a missing response in any column is dropped; et_al's
seri_mcs at alpha 0.05. Models: the linear projection and both states of the
state-dependent projection under the causal HP cycle at the estimated lambda,
900,000 benchmarks each, on the rows of montecarlo/bias_expansion_files.h's
setting.

Reads the responses of that setting (bias_expansion_response_cache: per
horizon the grids' caches, on common rows those of
make mc-lp_common_rows_response_cache) and requires the setting's directory to
hold the outputs of make mc-lp_simulation_bias and make mc-lp_benchmark_bias.
A test build with PARTIAL_BENCHMARK_BIAS reads an unfinished benchmark bias
file and skips the benchmarks it does not hold yet.

Machines: et_al's cluster/cluster.h. A task is one benchmark run index and a
block of SAMPLES_PER_TASK consecutive configurations: their benchmarks' tests,
each against every configuration. The task carries each benchmark's response
less its own bias; the job carries every configuration's simulation bias, the
variance terms and the loss runs; a worker reads the responses of every run
from its own copy of the response cache, under WORKER_RESPONSE_CACHE_DIR
relative to its working directory. Per horizon the cache is not one file, so
that setting runs on this machine alone. This machine computes tasks as well.
CLUSTER_ADDRS, a space-separated list of "ip" or "ip:port", names the other
machines; without it they are found by broadcast; "none" keeps the job on this
machine. RUNS_PER_MAP benchmark run indices go out as
one job. A benchmark's outcome depends only on the data, so it is the same
whichever machine computes it, up to the BLAS of that machine.

The same program is the adjusted and the naive grid, by the build setting
GRID_LOSS (make bin/adjusted_true_configuration_recovery and
bin/naive_true_configuration_recovery). Adjusted: both biases at zero, so the
squared error less the variance term, with each configuration's mean response
from its reference runs. Naive: the variance term at zero as well, the plain
squared error, no reference runs, every run a benchmark and every other run a
loss row. Both read the grids' own per-horizon response caches, a worker its
copy under out/montecarlo/sweep_grid_response_cache relative to its working
directory. On runs 0 and 1 of the first 40 configurations both reproduced
exactly the rows of the single-machine programs they replaced
(out/montecarlo/grid_loss_modes_check/; the programs are in the git history).

The weighted bias-corrected grid (make bin/weighted_bias_corrected_true_configuration_recovery_common_rows)
is the bias-corrected grid with the entries weighted by their inverse response
variance, averaged over every configuration's reference runs, in place of the
plain average (montecarlo/weighted_bias_corrected_loss.h). It reads the same
inputs and writes the weights of each model to
<stem>_entry_weights_<name>.csv. A test build with
UNIFORM_ENTRY_WEIGHTS gives every entry the weight 1 / entries, which is the
bias-corrected grid's loss up to rounding.

Resumable at benchmark granularity: rows go to <stem>_progress.csv,
compressed to <stem>.csv.gz when every benchmark of both models is done. The
stem is GRID_OUTPUT_STEM, by default true_configuration_recovery in the
setting's directory for the bias-corrected grid,
weighted_true_configuration_recovery there for the weighted one, and the paths
montecarlo/recovery_report.c reads for the other two. The model label carries
_common_rows on common rows.
*/

#define _DEFAULT_SOURCE
#include "montecarlo/bias_corrected_loss.h"
#include "montecarlo/weighted_bias_corrected_loss.h"
#include "montecarlo/bias_expansion_files.h"
#include "montecarlo/progress_file.h"
#include <et_al./inference/seri_mcs.h>
#include <et_al./frame/frame.h>
#include <et_al./frame/gzip.h>
#include <et_al./cluster/cluster.h>
#include <cblas.h>

#ifndef MINIMUM_BATCH
#define MINIMUM_BATCH 64
#endif
#ifndef ALPHA
#define ALPHA 0.05
#endif
#ifndef RUN_LIMIT
#define RUN_LIMIT 1000000
#endif
#ifndef BENCHMARK_LIMIT
#define BENCHMARK_LIMIT 1000000
#endif
#ifndef SAMPLES_PER_TASK
#define SAMPLES_PER_TASK 250
#endif
#ifndef RUNS_PER_MAP
#define RUNS_PER_MAP 32
#endif
/* The loss the grid computes, a build setting. The adjusted and the naive
   grids are this program with the biases at zero, and the naive one also with
   the variance term at zero and every run both a benchmark and a loss row; both
   read the grids' own per-horizon response caches. */
#define GRID_LOSS_BIAS_CORRECTED 0
#define GRID_LOSS_ADJUSTED 1
#define GRID_LOSS_NAIVE 2
#define GRID_LOSS_WEIGHTED_BIAS_CORRECTED 3
#ifndef GRID_LOSS
#define GRID_LOSS GRID_LOSS_BIAS_CORRECTED
#endif
/* The two grids that remove the biases read the bias files and the response
   cache of montecarlo/bias_expansion_files.h's setting. */
#define GRID_REMOVES_BIAS (GRID_LOSS == GRID_LOSS_BIAS_CORRECTED || GRID_LOSS == GRID_LOSS_WEIGHTED_BIAS_CORRECTED)
#if !GRID_REMOVES_BIAS && BIAS_EXPANSION_ROWS != LP_ROWS_PER_HORIZON
#error "the adjusted and the naive grids read the per-horizon response caches: build with LP_ROWS_PER_HORIZON"
#endif
/* The reference runs that give each configuration's mean response, the last
   ones of every configuration; the naive grid has none. */
#if GRID_LOSS == GRID_LOSS_NAIVE
#define GRID_REFERENCE_RUNS 0
#else
#define GRID_REFERENCE_RUNS REFERENCE_RUNS
#endif
/* Where the rows go, <stem>_progress.csv while the grid runs and <stem>.csv.gz
   once it is complete: the paths montecarlo/recovery_report.c reads. */
#ifndef GRID_OUTPUT_STEM
#if GRID_LOSS == GRID_LOSS_NAIVE
#define GRID_OUTPUT_STEM "out/montecarlo/seri_uncorrected_true_configuration_recovery"
#elif GRID_LOSS == GRID_LOSS_ADJUSTED
#define GRID_OUTPUT_STEM "out/montecarlo/seri_held_out_mean_true_configuration_recovery_100_mean_runs"
#else
/* BIAS_EXPANSION_DIR is not a string literal, so this stem is put together at run
   time, in main. */
#if GRID_LOSS == GRID_LOSS_WEIGHTED_BIAS_CORRECTED
#define GRID_OUTPUT_STEM_IN_BIAS_DIR "weighted_true_configuration_recovery"
#else
#define GRID_OUTPUT_STEM_IN_BIAS_DIR "true_configuration_recovery"
#endif
#endif
#endif
#ifndef WORKER_RESPONSE_CACHE_DIR
#if GRID_REMOVES_BIAS
#define WORKER_RESPONSE_CACHE_DIR BIAS_EXPANSION_DIR
#else
#define WORKER_RESPONSE_CACHE_DIR RESPONSE_CACHE_DIR_DEFAULT
#endif
#endif
#define HEADER "model,benchmark_cop,benchmark_run,in_set,rank,pvalue,set_size,decided_by_accepted_test," \
               "final_pvalue,n_dropped_replicates,lowest_loss_cop,set_members\n"

/* A task's input column: the benchmark run, the first configuration of the
   block, the number of configurations in it, then per configuration of the
   block a flag (1: test this benchmark) and the benchmark's response less its
   own bias. Its output column, per configuration of the block: the outcome
   fields below and the set members as bits, 32 configurations to an entry. */
#define INPUT_RUN_ROW 0
#define INPUT_FIRST_ROW 1
#define INPUT_COUNT_ROW 2
#define INPUT_BLOCK_ROW 3
enum { OUT_IN_SET, OUT_RANK, OUT_PVALUE, OUT_SET_SIZE, OUT_CONVERGED, OUT_FINAL_PVALUE, OUT_LOWEST, OUT_MEMBERS };

/* The job's shared matrix: row i < n_samples holds configuration i's
   simulation bias (dim entries) then its variance term for every loss run
   (n_loss entries); row n_samples holds the model, n_replicates, n_loss, dim
   and the loss runs from column SHARED_LOSS_RUNS_COLUMN; row n_samples + 1
   holds each configuration's cop number; row n_samples + 2 holds the weight of
   every entry, read by the weighted grid only. */
enum { SHARED_MODEL, SHARED_REPLICATES, SHARED_LOSS, SHARED_DIM, SHARED_LOSS_RUNS_COLUMN };
#define SHARED_EXTRA_ROWS 3

static LpSample *samples;
static int n_samples = 0, n_replicates = 0, n_benchmark_runs = 0;
static char output_stem[560], progress_path[640], result_path[640];

static int member_words(int n) { return (n + 31) / 32; }
static int output_stride(int n) { return OUT_MEMBERS + member_words(n); }

static size_t done_index(int model, int sample, int replicate) {
    return ((size_t)model * n_samples + sample) * n_replicates + replicate;
}

static unsigned char *read_done(long *n_done) {
    unsigned char *done = calloc((size_t)BIAS_N_MODELS * n_samples * n_replicates, 1);
    assert(done);
    int highest = 0;
    for (int i = 0; i < n_samples; i++) if (samples[i].index > highest) highest = samples[i].index;
    int *sample_of_cop = malloc((size_t)(highest + 1) * sizeof(int));
    assert(sample_of_cop);
    for (int c = 0; c <= highest; c++) sample_of_cop[c] = -1;
    for (int i = 0; i < n_samples; i++) sample_of_cop[samples[i].index] = i;
    *n_done = 0;
    FILE *f = fopen(progress_path, "r");
    if (f) {
        char line[16384];
        int first = 1;
        while (fgets(line, sizeof line, f)) {
            if (first) { first = 0; continue; }
            char label[MODEL_LABEL_CAPACITY];
            int cop, replicate;
            if (sscanf(line, "%63[^,],%d,%d,", label, &cop, &replicate) != 3) continue;
            if (cop < 0 || cop > highest || sample_of_cop[cop] < 0) continue;
            if (replicate < 0 || replicate >= n_benchmark_runs) continue;
            for (int model = 0; model < BIAS_N_MODELS; model++) {
                if (strcmp(label, bias_expansion_model_label(model)) != 0) continue;
                size_t at = done_index(model, sample_of_cop[cop], replicate);
                if (!done[at]) { done[at] = 1; (*n_done)++; }
            }
        }
        fclose(f);
    }
    free(sample_of_cop);
    return done;
}

/* What a machine keeps between tasks: the responses of the model in hand and
   the loss matrices reused by every batch. On this machine the coordinator
   sets the cache before the first job; a worker opens its own copy. */
typedef struct {
    int model, cache_owned;
    ResponseCache cache;
    int slot_rows, slot_samples, batch;
    DataFrame *slot;
    Mat *slot_numeric;
    char (*name_buffer)[128];
    const char **model_name;
} GridMachine;

static GridMachine machine_state = { -1, 0, {0}, -1, 0, 0, NULL, NULL, NULL, NULL };

static void release_slots(GridMachine *m) {
    if (m->slot_rows >= 0)
        for (int k = 0; k < m->batch; k++) df_free(&m->slot[k]);
    free(m->slot);
    free(m->slot_numeric);
    free(m->name_buffer);
    free(m->model_name);
    m->slot = NULL, m->slot_numeric = NULL, m->name_buffer = NULL, m->model_name = NULL;
    m->slot_rows = -1;
}

/* The common-rows response cache of model, from WORKER_RESPONSE_CACHE_DIR. */
static ResponseCache worker_open_cache(int model, int n_configurations, int n_runs) {
    if (!GRID_REMOVES_BIAS) {
        /* The grids' own cache, montecarlo/response_cache.h's file and header. */
        int cache_model = bias_expansion_cache_model[model];
        int expected[4] = { cache_model, n_configurations, n_runs, response_dim(cache_model) };
        size_t length = sizeof expected + (size_t)n_configurations * n_runs * expected[3] * sizeof(float);
        char path[640];
        snprintf(path, sizeof path, "%s/%s.f32", WORKER_RESPONSE_CACHE_DIR, model_label[cache_model]);
        void *mapping = _response_cache_map(path, length, 0);
        if (!mapping || memcmp(mapping, expected, sizeof expected) != 0) {
            fprintf(stderr, "worker: no usable response cache at %s\n", path);
            exit(1);
        }
        ResponseCache cache = { cache_model, n_configurations, n_runs, expected[3],
                                (float *)((char *)mapping + sizeof expected), 0, mapping, length };
        return cache;
    }
    assert(BIAS_EXPANSION_ROWS == LP_ROWS_COMMON && "a worker reads only the common-rows cache");
    char path[640];
    snprintf(path, sizeof path, "%s/response_cache/%s.f32", WORKER_RESPONSE_CACHE_DIR, bias_expansion_model_label(model));
    BiasExpansionFile shape = _bias_expansion_shape(BIAS_EXPANSION_CACHE, model, n_configurations, n_runs,
                                                    bias_expansion_dim(model), sizeof(float));
    void *mapping = _response_cache_map(path, shape.length, 0);
    if (!mapping || memcmp(mapping, shape.header, sizeof shape.header) != 0) {
        fprintf(stderr, "worker: no usable response cache at %s\n", path);
        exit(1);
    }
    ResponseCache cache = { -1, n_configurations, n_runs, bias_expansion_dim(model),
                            (float *)((char *)mapping + sizeof shape.header), 0, mapping, shape.length };
    return cache;
}

static void prepare_machine(GridMachine *m, int model, int n_configurations, int n_runs, int n_kept,
                            const Mat shared, int n_threads) {
    if (m->model != model) {
        if (m->cache_owned) response_cache_free(&m->cache);
        m->cache = worker_open_cache(model, n_configurations, n_runs);
        m->cache_owned = 1;
        m->model = model;
        release_slots(m);
    }
    if (m->slot_rows == n_kept && m->slot_samples == n_configurations) return;
    release_slots(m);
    m->batch = (MINIMUM_BATCH + n_threads - 1) / n_threads * n_threads;
    m->slot = malloc((size_t)m->batch * sizeof(DataFrame));
    m->slot_numeric = malloc((size_t)m->batch * sizeof(Mat));
    m->name_buffer = malloc((size_t)n_configurations * sizeof *m->name_buffer);
    m->model_name = malloc((size_t)n_configurations * sizeof(char *));
    assert(m->slot && m->slot_numeric && m->name_buffer && m->model_name);
    for (int i = 0; i < n_configurations; i++) {
        snprintf(m->name_buffer[i], sizeof m->name_buffer[i], "cop_%04d_%s",
                 (int)AT(shared, n_configurations + 1, i), bias_expansion_model_name[model]);
        m->model_name[i] = m->name_buffer[i];
    }
    Mat empty = mat_new(n_kept, n_configurations);
    for (int k = 0; k < m->batch; k++) {
        m->slot[k] = df_from_matrix(empty, m->model_name);
        m->slot_numeric[k] = m->slot[k].numeric;
    }
    mat_free(empty);
    m->slot_rows = n_kept;
    m->slot_samples = n_configurations;
}

/* The outcome of one benchmark's test, written into column of results from
   row base on, with the layout of the output column. */
static void test_benchmark(const DataFrame *losses, int benchmark_sample, int n_configurations, int base,
                           Mat results, int column) {
    SeriMCSResult res = seri_mcs(losses, ALPHA);
    double benchmark_mean = res.L_bar[benchmark_sample];
    int rank = 1, lowest = 0;
    double lowest_mean = INFINITY;
    for (int sample = 0; sample < n_configurations; sample++) {
        double mean = res.L_bar[sample];
        if (mean < lowest_mean) { lowest_mean = mean; lowest = sample; }
        if (sample != benchmark_sample && mean < benchmark_mean) rank++;
    }
    AT(results, base + OUT_IN_SET, column) = mcs_in_set(&res.mcs, benchmark_sample);
    AT(results, base + OUT_RANK, column) = rank;
    AT(results, base + OUT_PVALUE, column) = res.mcs.pvalue[benchmark_sample];
    AT(results, base + OUT_SET_SIZE, column) = res.mcs.n_surviving;
    AT(results, base + OUT_CONVERGED, column) = res.mcs.converged;
    AT(results, base + OUT_FINAL_PVALUE, column) = res.mcs.final_pvalue;
    AT(results, base + OUT_LOWEST, column) = lowest;
    for (int w = 0; w < member_words(n_configurations); w++) {
        uint32_t bits = 0;
        for (int b = 0; b < 32 && w * 32 + b < n_configurations; b++)
            if (mcs_in_set(&res.mcs, w * 32 + b)) bits |= (uint32_t)1 << b;
        AT(results, base + OUT_MEMBERS + w, column) = (mreal)bits;
    }
    seri_mcs_free(&res);
}

/* The task every machine runs: the tests of one benchmark run index over a
   block of configurations, in batches that share the loss computation. */
static void grid_range(ClusterChunk *chunk) {
    GridMachine *m = chunk->ctx ? (GridMachine *)chunk->ctx : &machine_state;
    const Mat shared = chunk->shared;
    const int n_configurations = shared.r - SHARED_EXTRA_ROWS;
    const int model = (int)AT(shared, n_configurations, SHARED_MODEL);
    const int n_runs = (int)AT(shared, n_configurations, SHARED_REPLICATES);
    const int n_loss = (int)AT(shared, n_configurations, SHARED_LOSS);
    const int dim = (int)AT(shared, n_configurations, SHARED_DIM);
    const int n_threads = omp_get_num_procs();
    const int stride = output_stride(n_configurations);

    int *loss_runs = malloc((size_t)n_loss * sizeof(int));
    int *kept = malloc((size_t)n_loss * sizeof(int));
    int *kept_position = malloc((size_t)n_loss * sizeof(int));
    double *shift = malloc((size_t)n_configurations * dim * sizeof(double));
    double *own_deviation = malloc((size_t)n_configurations * n_loss * sizeof(double));
    double *weight = malloc((size_t)dim * sizeof(double));
    assert(loss_runs && kept && kept_position && shift && own_deviation && weight);
    for (int p = 0; p < n_loss; p++) loss_runs[p] = (int)AT(shared, n_configurations, SHARED_LOSS_RUNS_COLUMN + p);
    for (int i = 0; i < n_configurations; i++)
        for (int h = 0; h < dim; h++) shift[(size_t)i * dim + h] = AT(shared, i, h);
    for (int h = 0; h < dim; h++) weight[h] = AT(shared, n_configurations + 2, h);

    for (int j = 0; j < chunk->inputs.c; j++) {
        const int replicate = (int)AT(chunk->inputs, INPUT_RUN_ROW, j);
        const int first = (int)AT(chunk->inputs, INPUT_FIRST_ROW, j);
        const int count = (int)AT(chunk->inputs, INPUT_COUNT_ROW, j);
        int n_kept = 0;
        for (int position = 0; position < n_loss; position++)
            if (loss_runs[position] != replicate) {
                kept_position[n_kept] = position;
                kept[n_kept++] = loss_runs[position];
            }
        prepare_machine(m, model, n_configurations, n_runs, n_kept, shared, n_threads);
        for (int i = 0; i < n_configurations; i++)
            for (int row = 0; row < n_kept; row++)
                own_deviation[(size_t)i * n_kept + row] = AT(shared, i, dim + kept_position[row]);
        for (int r = 0; r < chunk->results.r; r++) AT(chunk->results, r, j) = 0;

        double *reference = calloc((size_t)dim * m->batch, sizeof(double));
        int *batch_sample = malloc((size_t)m->batch * sizeof(int));
        int *batch_offset = malloc((size_t)m->batch * sizeof(int));
        assert(reference && batch_sample && batch_offset);
        for (int offset = 0; offset < count;) {
            int n_batch = 0;
            while (offset < count && n_batch < m->batch) {
                const int row = INPUT_BLOCK_ROW + offset * (1 + dim);
                if (AT(chunk->inputs, row, j) != 0) {
                    for (int h = 0; h < dim; h++)
                        reference[(size_t)h * m->batch + n_batch] = AT(chunk->inputs, row + 1 + h, j);
                    batch_sample[n_batch] = first + offset;
                    batch_offset[n_batch++] = offset;
                }
                offset++;
            }
            if (!n_batch) continue;
#if GRID_LOSS == GRID_LOSS_WEIGHTED_BIAS_CORRECTED
            weighted_loss_fill(&m->cache, kept, n_kept, reference, n_batch, m->batch, shift, weight, own_deviation,
                               m->slot_numeric, n_threads);
#else
            bias_corrected_loss_fill(&m->cache, kept, n_kept, reference, n_batch, m->batch, shift, own_deviation,
                                     m->slot_numeric, n_threads);
#endif
            #pragma omp parallel for schedule(dynamic, 1) num_threads(n_threads)
            for (int k = 0; k < n_batch; k++)
                test_benchmark(&m->slot[k], batch_sample[k], n_configurations, batch_offset[k] * stride,
                               chunk->results, j);
        }
        free(reference);
        free(batch_sample);
        free(batch_offset);
    }
    free(loss_runs);
    free(kept);
    free(kept_position);
    free(shift);
    free(own_deviation);
    free(weight);
}

/* The machines in CLUSTER_ADDRS, or those that answer a broadcast; this
machine alone when CLUSTER_ADDRS is "none" or the rows are per horizon, since
a worker can only read the common-rows cache. */
static Cluster open_machines(void) {
    ClusterOptions options = cluster_options_default();
    options.chunk = 1;
    const char *listed = getenv("CLUSTER_ADDRS");
    if ((GRID_REMOVES_BIAS && BIAS_EXPANSION_ROWS != LP_ROWS_COMMON)
        || (listed && strcmp(listed, "none") == 0))
        return cluster_open_addrs(options, NULL, 0);
    if (!listed || !*listed) return cluster_open_opts(options);
    char buffer[1024];
    snprintf(buffer, sizeof buffer, "%s", listed);
    const char *addrs[CLUSTER_MAX_PEERS];
    int n_addrs = 0;
    for (char *token = strtok(buffer, " "); token && n_addrs < CLUSTER_MAX_PEERS; token = strtok(NULL, " "))
        addrs[n_addrs++] = token;
    return cluster_open_addrs(options, addrs, n_addrs);
}

static double session_started;
static long session_finished = 0, session_remaining = 0;

static long count_remaining(int model, const unsigned char *done) {
    long remaining = 0;
    for (int sample = 0; sample < n_samples; sample++)
        for (int replicate = 0; replicate < n_benchmark_runs; replicate++)
            remaining += !done[done_index(model, sample, replicate)];
    return remaining;
}

/* The weighted grid's sigma_h and w_h of every entry of a model, to
   <stem>_entry_weights_<name>.csv beside the rows: the entry,
   its state (1 for the linear projection), variable, horizon and shock, both
   numbers. */
#if GRID_LOSS == GRID_LOSS_WEIGHTED_BIAS_CORRECTED
static void write_entry_weights(int model, int dim, const double *sigma, const double *weight) {
    char path[640];
    snprintf(path, sizeof path, "%s_entry_weights_%s.csv", output_stem, bias_expansion_model_name[model]);
    FILE *f = fopen(path, "w");
    assert(f && "bias_corrected_true_configuration_recovery: cannot write the entry weights");
    fprintf(f, "entry,state,variable,horizon,shock,sigma,weight\n");
    for (int e = 0; e < dim; e++) {
        int within = e % LP_SYSTEM_RESPONSE_DIM, variable_horizon = within / LP_SYSTEM_K;
        fprintf(f, "%d,%d,%d,%d,%d,%.17g,%.17g\n", e, e / LP_SYSTEM_RESPONSE_DIM + 1,
                variable_horizon / (LP_SYSTEM_HOR + 1), variable_horizon % (LP_SYSTEM_HOR + 1), within % LP_SYSTEM_K,
                sigma[e], weight[e]);
    }
    fclose(f);
}
#endif

static void recover_model(Cluster *machines, int model, const unsigned char *done, FILE *progress) {
    long remaining = count_remaining(model, done);
    fprintf(stderr, "%s: %ld benchmarks to do\n", bias_expansion_model_label(model), remaining);
    if (!remaining) return;
    ResponseCache cache = bias_expansion_response_cache(model, samples, n_samples, n_replicates);
    const int dim = cache.dim;

#if GRID_REMOVES_BIAS
    BiasExpansionFile simulation_bias = bias_expansion_open(BIAS_EXPANSION_SIMULATION_BIAS, model, n_samples,
                                                            REFERENCE_RUNS, dim, sizeof(double), 0);
    assert(simulation_bias.mapping && "bias_corrected_true_configuration_recovery: no simulation bias");
    const double *shift = (const double *)simulation_bias.data;
    for (size_t i = 0; i < (size_t)n_samples * dim; i++)
        assert(!MISNAN(shift[i]) && "bias_corrected_true_configuration_recovery: a configuration has no bias");
#else
    double *no_shift = calloc((size_t)n_samples * dim, sizeof(double));
    assert(no_shift);
    const double *shift = no_shift;
#endif
#if !GRID_REMOVES_BIAS
#elif defined(PARTIAL_BENCHMARK_BIAS)
    BiasExpansionFile benchmark_bias = bias_expansion_open_unfinished(BIAS_EXPANSION_BENCHMARK_BIAS, model, n_samples,
                                                                      n_benchmark_runs, dim, sizeof(float));
    BiasExpansionFile settings = bias_expansion_open_unfinished(BIAS_EXPANSION_BOOTSTRAP_SETTINGS, 0, n_samples,
                                                                n_benchmark_runs, BIAS_N_MODELS * 4,
                                                                sizeof(int));
#else
    BiasExpansionFile benchmark_bias = bias_expansion_open(BIAS_EXPANSION_BENCHMARK_BIAS, model, n_samples,
                                                           n_benchmark_runs, dim, sizeof(float), 0);
    BiasExpansionFile settings = bias_expansion_open(BIAS_EXPANSION_BOOTSTRAP_SETTINGS, 0, n_samples, n_benchmark_runs,
                                                     BIAS_N_MODELS * 4, sizeof(int), 0);
#endif
#if GRID_REMOVES_BIAS
    assert(benchmark_bias.mapping && settings.mapping
           && "bias_corrected_true_configuration_recovery: no benchmark bias; run mc-lp_benchmark_bias");
#endif

    unsigned char *usable = malloc((size_t)n_replicates);
    assert(usable);
    int n_usable = 0;
    for (int replicate = 0; replicate < n_replicates; replicate++) {
        usable[replicate] = 1;
        for (int sample = 0; sample < n_samples && usable[replicate]; sample++)
            if (MISNAN(response_slot(&cache, sample, replicate)[0])) usable[replicate] = 0;
        n_usable += usable[replicate];
    }
    int *mean_runs = malloc((size_t)(GRID_REFERENCE_RUNS > 0 ? GRID_REFERENCE_RUNS : 1) * sizeof(int));
    int *loss_runs = malloc((size_t)n_benchmark_runs * sizeof(int));
    assert(mean_runs && loss_runs);
    int n_mean = 0, n_loss = 0;
    for (int replicate = 0; replicate < n_replicates; replicate++) {
        if (!usable[replicate]) continue;
        if (replicate >= n_benchmark_runs) mean_runs[n_mean++] = replicate;
        else loss_runs[n_loss++] = replicate;
    }
    fprintf(stderr, "%s: %ld cells missing, %d of %d runs usable, %d mean runs, %d loss runs\n",
            bias_expansion_model_label(model), cache.n_missing, n_usable, n_replicates, n_mean, n_loss);
    double *loss_run_deviation = malloc((size_t)n_samples * n_loss * sizeof(double));
    double *entry_weight = calloc((size_t)dim, sizeof(double));
    assert(loss_run_deviation && entry_weight);
#if GRID_LOSS == GRID_LOSS_NAIVE
    /* The plain squared error: no variance term. */
    for (size_t i = 0; i < (size_t)n_samples * n_loss; i++) loss_run_deviation[i] = 0;
#elif GRID_LOSS == GRID_LOSS_WEIGHTED_BIAS_CORRECTED
    double *entry_sigma = malloc((size_t)dim * sizeof(double));
    assert(entry_sigma);
    weighted_loss_entry_weights(&cache, mean_runs, n_mean, entry_sigma, entry_weight, omp_get_num_procs());
#ifdef UNIFORM_ENTRY_WEIGHTS
    for (int h = 0; h < dim; h++) entry_weight[h] = 1.0 / dim;
#endif
    write_entry_weights(model, dim, entry_sigma, entry_weight);
    free(entry_sigma);
    weighted_loss_deviations(&cache, mean_runs, n_mean, loss_runs, n_loss, entry_weight, loss_run_deviation,
                             omp_get_num_procs());
#else
    own_deviation_loss_held_out_mean_deviations(&cache, mean_runs, n_mean, loss_runs, n_loss, loss_run_deviation,
                                                omp_get_num_procs());
#endif

    Mat shared = mat_new(n_samples + SHARED_EXTRA_ROWS, dim + n_loss > SHARED_LOSS_RUNS_COLUMN + n_loss
                                                            ? dim + n_loss : SHARED_LOSS_RUNS_COLUMN + n_loss);
    assert(shared.c >= n_samples && shared.c >= dim);
    for (int i = 0; i < shared.r * shared.c; i++) shared.d[i] = 0;
    for (int h = 0; h < dim; h++) AT(shared, n_samples + 2, h) = entry_weight[h];
    free(entry_weight);
    for (int i = 0; i < n_samples; i++) {
        for (int h = 0; h < dim; h++) AT(shared, i, h) = shift[(size_t)i * dim + h];
        for (int p = 0; p < n_loss; p++) AT(shared, i, dim + p) = loss_run_deviation[(size_t)i * n_loss + p];
        AT(shared, n_samples + 1, i) = samples[i].index;
    }
    AT(shared, n_samples, SHARED_MODEL) = model;
    AT(shared, n_samples, SHARED_REPLICATES) = n_replicates;
    AT(shared, n_samples, SHARED_LOSS) = n_loss;
    AT(shared, n_samples, SHARED_DIM) = dim;
    for (int p = 0; p < n_loss; p++) AT(shared, n_samples, SHARED_LOSS_RUNS_COLUMN + p) = loss_runs[p];

    /* This machine's tasks read the cache already mapped here. */
    release_slots(&machine_state);
    if (machine_state.cache_owned) response_cache_free(&machine_state.cache);
    machine_state.cache = cache;
    machine_state.cache_owned = 0;
    machine_state.model = model;

    const int last_sample = n_samples < BENCHMARK_LIMIT ? n_samples : BENCHMARK_LIMIT;
    const int n_blocks = (last_sample + SAMPLES_PER_TASK - 1) / SAMPLES_PER_TASK;
    const int stride = output_stride(n_samples);
    const int input_rows = INPUT_BLOCK_ROW + SAMPLES_PER_TASK * (1 + dim);
    const int last_run = n_benchmark_runs < RUN_LIMIT ? n_benchmark_runs : RUN_LIMIT;
    int *task_run = malloc((size_t)RUNS_PER_MAP * n_blocks * sizeof(int));
    int *task_first = malloc((size_t)RUNS_PER_MAP * n_blocks * sizeof(int));
    unsigned char *tested = malloc((size_t)RUNS_PER_MAP * n_samples);
    assert(task_run && task_first && tested);

    for (int first_run = 0; first_run < last_run; first_run += RUNS_PER_MAP) {
        const int runs_here = last_run - first_run < RUNS_PER_MAP ? last_run - first_run : RUNS_PER_MAP;
        memset(tested, 0, (size_t)RUNS_PER_MAP * n_samples);
        int n_tasks = 0;
        for (int r = 0; r < runs_here; r++) {
            const int replicate = first_run + r;
            for (int sample = 0; sample < last_sample; sample++) {
                if (done[done_index(model, sample, replicate)]) continue;
                if (MISNAN(response_slot(&cache, sample, replicate)[0])) {
                    fprintf(stderr, "%s %s run %d skipped, its own response is missing\n",
                            bias_expansion_model_label(model), samples[sample].name, replicate);
                    continue;
                }
#if GRID_REMOVES_BIAS
                const int *setting = (const int *)settings.data
                                   + ((size_t)sample * n_benchmark_runs + replicate) * BIAS_N_MODELS * 4;
                if (setting[model * 4 + 1] == 0) continue;
#endif
                tested[(size_t)r * n_samples + sample] = 1;
            }
            for (int block = 0; block < n_blocks; block++) {
                int any = 0;
                for (int s = block * SAMPLES_PER_TASK; s < last_sample && s < (block + 1) * SAMPLES_PER_TASK; s++)
                    any |= tested[(size_t)r * n_samples + s];
                if (!any) continue;
                task_run[n_tasks] = replicate;
                task_first[n_tasks++] = block * SAMPLES_PER_TASK;
            }
        }
        if (!n_tasks) continue;

        Mat inputs = mat_new(input_rows, n_tasks);
        for (size_t i = 0; i < (size_t)inputs.r * inputs.c; i++) inputs.d[i] = 0;
        for (int t = 0; t < n_tasks; t++) {
            const int replicate = task_run[t], r = replicate - first_run;
            const int count = last_sample - task_first[t] < SAMPLES_PER_TASK ? last_sample - task_first[t]
                                                                             : SAMPLES_PER_TASK;
            AT(inputs, INPUT_RUN_ROW, t) = replicate;
            AT(inputs, INPUT_FIRST_ROW, t) = task_first[t];
            AT(inputs, INPUT_COUNT_ROW, t) = count;
            for (int offset = 0; offset < count; offset++) {
                const int sample = task_first[t] + offset;
                if (!tested[(size_t)r * n_samples + sample]) continue;
                const int row = INPUT_BLOCK_ROW + offset * (1 + dim);
                const float *own = response_slot(&cache, sample, replicate);
                AT(inputs, row, t) = 1;
#if GRID_REMOVES_BIAS
                const float *own_bias = (const float *)benchmark_bias.data
                                      + ((size_t)sample * n_benchmark_runs + replicate) * dim;
                for (int h = 0; h < dim; h++) AT(inputs, row + 1 + h, t) = (double)own[h] - (double)own_bias[h];
#else
                for (int h = 0; h < dim; h++) AT(inputs, row + 1 + h, t) = (double)own[h];
#endif
            }
        }

        Mat results = cluster_map(machines, inputs, shared, SAMPLES_PER_TASK * stride);
        mat_free(inputs);

        long written = 0;
        for (int t = 0; t < n_tasks; t++) {
            const int replicate = task_run[t], r = replicate - first_run;
            int n_kept = 0;
            for (int p = 0; p < n_loss; p++) n_kept += loss_runs[p] != replicate;
            const int dropped = n_benchmark_runs - 1 - n_kept;
            for (int offset = 0; offset < SAMPLES_PER_TASK && task_first[t] + offset < last_sample; offset++) {
                const int sample = task_first[t] + offset;
                if (!tested[(size_t)r * n_samples + sample]) continue;
                const int base = offset * stride;
                fprintf(progress, "%s,%d,%d,%d,%d,%.6f,%d,%d,%.6f,%d,%d,", bias_expansion_model_label(model),
                        samples[sample].index, replicate, (int)AT(results, base + OUT_IN_SET, t),
                        (int)AT(results, base + OUT_RANK, t), AT(results, base + OUT_PVALUE, t),
                        (int)AT(results, base + OUT_SET_SIZE, t), (int)AT(results, base + OUT_CONVERGED, t),
                        AT(results, base + OUT_FINAL_PVALUE, t), dropped,
                        samples[(int)AT(results, base + OUT_LOWEST, t)].index);
                int at = 0;
                for (int w = 0; w < member_words(n_samples); w++) {
                    uint32_t bits = (uint32_t)AT(results, base + OUT_MEMBERS + w, t);
                    for (int b = 0; b < 32; b++)
                        if (bits & ((uint32_t)1 << b)) fprintf(progress, at++ ? " %d" : "%d", samples[w * 32 + b].index);
                }
                fprintf(progress, "\n");
                written++;
            }
        }
        mat_free(results);
        fflush(progress);
        session_finished += written;
        double elapsed = omp_get_wtime() - session_started;
        fprintf(stderr, "%s runs %d to %d: %ld done this session, %.4f s each, %.1f h left in all\n",
                bias_expansion_model_label(model), first_run, first_run + runs_here - 1, session_finished,
                elapsed / session_finished, elapsed / session_finished * (session_remaining - session_finished) / 3600);
    }

    release_slots(&machine_state);
    machine_state.model = -1;
    free(task_run);
    free(task_first);
    free(tested);
    mat_free(shared);
    free(usable);
    free(mean_runs);
    free(loss_runs);
    free(loss_run_deviation);
#if GRID_REMOVES_BIAS
    bias_expansion_close(&simulation_bias);
    bias_expansion_close(&benchmark_bias);
    bias_expansion_close(&settings);
#else
    free(no_shift);
#endif
    response_cache_free(&cache);
}

static void restore_progress(void) {
    FILE *f = fopen(result_path, "rb");
    assert(f);
    fseek(f, 0, SEEK_END);
    long length = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *compressed = malloc((size_t)length);
    assert(compressed);
    size_t n_read = fread(compressed, 1, (size_t)length, f);
    assert(n_read == (size_t)length);
    (void)n_read;
    fclose(f);
    size_t text_length;
    unsigned char *text = gzip_inflate(compressed, (size_t)length, &text_length);
    FILE *out = fopen(progress_path, "wb");
    assert(out);
    size_t n_written = fwrite(text, 1, text_length, out);
    assert(n_written == text_length);
    (void)n_written;
    fclose(out);
    free(text);
    free(compressed);
}

static void write_result(void) {
    FILE *f = fopen(progress_path, "rb");
    assert(f);
    fseek(f, 0, SEEK_END);
    long length = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *text = malloc((size_t)length);
    assert(text);
    size_t n_read = fread(text, 1, (size_t)length, f);
    assert(n_read == (size_t)length);
    (void)n_read;
    fclose(f);
    size_t compressed_length;
    unsigned char *compressed = gzip_deflate_level(text, (size_t)length, 9, &compressed_length);
    FILE *out = fopen(result_path, "wb");
    assert(out);
    size_t n_written = fwrite(compressed, 1, compressed_length, out);
    assert(n_written == compressed_length);
    (void)n_written;
    fclose(out);
    remove(progress_path);
    fprintf(stderr, "wrote %s, %zu bytes from %ld\n", result_path, compressed_length, length);
    free(compressed);
    free(text);
}

int main(int argc, char **argv) {
    openblas_set_num_threads(1);
    omp_set_max_active_levels(1);
    cluster_init(argc, argv, grid_range, NULL);

    char *stem = output_stem;
#ifdef GRID_OUTPUT_STEM_IN_BIAS_DIR
    snprintf(stem, sizeof output_stem, "%s/%s", BIAS_EXPANSION_DIR, GRID_OUTPUT_STEM_IN_BIAS_DIR);
#else
    snprintf(stem, sizeof output_stem, "%s", GRID_OUTPUT_STEM);
#endif
    snprintf(progress_path, sizeof progress_path, "%s_progress.csv", stem);
    snprintf(result_path, sizeof result_path, "%s.csv.gz", stem);
    int n_listed = 0;
    samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    n_samples = n_listed;
    n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    n_benchmark_runs = n_replicates - GRID_REFERENCE_RUNS;

    struct stat st;
    progress_file_drop_torn_tail(progress_path);
    int progress_exists = stat(progress_path, &st) == 0;
    int restored = stat(result_path, &st) == 0 && !progress_exists;
    if (restored) restore_progress();
    long n_done;
    unsigned char *done = read_done(&n_done);
    fprintf(stderr, "%d hardware threads here, %ld benchmarks already in %s\n", omp_get_num_procs(), n_done,
            progress_path);
    if (restored && n_done == (long)BIAS_N_MODELS * n_samples * n_benchmark_runs) {
        remove(progress_path);
        fprintf(stderr, "%s holds every benchmark, nothing to do\n", result_path);
        free(done);
        lp_free_samples(samples, n_listed);
        return 0;
    }
    bias_expansion_make_dirs();
    mkdir("out/montecarlo", 0755);
    FILE *progress = fopen(progress_path, "a");
    assert(progress);
    if (!progress_exists && !restored) {
        fputs(HEADER, progress);
        fflush(progress);
    }
    Cluster machines = open_machines();
    fprintf(stderr, "%d machines\n", cluster_size(&machines));
    for (int model = 0; model < BIAS_N_MODELS; model++) session_remaining += count_remaining(model, done);
    session_started = omp_get_wtime();
    for (int model = 0; model < BIAS_N_MODELS; model++) recover_model(&machines, model, done, progress);
    cluster_close(&machines);
    fclose(progress);
    free(done);

    done = read_done(&n_done);
    if (n_done == (long)BIAS_N_MODELS * n_samples * n_benchmark_runs && n_samples == n_listed) write_result();
    else fprintf(stderr, "%ld of %ld benchmarks done; the rows stay in %s\n", n_done,
                 (long)BIAS_N_MODELS * n_samples * n_benchmark_runs, progress_path);
    free(done);
    lp_free_samples(samples, n_listed);
    return 0;
}
