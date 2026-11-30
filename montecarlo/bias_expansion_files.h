#ifndef MONTECARLO_BIAS_EXPANSION_FILES_H
#define MONTECARLO_BIAS_EXPANSION_FILES_H

/*
The settings and files of the bias-corrected Monte Carlo grid
(docs/MONTECARLO_VALIDATION.md, "Removing the finite-sample bias of the
responses"). The biases are et_al's lp/lp_bias.h; this header fixes the two
models, the rows of their regressions and where everything is kept.

Models: the linear projection and both states of the state-dependent
projection under the causal HP cycle at the lambda estimated on each run's own
switching series (applications/lp_system.h). The rows of every horizon's
regression, et_al's LpSpec.rows, are a build setting, BIAS_EXPANSION_ROWS:

  LP_ROWS_COMMON        every horizon on the last horizon's rows and one
                        bootstrap draw for all horizons (the default, the
                        first test)
  LP_ROWS_PER_HORIZON   every horizon on all its rows, a draw per horizon,
                        the estimator of the stored fits

Each setting has its own directory, out/montecarlo/bias_expansion/common_rows/
or .../per_horizon/, holding arrays behind a header of four ints, mapped into
memory as montecarlo/response_cache.h maps its caches:

  response_cache/<label>.f32   common rows only: every run's response vector,
                               float32, [configuration][run][entry], header
                               { 1000 + model, configurations, runs, entries };
                               a run without a response has a NaN first entry.
                               Per horizon the grids' own caches are these
                               responses (MODEL_LP_LIN and
                               MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA)
  simulation_bias_<name>.f64   each configuration's simulation bias of the
                               response vector, double, [configuration][entry],
                               header { 2000 + model, configurations,
                               reference runs, entries }
  benchmark_bias_<name>.f32    each benchmark run's own bias, float32,
                               [configuration][run][entry] over the benchmark
                               runs, header { 3000 + model, configurations,
                               benchmark runs, entries }
  benchmark_bootstrap_settings.i32
                               per benchmark run and model the block length,
                               the draws, the draws redrawn and whether the
                               stopping rule was met, int32,
                               [configuration][run][model][4], header
                               { 4000, configurations, benchmark runs, 8 }

<name> is lin or nl. A response vector is K x (hor + 1) x K in et_al's order,
entry (k (hor + 1) + h) K + j for variable k, horizon h and shock j; the
state-dependent vector is state 1's followed by state 2's. The reference runs
are the last REFERENCE_RUNS of every configuration, runs 900 to 999; the
benchmark runs and the rows of the confidence sets are runs 0 to 899, the split
of montecarlo/seri_held_out_mean_true_configuration_recovery.c.
*/

#include "applications/lp_system.h"
#include "montecarlo/response_cache.h"
#include <et_al./lp/lp_bias.h>

#ifndef BIAS_EXPANSION_ROWS
#define BIAS_EXPANSION_ROWS LP_ROWS_COMMON
#endif
#ifndef BIAS_EXPANSION_DIR
#define BIAS_EXPANSION_DIR (BIAS_EXPANSION_ROWS == LP_ROWS_COMMON ? "out/montecarlo/bias_expansion/common_rows" \
                                                                  : "out/montecarlo/bias_expansion/per_horizon")
#endif
#ifndef REFERENCE_RUNS
#define REFERENCE_RUNS 100
#endif

enum { BIAS_LIN, BIAS_NL, BIAS_N_MODELS };

static const char *const bias_expansion_model_name[BIAS_N_MODELS] = { "lin", "nl" };

/* The grids' response cache model of each model, per horizon. */
static const int bias_expansion_cache_model[BIAS_N_MODELS] = { MODEL_LP_LIN, MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA };

/* The label a model's rows carry in the grids' files: the grids' own label per
   horizon, that label followed by _common_rows on common rows. */
static inline const char *bias_expansion_model_label(int model) {
    static const char *const common[BIAS_N_MODELS] = { "lp_lin_common_rows",
                                                       "lp_nl_causal_hp_estimated_lambda_common_rows" };
    return BIAS_EXPANSION_ROWS == LP_ROWS_COMMON ? common[model] : model_label[bias_expansion_cache_model[model]];
}

/* Entries of a model's response vector: 400 linear, 800 state-dependent. */
static inline int bias_expansion_dim(int model) {
    return model == BIAS_LIN ? LP_SYSTEM_RESPONSE_DIM : 2 * LP_SYSTEM_RESPONSE_DIM;
}

/* The specification of one run: applications/lp_system.h's, at that run's
   lambda, on the rows of BIAS_EXPANSION_ROWS. */
static inline LpNlSpec bias_expansion_spec(double lambda) {
    LpNlSpec spec = lp_system_spec();
    spec.lambda = lambda;
    spec.lin.rows = BIAS_EXPANSION_ROWS;
    return spec;
}

/*
One stored run fitted: its fitted series y and switching series (caller
frees both), lambda by hp_estimate on the switching series, both models by
et_al's lp_lin_and_nl_causal at bias_expansion_spec(lambda). Returns 1 with
*fit, *spec, *y and *switching set and the fit to be freed with
lp_lin_nl_fit_free; 0 when the switching series is not finite or the fit has
no responses, with nothing left allocated.
*/
static inline int bias_expansion_fit(Mat stored, Mat *y, Mat *switching, LpNlSpec *spec, LpLinNlFit *fit) {
    lp_system_from_stored(stored, y, switching);
    int finite = 1;
    for (int t = 0; t < switching->r && finite; t++)
        finite = !MISNAN(AT(*switching, t, 0)) && !MISINF(AT(*switching, t, 0));
    if (finite) {
        *spec = bias_expansion_spec(hp_estimate(*switching, hp_estimate_default_options()).lambda);
        *fit = lp_lin_and_nl_causal(*y, *switching, *spec, (LpBands){0});
        if (fit->lin.d.d && fit->nl.d.d && fit->nl.fz.d) return 1;
        lp_lin_nl_fit_free(fit);
    }
    mat_free(*switching);
    mat_free(*y);
    return 0;
}

/* A model's responses from its fit, bias_expansion_dim(model) entries into
   out, state 1 before state 2. */
static inline void bias_expansion_fit_responses(int model, const LpLinNlFit *fit, double *out) {
    if (model == BIAS_LIN) {
        for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) out[i] = fit->lin.irf_lin_mean.d[i];
        return;
    }
    for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) {
        out[i] = fit->nl.irf_s1_mean.d[i];
        out[LP_SYSTEM_RESPONSE_DIM + i] = fit->nl.irf_s2_mean.d[i];
    }
}

enum { BIAS_EXPANSION_CACHE = 1000, BIAS_EXPANSION_SIMULATION_BIAS = 2000, BIAS_EXPANSION_BENCHMARK_BIAS = 3000,
       BIAS_EXPANSION_BOOTSTRAP_SETTINGS = 4000 };

static inline void bias_expansion_path(int kind, int model, char *out, size_t capacity) {
    if (kind == BIAS_EXPANSION_CACHE)
        snprintf(out, capacity, "%s/response_cache/%s.f32", BIAS_EXPANSION_DIR, bias_expansion_model_label(model));
    else if (kind == BIAS_EXPANSION_SIMULATION_BIAS)
        snprintf(out, capacity, "%s/simulation_bias_%s.f64", BIAS_EXPANSION_DIR, bias_expansion_model_name[model]);
    else if (kind == BIAS_EXPANSION_BENCHMARK_BIAS)
        snprintf(out, capacity, "%s/benchmark_bias_%s.f32", BIAS_EXPANSION_DIR, bias_expansion_model_name[model]);
    else
        snprintf(out, capacity, "%s/benchmark_bootstrap_settings.i32", BIAS_EXPANSION_DIR);
}

/* The setting's directory and its response_cache/, with their parents. */
static inline void bias_expansion_make_dirs(void) {
    char path[640];
    snprintf(path, sizeof path, "%s/response_cache", BIAS_EXPANSION_DIR);
    for (char *slash = strchr(path + 1, '/'); slash; slash = strchr(slash + 1, '/')) {
        *slash = 0;
        mkdir(path, 0755);
        *slash = '/';
    }
    mkdir(path, 0755);
}

/* One mapped array file. */
typedef struct {
    int header[4];
    void *mapping;
    size_t length;
    void *data;
} BiasExpansionFile;

static inline BiasExpansionFile _bias_expansion_shape(int kind, int model, int n_outer, int n_inner, int dim,
                                                      int element_size) {
    BiasExpansionFile file = { { kind + model, n_outer, n_inner, dim }, NULL, 0, NULL };
    size_t inner = kind == BIAS_EXPANSION_SIMULATION_BIAS ? 1 : (size_t)n_inner;
    file.length = sizeof file.header + (size_t)n_outer * inner * dim * element_size;
    return file;
}

/*
The file of kind and model with the given header, mapped. create 0: returns a
file with mapping NULL when the file is missing or its header or length
differs. create 1: a missing or mismatched file is created at its full length,
all zeros, header included, and mapped writable; bias_expansion_complete
writes the header once the contents are whole, so a file whose writer was
interrupted never reads as finished. element_size is 4 or 8.
*/
static inline BiasExpansionFile bias_expansion_open(int kind, int model, int n_outer, int n_inner, int dim,
                                                    int element_size, int create) {
    char path[640];
    bias_expansion_path(kind, model, path, sizeof path);
    BiasExpansionFile file = _bias_expansion_shape(kind, model, n_outer, n_inner, dim, element_size);
    struct stat st;
    int matches = 0;
    if (stat(path, &st) == 0 && (size_t)st.st_size == file.length) {
        file.mapping = _response_cache_map(path, file.length, create);
        matches = file.mapping && memcmp(file.mapping, file.header, sizeof file.header) == 0;
        if (!matches && file.mapping) munmap(file.mapping, file.length);
    }
    if (!matches) {
        file.mapping = NULL;
        if (!create) return file;
        bias_expansion_make_dirs();
        FILE *f = fopen(path, "wb");
        assert(f && "bias_expansion_files: cannot create a file");
        int written = fseek(f, (long)file.length - 1, SEEK_SET) == 0 && fputc(0, f) == 0;
        written = fclose(f) == 0 && written;
        assert(written && "bias_expansion_files: cannot size a file");
        (void)written;
        file.mapping = _response_cache_map(path, file.length, 1);
        assert(file.mapping && "bias_expansion_files: cannot map a file");
    }
    file.data = (char *)file.mapping + sizeof file.header;
    return file;
}

/* A file whose writer has not finished, header still zero, mapped read-only
   when its length is the expected one; mapping NULL otherwise. For a test
   build or a report that reads part of a long computation while it runs. */
static inline BiasExpansionFile bias_expansion_open_unfinished(int kind, int model, int n_outer, int n_inner, int dim,
                                                               int element_size) {
    char path[640];
    bias_expansion_path(kind, model, path, sizeof path);
    BiasExpansionFile file = _bias_expansion_shape(kind, model, n_outer, n_inner, dim, element_size);
    struct stat st;
    if (stat(path, &st) == 0 && (size_t)st.st_size == file.length) file.mapping = _response_cache_map(path, file.length, 0);
    if (file.mapping) file.data = (char *)file.mapping + sizeof file.header;
    return file;
}

static inline void bias_expansion_sync(BiasExpansionFile *file) {
    int synced = msync(file->mapping, file->length, MS_SYNC) == 0;
    assert(synced && "bias_expansion_files: cannot write a file back");
    (void)synced;
}

/* The header written into a file bias_expansion_open created, and the whole
   file written back. */
static inline void bias_expansion_complete(BiasExpansionFile *file) {
    memcpy(file->mapping, file->header, sizeof file->header);
    bias_expansion_sync(file);
}

static inline void bias_expansion_close(BiasExpansionFile *file) {
    if (file->mapping) munmap(file->mapping, file->length);
    file->mapping = file->data = NULL;
}

/*
A model's response vectors for the setting's rows, as montecarlo/response_cache.h's
ResponseCache, so that header's loss kernels read them: per horizon the
grids' own cache, on common rows the cache montecarlo/lp_common_rows_response_cache.c
writes, which must exist. samples and n_samples are every configuration, as
the grids list them.
*/
static inline ResponseCache bias_expansion_response_cache(int model, const LpSample *samples, int n_samples,
                                                          int n_replicates) {
    if (BIAS_EXPANSION_ROWS == LP_ROWS_PER_HORIZON)
        return response_cache_load_or_build(bias_expansion_cache_model[model], samples, n_samples, n_replicates,
                                            LP_FIT_DIR_DEFAULT, LP_INPUT_DIR_DEFAULT, RESPONSE_CACHE_DIR_DEFAULT);
    BiasExpansionFile file = bias_expansion_open(BIAS_EXPANSION_CACHE, model, n_samples, n_replicates,
                                                 bias_expansion_dim(model), sizeof(float), 0);
    assert(file.mapping && "bias_expansion_files: no common-rows response cache; run make mc-lp_common_rows_response_cache");
    ResponseCache cache = { -1, n_samples, n_replicates, bias_expansion_dim(model), (float *)file.data, 0, file.mapping,
                            file.length };
    for (int sample = 0; sample < n_samples; sample++)
        for (int replicate = 0; replicate < n_replicates; replicate++)
            if (MISNAN(response_slot(&cache, sample, replicate)[0])) cache.n_missing++;
    return cache;
}

#endif /* MONTECARLO_BIAS_EXPANSION_FILES_H */
