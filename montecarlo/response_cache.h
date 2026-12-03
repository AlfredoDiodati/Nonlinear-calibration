#ifndef MONTECARLO_RESPONSE_CACHE_H
#define MONTECARLO_RESPONSE_CACHE_H

/*
Every simulated run's impulse responses under one auxiliary model, held in
memory as float32 so a loss matrix against any benchmark is one pass over it.
Read by montecarlo/bias_corrected_true_configuration_recovery.c through
montecarlo/recovery_loss.h, and by the discarded naive-loss programs under
old/naive_mae_loss/montecarlo/.

Seventeen models, all local projections. The first four: the three local
projections (linear, state 1, state 2, 400 entries per run, read from
out/simulation/abm_system_fit_lp/), and lp_nl, the state-dependent local
projection with its two states in one vector, state 1's 400 entries followed by
state 2's. Their state weight is lpirfs', the two-sided HP cycle at lambda
1600. The next nine are state 1, state 2 and both states under each of the
three other weights of applications/lp_system.h: the causal HP cycle at lambda
1600, the two-sided cycle at the estimated lambda, and the causal cycle at the
estimated lambda, read from the tree of fits carrying that weight's suffix,
out/simulation/abm_system_fit_lp_causal_hp_estimated_lambda/ for the last
and out/old/montecarlo_other_state_weights/abm_system_fit_lp_causal_hp/ and
..._estimated_lambda/ for the first two, whose experiment is discarded. The
linear projection does not depend on the weight, so it has no model under the
other three. A run with no usable response, under a both-states model a run
missing either state, is marked by a NaN in its first entry.

The last four are local projections fitted with inflation and the interest
rate in first differences (applications/lp_system.h,
lp_system_from_stored_differenced): the linear one, read from
out/old/montecarlo_differenced_lp/abm_system_fit_lp_differenced/, and
state 1, state 2 and both states under the causal HP cycle at the estimated
lambda, read from
out/old/montecarlo_differenced_lp/abm_system_fit_lp_differenced_causal_hp_estimated_lambda/.
The programs of old/montecarlo_differenced_lp/ run and report them. Those fits
and caches were deleted on 2026-11-28; the grids' results stand without them.

The caches of the models whose experiments are discarded are kept under the
out/old/ folder of each (response_cache_model_dir).

float32 for storage and double for the arithmetic, so the only precision lost
is in the stored responses themselves: 1.6 GB for each local projection, 3.2 GB
for lp_nl. The cache is a file mapped into memory rather than read into it, so
the kernel can drop pages it needs elsewhere and read them back, instead of the
machine running out of memory with a cache larger than the memory left.
*/

#include "simulation/abm_system_lp.h"
#include <math.h>
#include <omp.h>
#include <sys/mman.h>

#define RESPONSE_CACHE_DIR_DEFAULT "out/montecarlo/sweep_grid_response_cache"

/* A cache file's header records the model's value, so the values are fixed:
   new models go at the end, and 0 and 14 belong to no model. */
enum {
    MODEL_LP_LIN = 1, MODEL_LP_S1, MODEL_LP_S2, MODEL_LP_NL,
    MODEL_LP_S1_CAUSAL_HP, MODEL_LP_S2_CAUSAL_HP, MODEL_LP_NL_CAUSAL_HP,
    MODEL_LP_S1_ESTIMATED_LAMBDA, MODEL_LP_S2_ESTIMATED_LAMBDA, MODEL_LP_NL_ESTIMATED_LAMBDA,
    MODEL_LP_S1_CAUSAL_HP_ESTIMATED_LAMBDA, MODEL_LP_S2_CAUSAL_HP_ESTIMATED_LAMBDA,
    MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA,
    MODEL_LP_LIN_DIFFERENCED = 15, MODEL_LP_S1_DIFFERENCED_CAUSAL_HP_ESTIMATED_LAMBDA,
    MODEL_LP_S2_DIFFERENCED_CAUSAL_HP_ESTIMATED_LAMBDA, MODEL_LP_NL_DIFFERENCED_CAUSAL_HP_ESTIMATED_LAMBDA,
    N_MODELS
};

/* A local-projection label is the response's name followed by the suffix of
   its tree of fits: _differenced for the fits on the series with inflation and
   the interest rate in first differences (lp_system_data_suffix), then the
   state weight's (lp_system_state_weight_suffix). The values with no model
   have no label. */
static const char *const model_label[N_MODELS] = {
    [MODEL_LP_LIN] = "lp_lin", "lp_s1", "lp_s2", "lp_nl",
    "lp_s1_causal_hp", "lp_s2_causal_hp", "lp_nl_causal_hp",
    "lp_s1_estimated_lambda", "lp_s2_estimated_lambda", "lp_nl_estimated_lambda",
    "lp_s1_causal_hp_estimated_lambda", "lp_s2_causal_hp_estimated_lambda", "lp_nl_causal_hp_estimated_lambda",
    [MODEL_LP_LIN_DIFFERENCED] = "lp_lin_differenced", "lp_s1_differenced_causal_hp_estimated_lambda",
    "lp_s2_differenced_causal_hp_estimated_lambda", "lp_nl_differenced_causal_hp_estimated_lambda",
};

/* Whether a model's local projections were fitted with inflation and the
   interest rate in first differences (applications/lp_system.h,
   lp_system_from_stored_differenced): the linear projection, and state 1,
   state 2 and both states under the causal HP cycle at the estimated lambda. */
static inline int model_is_differenced(int model) {
    return model >= MODEL_LP_LIN_DIFFERENCED && model <= MODEL_LP_NL_DIFFERENCED_CAUSAL_HP_ESTIMATED_LAMBDA;
}

static inline int model_is_lp(int model) {
    return (model >= MODEL_LP_LIN && model <= MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA) || model_is_differenced(model);
}

/* Longer than any model label, for the buffers that parse one back from a
   csv. */
#define MODEL_LABEL_CAPACITY 64

/* Which response of a local-projection model: the linear one, state 1, state 2
   or both states stacked. */
enum { LP_PART_LIN, LP_PART_S1, LP_PART_S2, LP_PART_NL };

static inline int lp_model_part(int model) {
    assert(model_is_lp(model));
    if (model_is_differenced(model)) return LP_PART_LIN + (model - MODEL_LP_LIN_DIFFERENCED);
    if (model <= MODEL_LP_NL) return LP_PART_LIN + (model - MODEL_LP_LIN);
    return LP_PART_S1 + (model - MODEL_LP_S1_CAUSAL_HP) % 3;
}

/* Whether a model is state 1 or state 2 of a state-dependent projection on its
   own. Its cache is what the both-states model of its weight is stacked from.
   The programs of old/montecarlo_single_states/ run and report these. */
static inline int model_is_single_state(int model) {
    if (!model_is_lp(model) || model_is_differenced(model)) return 0;
    int part = lp_model_part(model);
    return part == LP_PART_S1 || part == LP_PART_S2;
}

/* Whether a model is both states in one vector under a state weight other than
   the causal HP cycle at the estimated lambda. The programs of
   old/montecarlo_other_state_weights/ run and report these. */
static inline int model_is_other_state_weight(int model) {
    return model == MODEL_LP_NL || model == MODEL_LP_NL_CAUSAL_HP || model == MODEL_LP_NL_ESTIMATED_LAMBDA;
}

/* The models the programs of montecarlo/ run and report: the linear
   projection and both states in one vector under the causal HP cycle at the
   estimated lambda. */
static inline int model_in_main_grid(int model) {
    return model == MODEL_LP_LIN || model == MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA;
}

/* The models the grids of old/montecarlo_differenced_lp/ run: the linear
   projection and both states under the causal HP cycle at the estimated lambda,
   fitted on the differenced series. */
static inline int model_in_differenced_lp_grids(int model) {
    if (!model_is_differenced(model)) return 0;
    int part = lp_model_part(model);
    return part == LP_PART_LIN || part == LP_PART_NL;
}

/* The state weight a local-projection model was fitted under. The linear
   projection on the differenced series is stored in the tree of lpirfs'
   weight, as the undifferenced one is. */
static inline LpSystemStateWeight lp_model_state_weight(int model) {
    assert(model_is_lp(model));
    if (model == MODEL_LP_LIN_DIFFERENCED) return lp_system_state_weight(0, 0);
    if (model_is_differenced(model)) return lp_system_state_weight(1, 1);
    /* simulation/abm_system_fit_lp.c stores the linear projection beside the
       state-dependent one, under the causal HP cycle at the estimated lambda. */
    if (model == MODEL_LP_LIN) return lp_system_state_weight(1, 1);
    if (model <= MODEL_LP_NL) return lp_system_state_weight(0, 0);
    int weight = (model - MODEL_LP_S1_CAUSAL_HP) / 3;
    return lp_system_state_weight(weight != 1, weight != 0);
}

/* The model with the same state weight and the given part, so a both-states
   model finds its two state models. */
static inline int lp_model_with_part(int model, int part) {
    assert(model_is_lp(model));
    if (model_is_differenced(model)) {
        assert(part != LP_PART_LIN && "response_cache: the differenced linear projection is not a state's model");
        return MODEL_LP_LIN_DIFFERENCED + (part - LP_PART_LIN);
    }
    if (model <= MODEL_LP_NL) return MODEL_LP_LIN + (part - LP_PART_LIN);
    assert(part != LP_PART_LIN && "response_cache: the linear projection has no model under another weight");
    return model - (lp_model_part(model) - part);
}

/* Where a local-projection model's fits are: lp_fit_dir, the tree of lpirfs'
   weight on the undifferenced series, followed by the model's data suffix and
   weight suffix, under the out/old/ folder of its experiment when that one is
   discarded (applications/lp_system.h, lp_system_fit_path). */
static inline void lp_model_fit_dir(int model, const char *lp_fit_dir, char *out, size_t capacity) {
    /* The linear projection and the three models of the causal HP cycle at the
       estimated lambda are in lp_fit_dir itself, the one tree
       simulation/abm_system_fit_lp.c writes. */
    if (model == MODEL_LP_LIN || (model >= MODEL_LP_S1_CAUSAL_HP_ESTIMATED_LAMBDA && model <= MODEL_LP_NL_CAUSAL_HP_ESTIMATED_LAMBDA)) {
        snprintf(out, capacity, "%s", lp_fit_dir);
        return;
    }
    lp_system_fit_path(lp_fit_dir, lp_model_state_weight(model), model_is_differenced(model), out, capacity);
}

/* The directory a model's response cache is kept in. Under the default
   directory, the caches of the discarded models are under the out/old/ folder
   of the experiment that ran them, each in its own sweep_grid_response_cache/:
   state 1 and state 2 on their own under every weight
   (old/montecarlo_single_states/), both states under the causal cycle at
   lambda 1600, the two-sided cycle at the estimated lambda and lpirfs' weight
   (old/montecarlo_other_state_weights/) and the four differenced models
   (old/montecarlo_differenced_lp/). Any other directory holds every model. */
static inline const char *response_cache_model_dir(int model, const char *dir) {
    if (strcmp(dir, RESPONSE_CACHE_DIR_DEFAULT) != 0) return dir;
    if (model_is_differenced(model)) return "out/old/montecarlo_differenced_lp/sweep_grid_response_cache";
    /* The two states the both-states model of the main grid is stacked from
       stay beside it. */
    if (model == MODEL_LP_S1_CAUSAL_HP_ESTIMATED_LAMBDA || model == MODEL_LP_S2_CAUSAL_HP_ESTIMATED_LAMBDA) return dir;
    if (model_is_single_state(model)) return "out/old/montecarlo_single_states/sweep_grid_response_cache";
    if (model_is_other_state_weight(model)) return "out/old/montecarlo_other_state_weights/sweep_grid_response_cache";
    return dir;
}

/* The file of a model's response cache, <directory>/<label>.f32. */
static inline void response_cache_path(int model, const char *dir, char *out, size_t capacity) {
    snprintf(out, capacity, "%s/%s.f32", response_cache_model_dir(model, dir), model_label[model]);
}

/* A local-projection model's label without its "lp_" prefix, as the
   local-projection programs name their files: lin, s1, s2, nl, s1_causal_hp
   and so on. */
static inline const char *lp_model_name(int model) {
    assert(model_is_lp(model));
    return model_label[model] + 3;
}

typedef struct {
    int model, n_samples, n_replicates, dim;
    float *data;
    long n_missing;
    void *mapping;
    size_t mapping_length;
} ResponseCache;

static inline int response_dim(int model) {
    return lp_model_part(model) == LP_PART_NL ? 2 * LP_RESPONSE_DIM : LP_RESPONSE_DIM;
}

/* One replicate's response under a local-projection model, response_dim(model)
   entries written to out, from a configuration loaded under the model's state
   weight. Returns 0 when the response, or under a both-states model either
   state's response, is missing or not finite. */
static inline int lp_model_response(const LpConfiguration *c, int replicate, int model, mreal *out) {
    static const int first_loss[] = { LP_LOSS_LIN, LP_LOSS_S1, LP_LOSS_S2, LP_LOSS_S1 };
    int part = lp_model_part(model);
    int first = first_loss[part];
    int last = part == LP_PART_NL ? LP_LOSS_S2 : first;
    for (int loss = first; loss <= last; loss++) {
        if (!lp_configuration_ok(c, replicate, loss)) return 0;
        memcpy(out + (size_t)(loss - first) * LP_RESPONSE_DIM, lp_response(c->row[replicate], loss),
               LP_RESPONSE_DIM * sizeof(mreal));
    }
    return 1;
}

static inline float *response_slot(const ResponseCache *cache, int sample, int replicate) {
    return cache->data + ((size_t)sample * cache->n_replicates + replicate) * cache->dim;
}

/* Every run's response vector under one model, samples in the order given,
   written into cache->data, which holds n_samples x n_replicates x dim floats.
   Counts the runs with no usable response into cache->n_missing. */
static inline void _response_cache_fill(ResponseCache *cache, const LpSample *samples, const char *lp_fit_dir,
                                        const char *input_dir) {
    const int model = cache->model, n_samples = cache->n_samples, n_replicates = cache->n_replicates;
    size_t cells = (size_t)n_samples * n_replicates;
    for (size_t cell = 0; cell < cells; cell++) cache->data[cell * cache->dim] = (float)NAN;

    long n_missing = 0;
    #pragma omp parallel reduction(+:n_missing)
    {
        mreal *response = malloc((size_t)cache->dim * sizeof(mreal));
        assert(response && "response_cache: out of memory");

        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < n_samples; sample++) {
            char fit_dir[600];
            lp_model_fit_dir(model, lp_fit_dir, fit_dir, sizeof fit_dir);
            LpConfiguration c = lp_configuration_load_transformed(fit_dir, input_dir, samples[sample].name,
                                                                  n_replicates, lp_model_state_weight(model),
                                                                  model_is_differenced(model));
            for (int replicate = 0; replicate < n_replicates; replicate++) {
                if (!lp_model_response(&c, replicate, model, response)) continue;
                float *slot = response_slot(cache, sample, replicate);
                for (int i = 0; i < cache->dim; i++) slot[i] = (float)response[i];
            }
            lp_configuration_free(&c);

            for (int replicate = 0; replicate < n_replicates; replicate++)
                if (MISNAN(response_slot(cache, sample, replicate)[0])) n_missing++;
            if (sample % 100 == 0)
                fprintf(stderr, "  %s cache: configuration %d of %d\n", model_label[model], sample, n_samples);
        }

        free(response);
    }
    cache->n_missing = n_missing;
}

/* The file mapped whole, or NULL when it cannot be opened or mapped. */
static inline void *_response_cache_map(const char *path, size_t length, int writable) {
    FILE *f = fopen(path, writable ? "r+b" : "rb");
    if (!f) return NULL;
    void *mapping = mmap(NULL, length, writable ? PROT_READ | PROT_WRITE : PROT_READ, MAP_SHARED, fileno(f), 0);
    fclose(f);
    return mapping == MAP_FAILED ? NULL : mapping;
}

static inline void response_cache_free(ResponseCache *cache) {
    munmap(cache->mapping, cache->mapping_length);
    cache->mapping = NULL;
    cache->data = NULL;
}

/* A both-states model's cache from the two state caches of the same weight,
   each opened or built as any other, so the archives are not read a second
   time for the same responses. A run missing either state is missing. */
static inline ResponseCache response_cache_load_or_build(int model, const LpSample *samples, int n_samples,
                                                         int n_replicates, const char *lp_fit_dir,
                                                         const char *input_dir, const char *dir);

static inline void _response_cache_stack_states(ResponseCache *cache, const LpSample *samples,
                                                const char *lp_fit_dir, const char *input_dir, const char *dir) {
    ResponseCache state[2];
    for (int k = 0; k < 2; k++)
        state[k] = response_cache_load_or_build(lp_model_with_part(cache->model, LP_PART_S1 + k), samples,
                                                cache->n_samples, cache->n_replicates, lp_fit_dir, input_dir, dir);
    long n_missing = 0;
    for (int sample = 0; sample < cache->n_samples; sample++)
        for (int replicate = 0; replicate < cache->n_replicates; replicate++) {
            float *slot = response_slot(cache, sample, replicate);
            for (int k = 0; k < 2; k++)
                memcpy(slot + k * LP_RESPONSE_DIM, response_slot(&state[k], sample, replicate),
                       LP_RESPONSE_DIM * sizeof(float));
            if (MISNAN(slot[0]) || MISNAN(slot[LP_RESPONSE_DIM])) {
                slot[0] = (float)NAN;
                n_missing++;
            }
        }
    for (int k = 0; k < 2; k++) response_cache_free(&state[k]);
    cache->n_missing = n_missing;
}

/* Every run's response vector under one model, kept on disk in the file
   response_cache_path gives for dir and mapped into memory. The file starts with the model,
   configuration count, run count and entries per run as four ints, and is
   rebuilt when any of them or the file's length differs; a restarted run then
   maps it in seconds instead of rereading the fits and the dataset (about 20
   minutes for a local projection; a both-states model is
   put together from its two state caches instead). lp_fit_dir is the tree of
   lpirfs' weight; a model under another weight or on the differenced series
   reads the tree lp_model_fit_dir gives. A build goes to
   <model>.f32.partial, renamed once complete, so an interrupted build leaves no
   file that looks finished. Delete the file to force a rebuild after the fits
   or the dataset change. */
static inline ResponseCache response_cache_load_or_build(int model, const LpSample *samples, int n_samples,
                                                         int n_replicates, const char *lp_fit_dir,
                                                         const char *input_dir, const char *dir) {
    char path[640], partial[660];
    response_cache_path(model, dir, path, sizeof path);
    snprintf(partial, sizeof partial, "%s.partial", path);
    int expected[4] = { model, n_samples, n_replicates, response_dim(model) };
    size_t length = sizeof expected + (size_t)n_samples * n_replicates * expected[3] * sizeof(float);
    ResponseCache cache = { model, n_samples, n_replicates, expected[3], NULL, 0, NULL, length };

    struct stat st;
    if (stat(path, &st) == 0 && (size_t)st.st_size == length) {
        cache.mapping = _response_cache_map(path, length, 0);
        if (cache.mapping && memcmp(cache.mapping, expected, sizeof expected) == 0) {
            cache.data = (float *)((char *)cache.mapping + sizeof expected);
            for (int sample = 0; sample < n_samples; sample++)
                for (int replicate = 0; replicate < n_replicates; replicate++)
                    if (MISNAN(response_slot(&cache, sample, replicate)[0])) cache.n_missing++;
            fprintf(stderr, "  %s cache read from %s\n", model_label[model], path);
            return cache;
        }
        if (cache.mapping) munmap(cache.mapping, length);
    }

    mkdir(response_cache_model_dir(model, dir), 0755);
    FILE *f = fopen(partial, "wb");
    assert(f && "response_cache: cannot create the cache file");
    int sized = fseek(f, (long)length - 1, SEEK_SET) == 0 && fputc(0, f) == 0;
    sized = fclose(f) == 0 && sized;
    assert(sized && "response_cache: cannot size the cache file");
    (void)sized;
    cache.mapping = _response_cache_map(partial, length, 1);
    assert(cache.mapping && "response_cache: cannot map the cache file");
    cache.data = (float *)((char *)cache.mapping + sizeof expected);
    if (lp_model_part(model) == LP_PART_NL)
        _response_cache_stack_states(&cache, samples, lp_fit_dir, input_dir, dir);
    else _response_cache_fill(&cache, samples, lp_fit_dir, input_dir);
    memcpy(cache.mapping, expected, sizeof expected);
    int synced = msync(cache.mapping, length, MS_SYNC) == 0 && rename(partial, path) == 0;
    assert(synced && "response_cache: cannot write the cache file");
    (void)synced;
    return cache;
}

#endif /* MONTECARLO_RESPONSE_CACHE_H */
