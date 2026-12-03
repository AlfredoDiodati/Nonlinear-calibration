/*
Runs the DSK stock-flow-consistent model over the parameter design in
out/simulation/abm_system_design.csv and writes, for every (configuration,
replication) pair, the five series the auxiliary model is fitted on:

    out/simulation/abm_system/cop_0001/batch_000.npz

That is the layout and the five series applications/abm_system_convert_rdata.c
produces from the older .Rdata dataset, so simulation/abm_system_fit_qvarma.c
reads either without knowing which wrote it and no extraction pass is needed
after this one. Both writers go through abm_system_write_batch, so the layout
is defined in one place.

Machines: et_al's cluster/cluster.h. Every run is one task: its configuration,
its replicate and the configuration's nine design parameters go out as one
column, and the run's outcome and its five stored series come back as one
column. This machine computes ranges of runs itself and writes every archive;
any machine running this same binary as a worker or deploy daemon
(--cluster-worker, --cluster-daemon) computes the others and writes nothing but
short-lived scratch files. CLUSTER_ADDRS, a space-separated list of "ip" or
"ip:port", names the machines; without it they are found by broadcast; "none"
keeps the job on this machine. With no other machine the whole job runs here.
Inside a range, on every machine, the runs go side by side on the threads
OpenMP gives the process (OMP_NUM_THREADS).

A run's seed is abm_system_seed(configuration, replicate) and its parameter file
is written from the same base JSON on every machine, so a run is the same
whichever machine computes it, provided every machine runs the same model
binary: a worker is pointed at the statically linked build
(model/dsk_sfc/build.sh --static) through DSK_EXECUTABLE.

CONFIGURATIONS_PER_MAP configurations go out as one job. Runs are written
ABM_SYSTEM_BATCH to an archive, which is what lets one deflate stream see ten
replications of a series instead of one and is worth about a third of the
stored size; a job's archives are written when the job returns, so an
interruption costs the job in flight, at most CONFIGURATIONS_PER_MAP
configurations.

Rerunning skips every batch already on disk, which is what makes resuming and
re-submitting the same thing. A batch is skipped whole, failures included: the
model is deterministic in its seed, so a run that failed once fails the same
way again, and the failure log is where it is recorded.

The model reads one JSON parameter file and one seed per execution and writes
its output into the directory holding the executable it was invoked as. Each
thread therefore reaches it through a symlink in its own scratch directory,
which is what lets several runs go at once against one build.

Each run is ABM_SYSTEM_BURN_IN periods of transient followed by as many periods
as the real data's differenced sample holds, 187, and those 187 transformed
periods are what is stored. Each run's seed is abm_system_seed(configuration,
replicate), different for every run of the experiment.

The design is read, not generated here: simulation/abm_system_design.c
draws it, and separating the two is what lets every machine share one design
without any of them being able to redraw it.

Usage:

    ./bin/abm_system_simulate [FIRST_COP LAST_COP [N_MC]]
    ./bin/abm_system_simulate --cluster-worker
    ./bin/abm_system_simulate --cluster-daemon

FIRST_COP and LAST_COP are 1-indexed design rows and default to the whole
design; N_MC is the replications per configuration and defaults to 1000.

The model itself is model/dsk_sfc, built by `make model` -
docs/DSK_MODEL_CHANGES.md says what this project changed in it and what those
changes are tested to leave alone. DSK_EXECUTABLE and DSK_BASE_JSON in the
environment point this at another build of that model and another base
parameter file; a worker on another machine needs both.

Writes everything under out/simulation/, relative to the directory it runs in:
on this machine the archives, the failure logs and the manifest; on every
machine, the model's error log of each run it rejected, under
out/simulation/abm_system_simulate/.
*/

#define _XOPEN_SOURCE 700

#include "simulation/abm_system.h"
#include "applications/us_data.h"

#include <et_al./cluster/cluster.h>
#include <et_al./frame/csv.h>
#include <et_al./frame/npz.h>
#include <et_al./frame/txt.h>
#include <et_al./json.h>

#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <limits.h>
#include <time.h>
#include <sys/stat.h>
#include <errno.h>
#include <assert.h>

#define DESIGN_PATH "out/simulation/abm_system_design.csv"
#define MODEL_PATH "model/dsk_sfc/dsk_SFC"
#define MODEL_INPUTS "model/dsk_sfc/dsk_sfc_inputs.json"
#define OUTPUT_DIR "out/simulation/abm_system"
#define REPORT_DIR "out/simulation/abm_system_simulate"
#define MANIFEST_PATH "out/simulation/abm_system_simulate_manifest.txt"

/* The stored length is the real data's differenced sample, so a change to one
   without the other is a build error rather than a silent mismatch. */
_Static_assert(ABM_SYSTEM_N_STORED == ESTIMATION_PERIODS - 1,
               "the stored length must equal the real data's differenced sample");

#define N_MODEL_COLUMNS 83
#define DEFAULT_N_MC 1000
#define CONFIGURATIONS_PER_MAP 10
/* About 0.4 seconds a run, so a range of 64 keeps 8 threads busy for a few
   seconds: short enough that the last range of a job costs little waiting, long
   enough that a range is not mostly network. */
#define RUNS_PER_RANGE 64

/* A task's column: the configuration, the replicate, then the nine design
   parameters in abm_system_parameter_names() order. */
enum { INPUT_COP, INPUT_REPLICATE, INPUT_PARAMETERS, INPUT_ROWS = INPUT_PARAMETERS + ABM_SYSTEM_N_PARAMETERS };
/* A result's column: the outcome, then the stored series row by row, entry
   OUTPUT_SERIES + k * ABM_SYSTEM_N_STORED + t for series k and period t. */
enum { OUTPUT_OUTCOME, OUTPUT_SERIES, OUTPUT_ROWS = OUTPUT_SERIES + ABM_SYSTEM_K * ABM_SYSTEM_N_STORED };

enum {
    RUN_STORED, RUN_NONZERO_EXIT, RUN_ERROR_LOG, RUN_NO_RESULTS, RUN_WRONG_SHAPE, RUN_NONFINITE_OUTPUT,
    RUN_NONFINITE_TRANSFORMED, N_OUTCOMES
};
static const char *const outcome_text[N_OUTCOMES] = {
    "stored", "nonzero exit status", "non-empty model error log", "no results file",
    "results file has the wrong shape", "non-finite model output", "non-finite transformed series"
};

/* 1-indexed columns of the model's own results file, which has no header.
   Column 34 is the price level cpi(1), not column 6, which is the
   four-period gross inflation factor cpi(1)/cpi(5); column 50 is the
   central bank's policy rate, not the average commercial loan rate, which
   is column 82. */
static const int model_column[ABM_SYSTEM_K] = {
    [LEVEL_GDP] = 2,
    [LEVEL_ENERGY] = 8,
    [LEVEL_EMPLOYMENT] = 5,
    [LEVEL_PRICE] = 34,
    [LEVEL_INTEREST] = 50
};

/* What every machine resolves for itself before it serves or runs anything. */
typedef struct {
    char executable[PATH_MAX];
    char base_json[PATH_MAX];
} Simulation;

static void make_directory(const char *path) {
    if (mkdir(path, 0755) != 0) assert(errno == EEXIST && "abm_system_simulate: mkdir failed");
}

static int file_exists(const char *path) { return access(path, F_OK) == 0; }

static long file_size(const char *path) {
    struct stat info;
    if (stat(path, &info) != 0) return -1;
    return (long)info.st_size;
}

static void copy_file(const char *from, const char *to) {
    FILE *in = fopen(from, "rb");
    if (!in) return;
    FILE *out = fopen(to, "wb");
    if (!out) { fclose(in); return; }

    char buffer[4096];
    size_t got;
    while ((got = fread(buffer, 1, sizeof buffer, in)) > 0) fwrite(buffer, 1, got, out);

    fclose(out);
    fclose(in);
}

/* Appended and closed on every call, so what is on disk is what has actually
   happened up to now rather than what a buffer would eventually hold. */
static void append_line(const char *path, const char *line) {
    FILE *f = fopen(path, "a");
    assert(f && "abm_system_simulate: cannot append to a log");
    fprintf(f, "%s\n", line);
    fclose(f);
}

/* Scratch directories live inside the directory the process runs in, like every
   other output. The path is relative and the directory name short because the
   model builds every output filename from it. This project's build has no limit
   on that length; the upstream build stores each name in a 64-byte buffer, which
   out/simulation/s<pid>_t<thread>/output/errors/Errors_cop0001_<nine-digit seed>.txt
   exceeds, so DSK_EXECUTABLE cannot name the upstream build here. */
#define SCRATCH_ROOT "out/simulation"

/* This thread's scratch directory, holding a link to the model; made the first
   time the thread asks for it. */
static void thread_scratch(const Simulation *simulation, char *scratch, size_t size) {
    snprintf(scratch, size, "%s/s%d_t%02d", SCRATCH_ROOT, (int)getpid(), omp_get_thread_num());
    if (file_exists(scratch)) return;
    make_directory(scratch);
    char link[PATH_MAX + 32];
    snprintf(link, sizeof link, "%s/dsk_SFC", scratch);
    int linked = symlink(simulation->executable, link) == 0;
    assert(linked && "abm_system_simulate: cannot link the model into a scratch directory");
    (void)linked;
}

/* The model's parameter file for one design point: the baseline with the nine
   sampled parameters and the horizon overwritten. */
static void write_inputs(const char *base_json, const char *path, const double *parameter) {
    JsonValue *inputs = json_parse_file(base_json);
    JsonValue *params = json_object_get(inputs, "params");
    assert(params && json_array_len(params) >= 1 && "abm_system_simulate: no params block in the base JSON");

    JsonValue *block = json_array_get(params, 0);
    for (int p = 0; p < ABM_SYSTEM_N_PARAMETERS; p++) {
        assert(json_object_get(block, abm_system_parameter_names()[p]) &&
               "abm_system_simulate: the base JSON has no such parameter");
        json_object_set(block, abm_system_parameter_names()[p], json_number(parameter[p]));
    }
    json_object_set(block, "T", json_number(ABM_SYSTEM_N_STEPS));

    json_write_file(inputs, path);
    json_free(inputs);
}

/* The model's 83 columns for one run, reduced to the five level series
   abm_system_transform consumes. Returns 0 and leaves levels untouched if
   the run did not produce what it should have. */
static int read_levels(const char *raw_path, Mat *levels) {
    DataFrame raw = df_read_txt(raw_path, txt_read_options_default());

    int usable = (raw.r == ABM_SYSTEM_N_STEPS && raw.n_cols == N_MODEL_COLUMNS && raw.n_string == 0);
    if (usable) {
        *levels = mat_new(ABM_SYSTEM_K, ABM_SYSTEM_N_STEPS);
        for (int series = 0; series < ABM_SYSTEM_K; series++)
            for (int t = 0; t < ABM_SYSTEM_N_STEPS; t++)
                AT(*levels, series, t) = AT(raw.numeric, t, model_column[series] - 1);
    }

    df_free(&raw);
    return usable;
}

static int all_finite(const Mat m) {
    for (int i = 0; i < m.r; i++)
        for (int j = 0; j < m.c; j++)
            if (MISNAN(AT(m, i, j)) || MISINF(AT(m, i, j))) return 0;
    return 1;
}

/* One run in scratch: its outcome, and on RUN_STORED its stored series in
   *stored (caller must mat_free). The model's error log of a rejected run is
   kept under REPORT_DIR on the machine that ran it. */
static int run_model(const Simulation *simulation, const char *scratch, int cop, int replicate,
                     const double *parameter, Mat *stored) {
    char json_path[512], run_name[32];
    snprintf(json_path, sizeof json_path, "%s/inputs.json", scratch);
    snprintf(run_name, sizeof run_name, "cop%04d", cop);
    write_inputs(simulation->base_json, json_path, parameter);

    /* A seed of its own for every run, so the runs are drawn independently
       across configurations and across replicates. */
    int seed = abm_system_seed(cop, replicate);

    /* Truncation checked rather than assumed: a long scratch path would
       otherwise cut the command short and the model would be run with the
       wrong arguments instead of not at all. */
    char command[2048];
    int written = snprintf(command, sizeof command, "\"%s/dsk_SFC\" \"%s\" -r %s -s %d -f 0 -c 0 -v 0 >/dev/null 2>&1",
                           scratch, json_path, run_name, seed);
    assert(written > 0 && (size_t)written < sizeof command && "abm_system_simulate: the model command does not fit");
    int status = system(command);

    char raw_path[640], error_path[640];
    snprintf(raw_path, sizeof raw_path, "%s/output/results_%s_%d.txt", scratch, run_name, seed);
    snprintf(error_path, sizeof error_path, "%s/output/errors/Errors_%s_%d.txt", scratch, run_name, seed);

    int outcome = RUN_STORED;
    Mat levels = {0};
    if (status != 0) outcome = RUN_NONZERO_EXIT;
    else if (file_size(error_path) > 0) outcome = RUN_ERROR_LOG;
    else if (!file_exists(raw_path)) outcome = RUN_NO_RESULTS;
    else if (!read_levels(raw_path, &levels)) outcome = RUN_WRONG_SHAPE;
    else if (!all_finite(levels)) outcome = RUN_NONFINITE_OUTPUT;
    else {
        Mat y = abm_system_transform(levels, ABM_SYSTEM_BURN_IN);
        if (all_finite(y)) *stored = y;
        else {
            outcome = RUN_NONFINITE_TRANSFORMED;
            mat_free(y);
        }
    }
    if (levels.d) mat_free(levels);

    if (outcome != RUN_STORED && file_size(error_path) > 0) {
        char kept[512];
        snprintf(kept, sizeof kept, "%s/cop%04d_seed%d_error.txt", REPORT_DIR, cop, seed);
        copy_file(error_path, kept);
    }

    /* About 2 MB of 83-column output per run, none of it needed once the five
       series are in hand. */
    unlink(raw_path);
    unlink(error_path);
    return outcome;
}

/* The task every machine runs: a range of runs, side by side on this
   process's threads. */
static void simulate_range(ClusterChunk *chunk) {
    const Simulation *simulation = chunk->ctx;
    make_directory("out");
    make_directory(SCRATCH_ROOT);
    make_directory(REPORT_DIR);

    #pragma omp parallel for schedule(dynamic)
    for (int j = 0; j < chunk->inputs.c; j++) {
        char scratch[256];
        thread_scratch(simulation, scratch, sizeof scratch);
        int cop = (int)AT(chunk->inputs, INPUT_COP, j);
        int replicate = (int)AT(chunk->inputs, INPUT_REPLICATE, j);
        double parameter[ABM_SYSTEM_N_PARAMETERS];
        for (int p = 0; p < ABM_SYSTEM_N_PARAMETERS; p++) parameter[p] = (double)AT(chunk->inputs, INPUT_PARAMETERS + p, j);

        Mat y = {0};
        int outcome = run_model(simulation, scratch, cop, replicate, parameter, &y);
        AT(chunk->results, OUTPUT_OUTCOME, j) = (mreal)outcome;
        for (int k = 0; k < ABM_SYSTEM_K; k++)
            for (int t = 0; t < ABM_SYSTEM_N_STORED; t++)
                AT(chunk->results, OUTPUT_SERIES + k * ABM_SYSTEM_N_STORED + t, j) =
                    outcome == RUN_STORED ? AT(y, k, t) : (mreal)0;
        if (outcome == RUN_STORED) mat_free(y);
    }
}

/* The machines in CLUSTER_ADDRS, or those that answer a broadcast; this
   machine alone when CLUSTER_ADDRS is "none". */
static Cluster open_machines(void) {
    ClusterOptions options = cluster_options_default();
    options.chunk = RUNS_PER_RANGE;
    const char *listed = getenv("CLUSTER_ADDRS");
    if (listed && strcmp(listed, "none") == 0) return cluster_open_addrs(options, NULL, 0);
    if (!listed || !*listed) return cluster_open_opts(options);
    char buffer[1024];
    snprintf(buffer, sizeof buffer, "%s", listed);
    const char *addrs[CLUSTER_MAX_PEERS];
    int n_addrs = 0;
    for (char *token = strtok(buffer, " "); token && n_addrs < CLUSTER_MAX_PEERS; token = strtok(NULL, " "))
        addrs[n_addrs++] = token;
    return cluster_open_addrs(options, addrs, n_addrs);
}

/* Writes configuration cop's batches from the job's results: column first_column
   + replicate holds replicate's run when needed[replicate], and a batch is
   written when any of its runs was stored. Returns the runs stored and adds the
   failed ones to *failed. */
static int write_configuration(const char *cop_dir, const char *failure_path, int cop, int n_mc,
                               const int *needed, const int *column, Mat results, int *failed) {
    int completed = 0;
    for (int first = 0; first < n_mc; first += ABM_SYSTEM_BATCH) {
        if (!needed[first]) continue;
        int in_batch = n_mc - first < ABM_SYSTEM_BATCH ? n_mc - first : ABM_SYSTEM_BATCH;
        Mat block[ABM_SYSTEM_BATCH];
        int replicate[ABM_SYSTEM_BATCH];
        int held = 0;
        for (int mc = first; mc < first + in_batch; mc++) {
            int c = column[mc];
            int outcome = (int)AT(results, OUTPUT_OUTCOME, c);
            if (outcome != RUN_STORED) {
                (*failed)++;
                char line[256];
                snprintf(line, sizeof line, "seed %d: %s", abm_system_seed(cop, mc), outcome_text[outcome]);
                append_line(failure_path, line);
                continue;
            }
            block[held] = mat_new(ABM_SYSTEM_K, ABM_SYSTEM_N_STORED);
            for (int k = 0; k < ABM_SYSTEM_K; k++)
                for (int t = 0; t < ABM_SYSTEM_N_STORED; t++)
                    AT(block[held], k, t) = AT(results, OUTPUT_SERIES + k * ABM_SYSTEM_N_STORED + t, c);
            replicate[held++] = mc;
        }
        if (held > 0) abm_system_write_batch(cop_dir, block, replicate, held);
        for (int b = 0; b < held; b++) mat_free(block[b]);
        completed += held;
    }
    return completed;
}

int main(int argc, char **argv) {
    const char *model = getenv("DSK_EXECUTABLE");
    if (!model) model = MODEL_PATH;
    const char *model_inputs = getenv("DSK_BASE_JSON");
    if (!model_inputs) model_inputs = MODEL_INPUTS;

    /* Resolved before cluster_init, since a worker never returns from it, and
       outside an assert: an unbuilt model is an environment error rather than a
       programmer error, and a call inside assert() disappears along with the
       check under -DNDEBUG. */
    static Simulation simulation;
    if (!realpath(model, simulation.executable)) {
        fprintf(stderr, "abm_system_simulate: cannot resolve %s - run make model, or set DSK_EXECUTABLE\n", model);
        return 1;
    }
    if (!realpath(model_inputs, simulation.base_json)) {
        fprintf(stderr, "abm_system_simulate: cannot resolve %s, the model's own inputs JSON - set DSK_BASE_JSON\n",
                model_inputs);
        return 1;
    }
    cluster_init(argc, argv, simulate_range, &simulation);

    /* simulation/abm_system_fit_qvarma.c fits every subdirectory of the output
       directory whatever wrote it, so a run of this design cannot share one with
       the older .Rdata-derived dataset. */
    const char *output_dir = getenv("ABM_SYSTEM_OUTPUT_DIR");
    if (!output_dir) output_dir = OUTPUT_DIR;

    DataFrame design = df_read_csv(DESIGN_PATH, csv_read_options_default());
    int n_cop = design.r;
    int first_cop = argc > 1 ? atoi(argv[1]) : 1;
    int last_cop = argc > 2 ? atoi(argv[2]) : n_cop;
    int n_mc = argc > 3 ? atoi(argv[3]) : DEFAULT_N_MC;

    assert(first_cop >= 1 && last_cop <= n_cop && first_cop <= last_cop &&
           "abm_system_simulate: the requested range is not inside the design");
    assert(n_mc >= 1 && n_mc <= ABM_SYSTEM_SEED_STRIDE - ABM_SYSTEM_N_REPLACED_SEEDS &&
           "abm_system_simulate: replications per configuration outside the seed block");

    Mat parameter[ABM_SYSTEM_N_PARAMETERS];
    for (int p = 0; p < ABM_SYSTEM_N_PARAMETERS; p++) parameter[p] = df_col_numeric(&design, abm_system_parameter_names()[p]);

    make_directory("out");
    make_directory(SCRATCH_ROOT);
    make_directory(output_dir);
    make_directory(REPORT_DIR);

    Cluster machines = open_machines();
    printf("configurations %d to %d, %d replications each, %d machine(s), %d threads here\n", first_cop, last_cop,
           n_mc, cluster_size(&machines), omp_get_max_threads());
    fflush(stdout);

    int *needed = malloc((size_t)CONFIGURATIONS_PER_MAP * n_mc * sizeof(int));
    int *column = malloc((size_t)CONFIGURATIONS_PER_MAP * n_mc * sizeof(int));
    assert(needed && column && "abm_system_simulate: out of memory");
    time_t started = time(NULL);
    long runs_done = 0;

    for (int block_first = first_cop; block_first <= last_cop; block_first += CONFIGURATIONS_PER_MAP) {
        int block_last = block_first + CONFIGURATIONS_PER_MAP - 1;
        if (block_last > last_cop) block_last = last_cop;
        int n_block = block_last - block_first + 1;

        /* A run is needed when its batch is not on disk. */
        int n_tasks = 0;
        for (int i = 0; i < n_block; i++) {
            int cop = block_first + i;
            char cop_dir[256];
            snprintf(cop_dir, sizeof cop_dir, "%s/cop_%04d", output_dir, cop);
            for (int mc = 0; mc < n_mc; mc++) {
                char batch_path[512];
                abm_system_batch_path(batch_path, sizeof batch_path, cop_dir, mc - mc % ABM_SYSTEM_BATCH);
                needed[i * n_mc + mc] = !file_exists(batch_path);
                if (needed[i * n_mc + mc]) column[i * n_mc + mc] = n_tasks++;
            }
        }

        Mat results = {0};
        if (n_tasks > 0) {
            Mat inputs = mat_new(INPUT_ROWS, n_tasks);
            for (int i = 0; i < n_block; i++)
                for (int mc = 0; mc < n_mc; mc++) {
                    if (!needed[i * n_mc + mc]) continue;
                    int c = column[i * n_mc + mc], cop = block_first + i;
                    AT(inputs, INPUT_COP, c) = (mreal)cop;
                    AT(inputs, INPUT_REPLICATE, c) = (mreal)mc;
                    for (int p = 0; p < ABM_SYSTEM_N_PARAMETERS; p++)
                        AT(inputs, INPUT_PARAMETERS + p, c) = AT(parameter[p], cop - 1, 0);
                }
            results = cluster_map(&machines, inputs, CLUSTER_NO_SHARED, OUTPUT_ROWS);
            mat_free(inputs);
        }

        for (int i = 0; i < n_block; i++) {
            int cop = block_first + i;
            char cop_dir[256], failure_path[512];
            snprintf(cop_dir, sizeof cop_dir, "%s/cop_%04d", output_dir, cop);
            snprintf(failure_path, sizeof failure_path, "%s/cop_%04d_failures.txt", REPORT_DIR, cop);
            make_directory(cop_dir);
            int skipped = 0, failed = 0;
            for (int mc = 0; mc < n_mc; mc++) skipped += !needed[i * n_mc + mc];
            int completed = n_tasks > 0 ? write_configuration(cop_dir, failure_path, cop, n_mc, &needed[i * n_mc],
                                                              &column[i * n_mc], results, &failed)
                                        : 0;
            char line[256];
            snprintf(line, sizeof line, "cop_%04d completed %d failed %d skipped %d of %d", cop, completed, failed,
                     skipped, n_mc);
            append_line(MANIFEST_PATH, line);
        }
        if (n_tasks > 0) mat_free(results);

        runs_done += n_tasks;
        double elapsed = difftime(time(NULL), started);
        printf("configurations %d to %d done: %d runs, %ld this launch, %.1f runs a minute\n", block_first, block_last,
               n_tasks, runs_done, elapsed > 0 ? runs_done * 60.0 / elapsed : 0.0);
        fflush(stdout);
    }

    cluster_close(&machines);
    free(needed);
    free(column);
    df_free(&design);
    return 0;
}
