#!/bin/bash
# Checks the naive and adjusted modes of
# montecarlo/bias_corrected_true_configuration_recovery.c against the
# single-machine grids they stand in for, montecarlo/seri_uncorrected_ and
# montecarlo/seri_held_out_mean_true_configuration_recovery.c, on runs 0 and 1 of
# the first 40 configurations, both models, alpha 0.05. Each original writes its
# usual progress file, which is moved here; each mode writes here directly.
cd "$(dirname "$0")/../../.." || exit 1
DIR=out/montecarlo/grid_loss_modes_check
FLAGS="-O3 -march=x86-64-v3 -Wall -Wextra -std=c11 -DMAT_DOUBLE -fopenmp $(pkg-config --cflags et_al.-core) -I."
LIBS="$(pkg-config --libs et_al.-core)"
LIMITS="-DRUN_LIMIT=2 -DBENCHMARK_LIMIT=40"
cc $FLAGS $LIMITS montecarlo/seri_uncorrected_true_configuration_recovery.c -o bin/check_naive_original $LIBS || exit 1
cc $FLAGS $LIMITS montecarlo/seri_held_out_mean_true_configuration_recovery.c -o bin/check_adjusted_original $LIBS || exit 1
cc $FLAGS $LIMITS -DBIAS_EXPANSION_ROWS=LP_ROWS_PER_HORIZON -DGRID_LOSS=GRID_LOSS_NAIVE \
   -DGRID_OUTPUT_STEM="\"$DIR/naive_mode\"" montecarlo/bias_corrected_true_configuration_recovery.c \
   -o bin/check_naive_mode $LIBS || exit 1
cc $FLAGS $LIMITS -DBIAS_EXPANSION_ROWS=LP_ROWS_PER_HORIZON -DGRID_LOSS=GRID_LOSS_ADJUSTED \
   -DGRID_OUTPUT_STEM="\"$DIR/adjusted_mode\"" montecarlo/bias_corrected_true_configuration_recovery.c \
   -o bin/check_adjusted_mode $LIBS || exit 1
./bin/check_naive_original > $DIR/naive_original.log 2>&1
mv out/montecarlo/seri_uncorrected_true_configuration_recovery_progress.csv $DIR/naive_original_progress.csv
./bin/check_adjusted_original > $DIR/adjusted_original.log 2>&1
mv out/montecarlo/seri_held_out_mean_true_configuration_recovery_100_mean_runs_progress.csv $DIR/adjusted_original_progress.csv
CLUSTER_ADDRS=none ./bin/check_naive_mode > $DIR/naive_mode.log 2>&1
CLUSTER_ADDRS=none ./bin/check_adjusted_mode > $DIR/adjusted_mode.log 2>&1
echo done
