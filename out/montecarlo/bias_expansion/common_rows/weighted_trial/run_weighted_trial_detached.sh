#!/bin/bash
# Two test builds of the weighted bias-corrected grid on run 0 of cop_0001 to
# cop_0064 under both models, on this machine alone: with every weight
# 1 / entries, whose rows must equal those of the finished bias-corrected grid,
# and with the inverse-variance weights, the trial of the full run. Rows,
# weights and log in this directory.
cd "$(dirname "$0")/../../../../.." || exit 1
DIR=out/montecarlo/bias_expansion/common_rows/weighted_trial
LOG=$DIR/run_weighted_trial.log
echo "started $(date '+%F %T')" >> "$LOG"
FLAGS="-O3 -march=x86-64-v3 -Wall -Wextra -std=c11 -DMAT_DOUBLE -DBIAS_EXPANSION_ROWS=LP_ROWS_COMMON \
-DGRID_LOSS=GRID_LOSS_WEIGHTED_BIAS_CORRECTED -DRUN_LIMIT=1 -DBENCHMARK_LIMIT=64 -fopenmp \
$(pkg-config --cflags et_al.-core) -I."
cc $FLAGS -DUNIFORM_ENTRY_WEIGHTS -DGRID_OUTPUT_STEM="\"$DIR/uniform\"" \
   montecarlo/bias_corrected_true_configuration_recovery.c -o $DIR/uniform_weights_grid \
   $(pkg-config --libs et_al.-core) >> "$LOG" 2>&1 || exit 1
cc $FLAGS -DGRID_OUTPUT_STEM="\"$DIR/weighted\"" \
   montecarlo/bias_corrected_true_configuration_recovery.c -o $DIR/weighted_grid \
   $(pkg-config --libs et_al.-core) >> "$LOG" 2>&1 || exit 1
for grid in uniform_weights weighted; do
  ( ulimit -v 12000000
    CLUSTER_ADDRS=none ./$DIR/${grid}_grid ) >> "$DIR/${grid}_grid.log" 2>&1
  echo "$grid exit status $? ended $(date '+%F %T')" >> "$LOG"
done
