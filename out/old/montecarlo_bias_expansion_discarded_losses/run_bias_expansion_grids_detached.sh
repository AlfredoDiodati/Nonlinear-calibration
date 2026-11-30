#!/bin/bash
# The bias-corrected experiment of docs/bias_expansion_requirements.md, Section 9,
# the parts that do not need the benchmark bootstrap: every run refitted on
# common rows with each configuration's simulation bias
# (montecarlo/common_rows_lp_build.c), then the true configuration recovery grid
# under loss (3.2), variance_only, and under loss (3.3) with b_d = 0,
# simulation_bias (montecarlo/bias_corrected_true_configuration_recovery.c).
# Each step resumes or skips what is already done.
#
# Capped at 12 GB of address space; the caches (1.5 GB and 3.0 GB) are mapped
# and count towards it.
cd "$(dirname "$0")/../../.." || exit 1
LOG=out/montecarlo/bias_expansion/bias_expansion_grids.log
echo "started $(date '+%F %T')" >> "$LOG"
make bin/common_rows_lp_build bin/bias_corrected_true_configuration_recovery bin/bias_corrected_recovery_report >> "$LOG" 2>&1 || exit 1
( ulimit -v 12000000
  systemd-inhibit --what=handle-lid-switch:sleep:idle:shutdown --who=common_rows_lp_build \
                  --why="common-rows local projection refit" --mode=block ./bin/common_rows_lp_build ) >> "$LOG" 2>&1
echo "common_rows_lp_build exit status $? $(date '+%F %T')" >> "$LOG"
for LOSS in variance_only simulation_bias; do
  ( ulimit -v 12000000
    systemd-inhibit --what=handle-lid-switch:sleep:idle:shutdown --who="bias_corrected_$LOSS" \
                    --why="true configuration recovery, $LOSS" --mode=block \
                    ./bin/bias_corrected_true_configuration_recovery $LOSS ) \
    >> "out/montecarlo/bias_expansion/true_configuration_recovery_$LOSS.log" 2>&1
  echo "$LOSS exit status $? $(date '+%F %T')" >> "$LOG"
  ./bin/bias_corrected_recovery_report >> "$LOG" 2>&1
done
echo "ended $(date '+%F %T')" >> "$LOG"
