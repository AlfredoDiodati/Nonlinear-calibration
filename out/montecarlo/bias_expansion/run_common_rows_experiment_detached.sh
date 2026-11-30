#!/bin/bash
# The common-rows bias-corrected experiment after its inputs
# (run_common_rows_inputs_detached.sh): every benchmark's bootstrap bias, then
# the grid, then the report comparing it with the naive and adjusted grids. One
# after the other, each capped at 12 GB of address space. The bootstrap and the
# grid share their work with the machines in CLUSTER_ADDRS, taken from the
# environment ("ip" or "ip:port", space-separated, each running a deploy
# daemon, see docs/MONTECARLO_VALIDATION.md), with those that answer a
# broadcast when it is unset, and run on this machine alone when it is "none".
# The bootstrap is resumable by configuration, the grid by benchmark: rerunning
# this script continues where it stopped.
cd "$(dirname "$0")/../../.." || exit 1
DIR=out/montecarlo/bias_expansion/common_rows
LOG=$DIR/run_common_rows_experiment.log
echo "started $(date '+%F %T'), CLUSTER_ADDRS '${CLUSTER_ADDRS-unset}'" >> "$LOG"
make bin/lp_benchmark_bias_common_rows bin/bias_corrected_true_configuration_recovery_common_rows \
     bin/bias_corrected_recovery_report_common_rows >> "$LOG" 2>&1 || exit 1
( ulimit -v 12000000
  ./bin/lp_benchmark_bias_common_rows ) > "$DIR/lp_benchmark_bias.log" 2>&1
STATUS=$?
echo "benchmark bias exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
[ $STATUS -eq 0 ] || exit $STATUS
grep -q "headers written" "$DIR/lp_benchmark_bias.log" || exit 1
( ulimit -v 12000000
  ./bin/bias_corrected_true_configuration_recovery_common_rows ) >> "$DIR/bias_corrected_true_configuration_recovery.log" 2>&1
STATUS=$?
echo "grid exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
[ $STATUS -eq 0 ] || exit $STATUS
( ulimit -v 12000000
  ./bin/bias_corrected_recovery_report_common_rows ) > "$DIR/bias_corrected_recovery_report.log" 2>&1
echo "report exit status $? ended $(date '+%F %T')" >> "$LOG"
