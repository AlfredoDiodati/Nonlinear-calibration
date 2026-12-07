#!/bin/bash
# The weighted bias-corrected grid on common rows, then the report comparing it
# with the naive, adjusted and bias-corrected grids. It reads the bias files
# the bias-corrected experiment wrote. The grid shares its work with the
# machines in CLUSTER_ADDRS, taken from the environment ("ip" or "ip:port",
# space-separated, each running a deploy daemon with its copy of the
# common-rows response cache), and runs on this machine alone when it is
# "none". Resumable by benchmark: rerunning this script continues where it
# stopped.
#
#   CLUSTER_ADDRS="<worker ip>" setsid nohup ./out/montecarlo/bias_expansion/common_rows/run_weighted_grid_detached.sh \
#       > /dev/null 2>&1 &
#
# Each step is capped at 12 GB of address space, which counts the mapped
# response cache (1.6 GB linear, 3.2 GB both states).
cd "$(dirname "$0")/../../../.." || exit 1
DIR=out/montecarlo/bias_expansion/common_rows
LOG=$DIR/run_weighted_grid.log
echo "started $(date '+%F %T'), CLUSTER_ADDRS '${CLUSTER_ADDRS-unset}'" >> "$LOG"
make bin/weighted_bias_corrected_true_configuration_recovery_common_rows bin/recovery_report_common_rows \
     >> "$LOG" 2>&1 || exit 1
( ulimit -v 12000000
  ./bin/weighted_bias_corrected_true_configuration_recovery_common_rows ) \
    >> "$DIR/weighted_bias_corrected_true_configuration_recovery.log" 2>&1
STATUS=$?
echo "grid exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
[ $STATUS -eq 0 ] || exit $STATUS
( ulimit -v 12000000
  ./bin/recovery_report_common_rows ) > "$DIR/bias_corrected_recovery_report.log" 2>&1
echo "report exit status $? ended $(date '+%F %T')" >> "$LOG"
