#!/bin/bash
# The three Seri true configuration recovery grids over the local projections,
# one after the other: the adjusted grid, the naive grid, then the
# bias-corrected experiment (every benchmark's bootstrap bias, its grid and the
# report comparing the three, run_common_rows_experiment_detached.sh). Every
# step shares its work with the machines in CLUSTER_ADDRS, taken from the
# environment ("ip" or "ip:port", space-separated, each running a deploy daemon
# with the response caches copied by copy_response_caches_to_worker.sh), and
# runs on this machine alone when it is "none". Each grid resumes where it
# stopped, so rerunning this script continues the work.
#
#   CLUSTER_ADDRS="<worker ip>" setsid nohup ./out/montecarlo/run_seri_grids_detached.sh > /dev/null 2>&1 &
cd "$(dirname "$0")/../.." || exit 1
LOG=out/montecarlo/run_seri_grids.log
echo "started $(date '+%F %T'), CLUSTER_ADDRS '${CLUSTER_ADDRS-unset}'" >> "$LOG"
make bin/adjusted_true_configuration_recovery bin/naive_true_configuration_recovery >> "$LOG" 2>&1 || exit 1
for grid in adjusted naive; do
  ( ulimit -v 24000000
    ./bin/${grid}_true_configuration_recovery ) >> "out/montecarlo/${grid}_true_configuration_recovery.log" 2>&1
  STATUS=$?
  echo "$grid grid exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
  [ $STATUS -eq 0 ] || exit $STATUS
done
./out/montecarlo/bias_expansion/run_common_rows_experiment_detached.sh
echo "bias-corrected experiment exit status $? ended $(date '+%F %T')" >> "$LOG"
