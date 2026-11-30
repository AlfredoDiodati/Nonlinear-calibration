#!/bin/bash
# The two-machine grid on the benchmarks of the two-machine bootstrap test
# (configurations cop_0001 and cop_0002, runs 0 to 899, both models), with the
# machines in CLUSTER_ADDRS as workers through their deploy daemons, then its
# rows compared with those the single-machine grid wrote from the same inputs
# (grid/). Each worker needs the common-rows response cache under
# WORKER_RESPONSE_CACHE_DIR relative to its daemon's directory. Capped at 12 GB
# of address space.
cd "$(dirname "$0")/../../../.." || exit 1
[ -n "$CLUSTER_ADDRS" ] || { echo "set CLUSTER_ADDRS to the other machines" >&2; exit 1; }
DIR=out/montecarlo/bias_expansion/cluster_test
LOG=$DIR/run_grid_two_machines_test.log
echo "started $(date '+%F %T')" >> "$LOG"
START=$(date +%s)
( ulimit -v 12000000
  ./bin/cluster_test_grid_two_machines ) > "$DIR/grid_two_machines.log" 2>&1
echo "grid exit status $? wall $(( $(date +%s) - START )) s" >> "$LOG"
A=$DIR/grid/true_configuration_recovery_progress.csv
B=$DIR/grid_two_machines/true_configuration_recovery_progress.csv
echo "rows: single machine $(wc -l < $A), two machines $(wc -l < $B)" >> "$LOG"
if cmp -s $A $B; then echo "the two files are identical byte for byte" >> "$LOG"
else echo "rows in only one of the two files: $(sort $A $B | uniq -u | wc -l)" >> "$LOG"; fi
echo "ended $(date '+%F %T')" >> "$LOG"
