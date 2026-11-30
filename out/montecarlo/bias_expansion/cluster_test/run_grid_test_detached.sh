#!/bin/bash
# The bias-corrected grid on the benchmarks the two-machine bootstrap test
# holds (configurations cop_0001 and cop_0002, runs 0 to 899, both models),
# reading the full common-rows responses and simulation bias through links in
# grid/. Detached, capped at 12 GB of address space.
cd "$(dirname "$0")/../../../.." || exit 1
DIR=out/montecarlo/bias_expansion/cluster_test
LOG=$DIR/run_grid_test.log
echo "started $(date '+%F %T')" >> "$LOG"
START=$(date +%s)
( ulimit -v 12000000
  ./bin/cluster_test_grid ) > "$DIR/grid.log" 2>&1
echo "grid exit status $? wall $(( $(date +%s) - START )) s ended $(date '+%F %T')" >> "$LOG"
