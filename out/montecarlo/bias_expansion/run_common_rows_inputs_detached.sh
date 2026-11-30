#!/bin/bash
# Builds the common-rows responses of every run, then each configuration's
# simulation bias, detached, on all hardware threads, one after the other.
# Capped at 12 GB of address space; the response cache file is mapped, so it
# counts towards that cap.
cd "$(dirname "$0")/../../.." || exit 1
DIR=out/montecarlo/bias_expansion/common_rows
LOG=$DIR/run_common_rows_inputs.log
mkdir -p "$DIR"
echo "started $(date '+%F %T')" >> "$LOG"
make bin/lp_common_rows_response_cache_common_rows bin/lp_simulation_bias_common_rows >> "$LOG" 2>&1 || exit 1
( ulimit -v 12000000
  ./bin/lp_common_rows_response_cache_common_rows ) >> "$LOG" 2>&1
STATUS=$?
echo "response cache exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
[ $STATUS -eq 0 ] || exit $STATUS
( ulimit -v 12000000
  ./bin/lp_simulation_bias_common_rows ) >> "$LOG" 2>&1
echo "simulation bias exit status $? ended $(date '+%F %T')" >> "$LOG"
