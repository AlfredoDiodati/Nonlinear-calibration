#!/bin/bash
# Builds the response caches of the two models the Monte Carlo grids run, the
# linear projection and both states under the causal HP cycle at the estimated
# lambda, from the fits in out/simulation/abm_system_fit_lp, one after the other,
# detached and capped at 24 GB of address space.
cd "$(dirname "$0")/../.." || exit 1
LOG=out/montecarlo/run_response_cache_build.log
echo "started $(date '+%F %T')" >> "$LOG"
make bin/response_cache_build >> "$LOG" 2>&1 || exit 1
for model in lp_lin lp_nl_causal_hp_estimated_lambda; do
  ( ulimit -v 24000000
    ./bin/response_cache_build "$model" ) >> "$LOG" 2>&1
  echo "$model exit status $? ended $(date '+%F %T')" >> "$LOG"
done
