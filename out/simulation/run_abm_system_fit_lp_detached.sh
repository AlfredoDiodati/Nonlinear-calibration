#!/bin/bash
# Fits the linear local projection and the state-dependent one at the causal HP
# cycle with the estimated lambda to every stored run under
# out/simulation/abm_system, detached and capped at 24 GB of address space.
# Rerunning resumes: configurations already fitted are kept.
cd "$(dirname "$0")/../.." || exit 1
ulimit -v 24000000
LOG=out/simulation/abm_system_fit_lp_runs.log
echo "started $(date '+%F %T')" >> "$LOG"
./bin/abm_system_fit_lp >> "$LOG" 2>&1
echo "exit status $? ended $(date '+%F %T')" >> "$LOG"
