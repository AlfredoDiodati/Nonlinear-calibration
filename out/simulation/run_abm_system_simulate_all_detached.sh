#!/bin/bash
# Runs the whole design, every configuration times 1000 replications, on this
# machine and on the worker machines named in CLUSTER_ADDRS (each running
# bin/abm_system_simulate as a deploy daemon), detached and capped at 24 GB of
# address space, since no systemd user session is reachable to cap resident
# memory. Rerunning resumes: archives already on disk are skipped.
#
#   CLUSTER_ADDRS="<worker ip>" setsid nohup ./out/simulation/run_abm_system_simulate_all_detached.sh \
#       > out/simulation/abm_system_simulate_all.log 2>&1 &
cd "$(dirname "$0")/../.." || exit 1
ulimit -v 24000000
./simulation/abm_system_simulate_all.sh
