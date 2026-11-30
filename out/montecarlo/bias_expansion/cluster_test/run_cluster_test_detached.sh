#!/bin/bash
# The benchmark bootstrap on the first 2 configurations (1,800 benchmarks),
# three times: the single-machine program it replaced, the cluster program
# with no other machine, and the cluster program with the machines in
# CLUSTER_ADDRS as workers through their deploy daemons. Then each pair is
# compared benchmark by benchmark. One run at a time, capped at 12 GB of address
# space each.
cd "$(dirname "$0")/../../../.." || exit 1
[ -n "$CLUSTER_ADDRS" ] || { echo "set CLUSTER_ADDRS to the other machines" >&2; exit 1; }
OTHER_MACHINES=$CLUSTER_ADDRS
DIR=out/montecarlo/bias_expansion/cluster_test
LOG=$DIR/run_cluster_test.log
echo "started $(date '+%F %T')" >> "$LOG"
for VARIANT in old_program one_machine two_machines; do
    START=$(date +%s)
    if [ "$VARIANT" = two_machines ]; then ADDRS=$OTHER_MACHINES; else ADDRS=none; fi
    ( ulimit -v 12000000
      CLUSTER_ADDRS=$ADDRS ./bin/cluster_test_$VARIANT ) > "$DIR/$VARIANT.log" 2>&1
    echo "$VARIANT exit status $? wall $(( $(date +%s) - START )) s" >> "$LOG"
done
echo "old program against one machine:" >> "$LOG"
./bin/tmp/compare_benchmark_bias $DIR/old_program $DIR/one_machine 2 >> "$LOG" 2>&1
echo "one machine against two machines:" >> "$LOG"
./bin/tmp/compare_benchmark_bias $DIR/one_machine $DIR/two_machines 2 >> "$LOG" 2>&1
echo "ended $(date '+%F %T')" >> "$LOG"
