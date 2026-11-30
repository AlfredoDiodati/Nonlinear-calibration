#!/bin/bash
# The rest of the common-rows experiment on this PC alone, with the
# single-machine grid program, resumed from its progress file, then the report.
# Each capped at 12 GB of address space.
cd "$(dirname "$0")/../../.." || exit 1
DIR=out/montecarlo/bias_expansion/common_rows
LOG=$DIR/run_common_rows_experiment.log
echo "grid resumed on this PC alone $(date '+%F %T')" >> "$LOG"
( ulimit -v 12000000
  ./bin/bias_corrected_true_configuration_recovery_common_rows_single_machine ) >> "$DIR/bias_corrected_true_configuration_recovery.log" 2>&1
STATUS=$?
echo "grid exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
[ $STATUS -eq 0 ] || exit $STATUS
( ulimit -v 12000000
  ./bin/bias_corrected_recovery_report_common_rows ) > "$DIR/bias_corrected_recovery_report.log" 2>&1
echo "report exit status $? ended $(date '+%F %T')" >> "$LOG"
