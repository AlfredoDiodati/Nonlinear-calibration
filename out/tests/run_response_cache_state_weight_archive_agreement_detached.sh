#!/bin/bash
# tests/response_cache_state_weight_archive_agreement.c after the caches and
# fits of the discarded state weights moved under out/old/ (2026-11-28): reads
# every cache of the three weights other than lpirfs' and compares it with the
# archives of that weight. Read only. Capped at 14 GB of address space, since
# the caches are mapped.
cd "$(dirname "$0")/../.." || exit 1
LOG=out/tests/response_cache_state_weight_archive_agreement_after_move.log
echo "started $(date '+%F %T')" >> "$LOG"
( ulimit -v 14000000; ./bin/response_cache_state_weight_archive_agreement ) >> "$LOG" 2>&1
echo "exit status $? ended $(date '+%F %T')" >> "$LOG"
