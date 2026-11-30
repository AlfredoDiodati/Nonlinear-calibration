#!/bin/bash
# Moves the outputs that belong only to discarded experiments out of
# out/applications/ and out/montecarlo/ into the out/old/ folder of each
# experiment, where applications/lp_system.h (lp_system_fit_path) and
# montecarlo/response_cache.h (response_cache_model_dir) now look for them.
# Every move is mv -n, so nothing is overwritten, and is logged with the
# result. Nothing is deleted or rebuilt.
cd "$(dirname "$0")/../.." || exit 1
LOG=out/old/move_discarded_model_outputs.log
echo "started $(date '+%F %T')" >> "$LOG"
STATUS=0
move() {
  local source=$1 target_dir=$2
  if [ ! -e "$source" ]; then
    echo "absent: $source" >> "$LOG"
    return
  fi
  mkdir -p "$target_dir"
  local target="$target_dir/$(basename "$source")"
  if [ -e "$target" ]; then
    echo "REFUSED, target exists: $source -> $target" >> "$LOG"
    STATUS=1
    return
  fi
  if mv -n "$source" "$target_dir/" && [ -e "$target" ] && [ ! -e "$source" ]; then
    echo "moved: $source -> $target" >> "$LOG"
  else
    echo "FAILED: $source -> $target" >> "$LOG"
    STATUS=1
  fi
}

CACHE=out/montecarlo/sweep_grid_response_cache
SINGLE=out/old/montecarlo_single_states
OTHER=out/old/montecarlo_other_state_weights
MEAN_JACOBIAN=out/old/montecarlo_mean_jacobian_qvarma
DIFFERENCED=out/old/montecarlo_differenced_lp

for STATE in s1 s2; do
  for WEIGHT in "" _causal_hp _estimated_lambda _causal_hp_estimated_lambda; do
    move "$CACHE/lp_${STATE}${WEIGHT}.f32" "$SINGLE/sweep_grid_response_cache"
  done
done
for WEIGHT in "" _causal_hp _estimated_lambda; do
  move "$CACHE/lp_nl${WEIGHT}.f32" "$OTHER/sweep_grid_response_cache"
done
move "$CACHE/qvarma.f32" "$MEAN_JACOBIAN/sweep_grid_response_cache"

for WINDOW in "" _t188 _t188_from188; do
  for WEIGHT in _causal_hp _estimated_lambda; do
    move "out/applications/abm_system_fit_lp${WINDOW}${WEIGHT}" "$OTHER"
    move "out/applications/abm_system_fit_lp${WINDOW}${WEIGHT}_manifest.txt" "$OTHER"
  done
done
for WEIGHT in _causal_hp _estimated_lambda; do
  for EXTENSION in .npz .txt _irf.csv; do
    move "out/applications/us_lp_fit${WEIGHT}${EXTENSION}" "$OTHER"
  done
done

move out/montecarlo/before_differenced "$DIFFERENCED"
move out/montecarlo/before_mean_jacobian_qvarma_split "$MEAN_JACOBIAN"
move out/montecarlo/mean_jacobian_qvarma_split "$MEAN_JACOBIAN"
move out/montecarlo/run_mean_jacobian_qvarma_split_detached.sh "$MEAN_JACOBIAN"
move out/montecarlo/discarded_model_split "$SINGLE"
move out/montecarlo/run_discarded_model_split_detached.sh "$SINGLE"
move out/montecarlo/before_state_weights "$OTHER"
echo "exit status $STATUS ended $(date '+%F %T')" >> "$LOG"
exit $STATUS
