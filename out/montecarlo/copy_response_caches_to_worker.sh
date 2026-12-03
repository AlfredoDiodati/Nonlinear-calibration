#!/bin/bash
# Copies the response caches a worker of the Seri grids reads to a worker
# machine, under the folder its deploy daemon runs in: the per-horizon caches of
# the naive and adjusted grids and the common-rows caches of the bias-corrected
# grid, at the same paths relative to that folder as here.
#
#   ./out/montecarlo/copy_response_caches_to_worker.sh <user@host> <worker folder>
cd "$(dirname "$0")/../.." || exit 1
TARGET="$1"
FOLDER="$2"
[ -n "$TARGET" ] && [ -n "$FOLDER" ] || { echo "usage: $0 <user@host> <worker folder>" >&2; exit 1; }
rsync -a --partial --info=progress2 \
  out/montecarlo/sweep_grid_response_cache/lp_lin.f32 \
  out/montecarlo/sweep_grid_response_cache/lp_nl_causal_hp_estimated_lambda.f32 \
  "$TARGET:$FOLDER/out/montecarlo/sweep_grid_response_cache/" || exit 1
rsync -a --partial --info=progress2 \
  out/montecarlo/bias_expansion/common_rows/response_cache/lp_lin_common_rows.f32 \
  out/montecarlo/bias_expansion/common_rows/response_cache/lp_nl_causal_hp_estimated_lambda_common_rows.f32 \
  "$TARGET:$FOLDER/out/montecarlo/bias_expansion/common_rows/response_cache/"
