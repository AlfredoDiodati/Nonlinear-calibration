#!/bin/bash
# Stands in for the model in the trial run: records the arguments the simulator
# passes (parameter file and seed), then runs the real model under the name it
# was invoked as, so the model still writes into the simulator's scratch folder.
TRIAL_DIR="$(cd "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")" && pwd)"
echo "$@" >> "$TRIAL_DIR/model_arguments.txt"
exec -a "$0" "$TRIAL_DIR/../../model/dsk_sfc/dsk_SFC" "$@"
