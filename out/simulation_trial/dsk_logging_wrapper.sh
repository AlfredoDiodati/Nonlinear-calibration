#!/bin/bash
# Stands in for the model in the trial run: records the arguments the simulator
# passes (parameter file and seed), then runs the real model under the name it
# was invoked as, so the model still writes into the simulator's scratch folder.
TRIAL_DIR=/home/dioda/Documents/_py/scoredriven_validation/out/simulation_trial
echo "$@" >> "$TRIAL_DIR/model_arguments.txt"
exec -a "$0" /home/dioda/Documents/_py/scoredriven_validation/model/dsk_sfc/dsk_SFC "$@"
