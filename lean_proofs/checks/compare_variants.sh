#!/bin/bash
# Times every proof file under two source variants, alternating the variants within
# each round and reversing their order every other round, so drift of the machine over the
# session does not favour either variant. Before timing a variant its sources are copied into
# Bias/ and the modules are rebuilt one at a time (not timed), so Bootstrap.lean imports the
# matching BiasFormula. One Lean process runs at a time.
# Usage: compare_variants.sh <out_dir> <rounds> <variant_dir_A> <variant_dir_B>
# Writes one line per run to <out_dir>/compare_variants.txt: round variant file milliseconds
# exit_code. Leaves variant B in Bias/.
out_dir=$1; rounds=$2; variant_a=$3; variant_b=$4
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.." || exit 1
mkdir -p "$out_dir"
log="$out_dir/compare_variants.txt"
modules="Losses FourthMoment BiasFormula Bootstrap StochasticOrder UniformIntegrability EstimatorVariance Consistency Expansion ExactCovariance ExactBias PlugIn PlugInEstimator LocalProjection SufficientConditions BootstrapOrders"

build_sequentially() {
  for module in $modules; do
    lake build "Bias.$module" > "$out_dir/last_build.txt" 2>&1 || return 1
  done
}

run_variant() {
  cp "$1"/*.lean Bias/
  build_sequentially || { echo "$round $(basename "$1") build_failed" >> "$log"; return; }
  for module in $modules; do
    start=$(date +%s%N)
    lake env lean "Bias/$module.lean" > "$out_dir/last_output.txt" 2>&1
    code=$?
    end=$(date +%s%N)
    echo "$round $(basename "$1") $module $(( (end - start) / 1000000 )) $code" >> "$log"
  done
}

for round in $(seq 1 "$rounds"); do
  if [ $((round % 2)) -eq 1 ]; then run_variant "$variant_a"; run_variant "$variant_b"
  else run_variant "$variant_b"; run_variant "$variant_a"; fi
done
cp "$variant_b"/*.lean Bias/
build_sequentially
echo done >> "$log"
