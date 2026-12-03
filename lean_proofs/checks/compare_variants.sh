#!/bin/bash
# Times the four proof files under two source variants, alternating the variants within
# each round and reversing their order every other round. Before timing a variant its
# sources are copied into Bias/ and the project is rebuilt (rebuild not timed), so
# Bootstrap.lean imports the matching BiasFormula.
# Usage: compare_variants.sh <out_dir> <rounds> <variant_dir_A> <variant_dir_B>
# Writes one line per run: round variant file milliseconds exit_code. Leaves variant B in place.
out_dir=$1; rounds=$2; variant_a=$3; variant_b=$4
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.." || exit 1
mkdir -p "$out_dir"
log="$out_dir/compare_variants.txt"
run_variant() {
  cp "$1"/*.lean Bias/
  lake build > "$out_dir/last_build.txt" 2>&1 || { echo "$round $1 build_failed" >> "$log"; return; }
  for file in Losses FourthMoment BiasFormula Bootstrap; do
    start=$(date +%s%N)
    lake env lean "Bias/$file.lean" > "$out_dir/last_output.txt" 2>&1
    code=$?
    end=$(date +%s%N)
    echo "$round $(basename "$1") $file $(( (end - start) / 1000000 )) $code" >> "$log"
  done
}
for round in $(seq 1 "$rounds"); do
  if [ $((round % 2)) -eq 1 ]; then run_variant "$variant_a"; run_variant "$variant_b"
  else run_variant "$variant_b"; run_variant "$variant_a"; fi
done
cp "$variant_b"/*.lean Bias/
lake build > "$out_dir/last_build.txt" 2>&1
echo done >> "$log"
