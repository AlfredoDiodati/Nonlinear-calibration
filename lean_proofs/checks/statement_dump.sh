#!/bin/bash
# Prints the full statement (pp.all) and the axioms of every def and theorem in Bias/, so that
# a change meant to leave the theorems alone can be checked with cmp against a previous output.
# The list of declarations is read from the sources each time, so new theorems are included.
# Usage: statement_dump.sh [output_file], default out/lean_proofs/checks/statement_dump.txt.
cd "$(dirname "$0")/.." || exit 1
export PATH=$HOME/.elan/bin:$PATH
# A fixed collation keeps the order of files, and so of the output, the same on every machine.
export LC_ALL=C
output=${1:-../out/lean_proofs/checks/statement_dump.txt}
mkdir -p "$(dirname "$output")"
script="${output%.txt}.lean"
{
  echo "import Bias"
  echo "set_option pp.all true"
  grep -hoE "^(noncomputable )?def [A-Za-z0-9_']+" Bias/*.lean | awk '{print "#print Bias." $NF}'
  grep -hoE "^theorem [A-Za-z0-9_']+" Bias/*.lean \
    | awk '{print "#check @Bias." $2; print "#print axioms Bias." $2}'
} > "$script"
lake build Bias > /dev/null || { echo "build failed" >&2; exit 1; }
lake env lean "$script" > "$output" 2>&1
echo "declarations: $(grep -c '^#' "$script"), standard axioms only: $(grep -c 'depends on axioms: \[propext, Classical.choice.{u}, Quot.sound.{u}\]' "$output")"
