#!/usr/bin/env bash
# Run under lake env with the project dependencies available.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
toolchain=$(lean --print-prefix)
"$toolchain/bin/lean" --version
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
sha256sum LowerHalf.lean LowerHalf/*.lean Masks.lean Masks/*.lean Four.lean Four/*.lean assemble.py
python3 assemble.py > "$scratch/Erdos838.lean"
# Import Mathlib and its dependencies, never a previous build of this package.
old_path=${LEAN_PATH:-}
export LEAN_PATH="$scratch"
IFS=: read -ra paths <<< "$old_path"
for loc in "${paths[@]}"; do
  if [[ -d "$loc" ]]; then
    loc=$(cd "$loc" && pwd)
    if [[ "$loc" != "$here" && "$loc" != "$here/.lake/build/lib/lean" ]]; then
      LEAN_PATH="$LEAN_PATH:$loc"
    fi
  fi
done
export LEAN_NUM_THREADS=1
cd "$scratch"
sha256sum Erdos838.lean
"$toolchain/bin/lean" -j1 -DwarningAsError=true Erdos838.lean -o Erdos838.olean | tee report
for name in minimum_attained integer_upper upper not_half Masks.integer_upper Masks.upper Masks.coefficient \
    Four.integer_upper Four.upper Four.coefficient; do
  grep -Fqx "'LowerHalf.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" report
done
"$toolchain/bin/leanchecker" -v Erdos838
printf 'PASS 34 proof modules, three entry points, ten axiom checks and kernel replay\n'
