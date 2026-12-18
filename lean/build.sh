#!/bin/bash
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
# Full rebuild from source of the Pyramid Nim development (n = 14).
#   1. compile and run the (untrusted) generator gen/mkdata.cpp -> data/B00.bin .. B19.bin
#   2. compile every Lean module, in dependency order, into olean/ (kernel checks included)
#   3. print the axioms of the main theorems (from PyrNim/Main.lean)
# Peak memory: about 21 GB (each PyrNim/CheckNN.lean, run one at a time). Uses one core.
set -euo pipefail
cd "$(dirname "$0")"
L=$(pwd)
# point the data loader at this checkout's data/ directory (Data.lean is committed with
# "<repo>/lean/data/..." placeholders; they are restored when this script exits)
restore_data_paths() {
  sed -i -E "s#\"[^\"]*/data/(B[0-9]+\\.bin)\"#\"<repo>/lean/data/\\1\"#" "$L/PyrNim/Data.lean"
}
trap restore_data_paths EXIT
sed -i -E "s#\"[^\"]*/data/(B[0-9]+\\.bin)\"#\"$L/data/\\1\"#" PyrNim/Data.lean
start=$(date +%s)
mkdir -p data
g++ -O2 -o gen/mkdata gen/mkdata.cpp
(cd gen && ./mkdata 14 ../data)
rm -rf olean
mods="Load Data Code Game Pyramid Moves Sound CheckCover"
for v in $(seq -w 0 19); do mods="$mods Check$v"; done
mods="$mods Main"
for m in $mods; do
  t0=$(date +%s)
  ./lc.sh PyrNim/$m.lean --olean
  echo "built PyrNim.$m ($(( $(date +%s) - t0 )) s)"
done
# forbidden-construct scan of the Lean sources
if grep -nE '\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\b' PyrNim/*.lean; then
  echo "FORBIDDEN CONSTRUCT FOUND"; exit 1
fi
echo "forbidden-construct scan: clean"
# independent replay of every PyrNim declaration through the kernel (leanchecker), one module at a
# time (all at once, leanchecker checks the CheckNN modules in parallel and needs > 100 GB)
if [ "${REPLAY:-1}" == "1" ]; then
  t0=$(date +%s)
  for f in PyrNim/*.lean; do
    m=PyrNim.$(basename $f .lean)
    (cd ${FC} &&
     PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH lake env bash -c \
       "LEAN_PATH=$L/olean:\$LEAN_PATH nice leanchecker $m")
    echo "leanchecker replay $m: OK"
  done
  echo "leanchecker replay of all PyrNim modules: OK ($(( $(date +%s) - t0 )) s)"
fi
echo "total $(( $(date +%s) - start )) s"
