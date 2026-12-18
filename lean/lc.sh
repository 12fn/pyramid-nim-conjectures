#!/bin/bash
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
# usage: lc.sh PyrNim/Foo.lean [--olean]
# Checks one file against the read-only Mathlib checkout; with --olean also writes olean/PyrNim/Foo.olean.
# Imports this directory's oleans (olean/). Extra lean flags via LCFLAGS.
L=$(cd "$(dirname "$0")/." && pwd)
F=$1
cd ${FC} || exit 1
if [ "$2" == "--olean" ]; then
  O=$L/olean/${F%.lean}.olean; mkdir -p $(dirname $O)
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:\$LEAN_PATH nice lean $LCFLAGS --root=$L -o $O.tmp $L/$F && mv $O.tmp $O"
else
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:\$LEAN_PATH nice lean $LCFLAGS --root=$L $L/$F"
fi
