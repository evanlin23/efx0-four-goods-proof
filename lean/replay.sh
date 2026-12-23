#!/bin/sh
# Replays the compiled proofs with the Lean kernel, by `leanchecker` (formerly lean4checker). It is part of the Lean toolchain, so its
# version is the one in `lean-toolchain`. This finds declarations that got into the compiled files without passing the kernel.
# Run `lake build` first; check.sh does.
#   ./replay.sh           every module of this project, each on top of its compiled imports (so Mathlib is not replayed)
#   ./replay.sh --fresh   the final environment from nothing: the modules imported by Lean4k.Statement, with Mathlib and Lean's library (about 12 minutes, 10 GB)
# One process per module, since the memory of a process grows with the number of modules. JOBS processes at a time (default 2, up to 3 GB each).
cd "$(dirname "$0")" || exit 1
export LC_ALL=C
if [ "$1" = --fresh ]; then
  lake env leanchecker --fresh Lean4k.Statement || { echo "replay failed"; exit 1; }
  echo "replayed from an empty environment: Lean4k.Statement and all its imports"; exit 0
fi
mods=$(find Lean4k -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
echo "$mods" | xargs -n 1 -P "${JOBS:-2}" sh -c 'lake env leanchecker "$1" || { echo "replay failed: $1"; exit 1; }' sh || exit 1
echo "replayed: $(echo "$mods" | wc -l | tr -d ' ') modules"
