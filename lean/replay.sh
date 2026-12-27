#!/bin/sh
# Replays the compiled proofs with the Lean kernel, by `leanchecker` (formerly lean4checker). It is part of the Lean toolchain, so its
# version is the one in `lean-toolchain`. This finds declarations that got into the compiled files without passing the kernel.
# Run `lake build` first; check.sh does. Only compiled modules are replayed; check.sh tests that every source file is built.
#   ./replay.sh           Lean4k and every compiled module under it, each on top of its compiled imports (so Mathlib is not replayed)
#   ./replay.sh --fresh   the final environment from nothing: Lean4k and all its imports, with Mathlib and Lean's library (about 12 minutes, 10 GB)
# `leanchecker` itself finds the modules among the compiled files, by the name of the root. No list of module names goes through the shell: an earlier
# version passed one through `xargs`, which drops quote characters, and its list did not have the root module.
# One process, which replays JOBS modules at a time (default 2, about 7 GB of memory; about 3.5 GB for each job). Without a limit it would take one
# job for each core. On 4 cores this takes about one minute.
# `leanchecker` reads the compiled terms as they are, with their cached data (a hash, "has a level parameter", …), and the kernel believes these. So it
# does not find a module that was built to carry wrong ones, and a proof of False passes it (control/Forge.lean). judge.sh computes them again.
cd "$(dirname "$0")" || exit 1
export LC_ALL=C
if [ "$1" = --fresh ]; then
  lake env leanchecker --fresh Lean4k || { echo "replay failed"; exit 1; }
  echo "replayed from an empty environment: Lean4k and all its imports"; exit 0
fi
LEAN_NUM_THREADS="${JOBS:-2}" lake env leanchecker Lean4k || { echo "replay failed"; exit 1; }
echo "replayed: Lean4k and every compiled module under it"
