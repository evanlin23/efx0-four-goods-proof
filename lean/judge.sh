#!/bin/sh
# The kernel judges the statements. `Judge.lean` loads `Spec` and `Lean4k`, computes again the cached data of the terms of the project's compiled
# files (see that file), replays every constant of that environment by the kernel from an empty one, and looks at the statements and axioms in the result; see that file. The replay by module (replay.sh) does not do this: it checks each module
# on top of its own imports, so two modules that each declare a theorem and prove it by the other's pass it.
# Run `lake build` and the test of the module names (Names.lean) first; check.sh does.
# Judge.lean runs in a new directory that holds only it and lean-toolchain, with plain `lean` and LEAN_PATH unset, so its own imports are the
# toolchain's. The search path of the project is an argument, which it uses to read the compiled files. It runs no code of the project.
# Mathlib and Lean's library are replayed too, so this takes several minutes and several GB of memory (see README.md).
cd "$(dirname "$0")" || exit 1
fail() { echo "judge failed"; exit 1; }
t=$(mktemp -d) || fail; trap 'rm -rf "$t"' EXIT
mkdir "$t/spec" "$t/run" && cp Judge.lean lean-toolchain "$t/run/" || fail
lake env lean --root=. -o "$t/spec/Spec.olean" Spec.lean || fail
path=$(lake env printenv LEAN_PATH) || fail
( cd "$t/run" && env -u LEAN_PATH -u LEAN_SYSROOT LEAN_ABORT_ON_PANIC=1 lean --run Judge.lean "$t/spec:$path" ) || fail
