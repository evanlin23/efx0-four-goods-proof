#!/bin/sh
# Sets up a fresh container: Lean 4.34.0 in /opt/lean (if `lake` is missing) and the part of the Mathlib cache that is used.
# About one minute. Afterwards: export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH
set -e
cd "$(dirname "$0")"
V=4.34.0
L=${LEAN_DIR:-/opt/lean}
export PATH=$L/lean-$V-linux/bin:$PATH
if ! command -v lake >/dev/null; then
  mkdir -p "$L"
  T=$(mktemp -d)
  curl -fsSL -o "$T/lean.zip" "https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.zip"
  unzip -q "$T/lean.zip" -d "$L"
  rm -rf "$T"
fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get Mathlib.Tactic Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Pi \
  Mathlib.Combinatorics.Colex Mathlib.Data.Prod.Lex Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Card \
  Mathlib.GroupTheory.DivisibleHull Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup \
  Mathlib.GroupTheory.MonoidLocalization.Order Mathlib.LinearAlgebra.Dual.Lemmas Mathlib.Basic.Real.Basic
lake --version
