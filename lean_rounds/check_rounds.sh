#!/bin/sh
# ./check_rounds.sh           frozen files, build, no `sorry`, no escape hatches, only the three standard axioms for EFX.target4,
#                             EFX.target4_rounds and EFX.target4_rounds_cubic, and a replay of all proofs of this project by the kernel (replay.sh)
# ./check_rounds.sh --quick   the same without the replay; does not end in OK
# JOBS=3 ./check_rounds.sh    three replay processes at a time (default 2, up to 3 GB each)
cd "$(dirname "$0")" || exit 1
fail() { echo "FAILED: $1"; exit 1; }
quick=
for a in "$@"; do case $a in --quick) quick=1 ;; *) fail "unknown option $a" ;; esac; done

# 1. the frozen files, by the hashes of the release
if command -v sha256sum >/dev/null; then sha() { sha256sum "$@"; }; else sha() { shasum -a 256 "$@"; }; fi
if [ -f ../lean/FROZEN.sha256 ]; then
  cmp -s FROZEN.sha256 ../lean/FROZEN.sha256 || fail "FROZEN.sha256 differs from the one in ../lean"
fi
for f in Lean4k/Model.lean Lean4k/Statement.lean Axioms.lean; do
  want=$(awk -v f="$f" '$2 == f {print $1}' FROZEN.sha256)
  have=$(sha "$f" | cut -d' ' -f1)
  [ -n "$want" ] || fail "$f is not listed in FROZEN.sha256"
  [ "$want" = "$have" ] || fail "$f has changed (see FROZEN.sha256)"
  echo "$have  $f"
done

# 2. every file is built; no `sorry`, no escape hatches
for m in $(find Lean4k -name '*.lean' | sed 's/\.lean$//; s#/#.#g'); do
  case $m in Lean4k.Main|Lean4k.Model|Lean4k.Core|Lean4k.Defs|Lean4k.Exch) ;;   # imported by the others
    *) grep -qx "import $m" Lean4k.lean || fail "$m is not imported by Lean4k.lean" ;;
  esac
done
log=$(mktemp); trap 'rm -f "$log"' EXIT
lake build >"$log" 2>&1 || { tail -40 "$log"; fail "build"; }
if grep -rnE '\b(admit|native_decide|unsafe|implemented_by|extern|opaque|csimp|ofReduceBool|trustCompiler|debug\.skipKernelTC|run_cmd|run_meta|addDecl)\b|^ *(private |local |scoped |noncomputable |protected |@\[[^]]*\] *)*(axiom|macro|macro_rules|elab|elab_rules|syntax|notation|initialize)\b' \
  Lean4k Lean4k.lean; then fail "escape hatch found"; fi
if grep -rnw sorry Lean4k Lean4k.lean; then fail "the word sorry occurs in a source file"; fi
n=$(grep -c 'declaration uses' "$log")
echo "declarations with sorry: $n"
[ "$n" -eq 0 ] || fail "a declaration uses sorry"

# 3. the statements and their axioms
out=$(lake env lean Axioms.lean 2>&1; lake env lean AxiomsRounds.lean 2>&1); echo "$out"
for t in EFX.target4 EFX.target4_rounds EFX.target4_rounds_cubic; do
  echo "$out" | tr '\n' ' ' | tr -s ' ' | grep -qF "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" || fail "axioms of $t"
done

# 4. the replay
if [ -n "$quick" ]; then echo "quick check passed (no replay)"; exit 0; fi
./replay.sh || fail "replay"
echo OK
