#!/bin/sh
# ./check.sh            the final check: frozen files, build, no `sorry`, no escape hatches, only the three standard axioms,
#                       and a replay of all proofs of this project by the kernel (replay.sh)
# ./check.sh --wip      the same without the replay, but `sorry` is allowed and counted
# ./check.sh --wip --replay   with the replay
# ./check.sh --fresh    the final check, and the replay starts from an empty environment, so it includes Mathlib (slow)
cd "$(dirname "$0")" || exit 1
fail() { echo "FAILED: $1"; exit 1; }
wip=; replay=; fresh=
for a in "$@"; do case $a in
  --wip) wip=1 ;; --replay) replay=1 ;; --fresh) fresh=--fresh; replay=1 ;; *) fail "unknown option $a" ;;
esac; done
[ -z "$wip" ] && replay=1

# 1. the frozen files
if command -v sha256sum >/dev/null; then sha() { sha256sum "$@"; }; else sha() { shasum -a 256 "$@"; }; fi
for f in Lean4k/Model.lean Lean4k/Statement.lean Axioms.lean; do
  want=$(awk -v f="$f" '$2 == f {print $1}' FROZEN.sha256)
  have=$(sha "$f" | cut -d' ' -f1)
  [ -n "$want" ] || fail "$f is not listed in FROZEN.sha256"
  [ "$want" = "$have" ] || fail "$f has changed (see FROZEN.sha256)"
  echo "$have  $f"
done

# 2. build, no `sorry`, no escape hatches
log=$(mktemp); trap 'rm -f "$log"' EXIT
lake build >"$log" 2>&1 || { tail -40 "$log"; fail "build"; }
if grep -rnE '\b(admit|native_decide|unsafe|implemented_by|extern|opaque|csimp|ofReduceBool|trustCompiler|debug\.skipKernelTC|run_cmd|run_meta|addDecl)\b|^ *(private |local |scoped |noncomputable |protected |@\[[^]]*\] *)*(axiom|macro|macro_rules|elab|elab_rules|syntax|notation|initialize)\b' \
  Lean4k Lean4k.lean; then fail "escape hatch found"; fi
n=$(grep -c 'declaration uses' "$log")
echo "declarations with sorry: $n"
if [ "$n" -ne 0 ]; then
  grep 'declaration uses' "$log" | sed 's/^warning: //' | cut -d: -f1 | sort | uniq -c
fi

# 3. the statement and its axioms
out=$(lake env lean Axioms.lean 2>&1); echo "$out"
if [ -z "$wip" ]; then
  echo "$out" | tr '\n' ' ' | tr -s ' ' | grep -qF "'EFX.target4' depends on axioms: [propext, Classical.choice, Quot.sound]" || fail "axioms"
  [ "$n" -eq 0 ] || fail "a declaration uses sorry"
fi

# 4. the replay
if [ -n "$replay" ]; then ./replay.sh $fresh || fail "replay"; fi
if [ -n "$wip" ]; then echo "OK (work in progress: sorry is allowed)"; else echo OK; fi
