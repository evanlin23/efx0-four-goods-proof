#!/bin/sh
# ./check.sh           frozen files, build, no `sorry`, no escape hatches, no instances or notation outside the frozen files, only the three
#                      standard axioms for the five theorems, the five statements against Spec.lean, controls that have to fail, and a replay
#                      of all proofs of this project by the kernel (replay.sh)
# ./check.sh --quick   the same without the replay of the project; does not end in OK
# JOBS=4 ./check.sh    four replay processes at a time (default 2, up to 3 GB each)
cd "$(dirname "$0")" || exit 1
fail() { echo "FAILED: $1"; exit 1; }
quick=
for a in "$@"; do case $a in --quick) quick=1 ;; *) fail "unknown option $a" ;; esac; done
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT

# 1. the frozen files: the statements, the files with the definitions that they use, and the files that this script trusts. The hashes of Model,
#    Statement and Axioms are those of the first release. Nothing protects this script and FROZEN.sha256 themselves, so read them.
if command -v sha256sum >/dev/null; then sha() { sha256sum "$@"; }; else sha() { shasum -a 256 "$@"; }; fi
frozen() { [ "$(awk -v f="$1" '$2 == f {print $1}' FROZEN.sha256)" = "$(sha "$2" | cut -d' ' -f1)" ]; }
sources="Lean4k/Model.lean Lean4k/Statement.lean Lean4k/ModelReal.lean Lean4k/StatementReal.lean Lean4k/StatementRounds.lean
  Lean4k/Reduction/Core.lean Lean4k/States/Basic.lean"
for f in $sources Spec.lean Axioms.lean replay.sh control/Axiom.lean control/Fake.lean control/Skip.lean control/A10.lean control/A11.lean \
    lakefile.toml lake-manifest.json lean-toolchain; do
  frozen "$f" "$f" || fail "$f has changed (see FROZEN.sha256)"
  echo "frozen: $f"
done

# 2. the build; every file is built; no `sorry`, no escape hatches
lake build >"$tmp/log" 2>&1 || { tail -40 "$tmp/log"; fail "build"; }
mods=$(find Lean4k -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
for m in $mods; do
  f=$(echo "$m" | tr . /)
  [ -f ".lake/build/lib/lean/$f.olean" ] || fail "$m is not built"
  grep -rqx "import $m" Lean4k Lean4k.lean || fail "$m is not imported"
done
hatch='\b(admit|native_decide|unsafe|implemented_by|extern|opaque|csimp|ofReduceBool|trustCompiler|debug\.|run_cmd|run_meta|addDecl)\b|\b(axiom|macro|macro_rules|elab|elab_rules|syntax|notation|initialize)\b|#eval'
if grep -rnE "$hatch" Lean4k Lean4k.lean; then fail "escape hatch found"; fi
if grep -rnw sorry Lean4k Lean4k.lean; then fail "the word sorry occurs in a source file"; fi
if grep -q 'declaration uses' "$tmp/log"; then fail "a declaration uses sorry"; fi
echo "built: $(echo "$mods" | wc -l | tr -d ' ') modules, no sorry, no escape hatches"
# No instance, attribute or notation in a source file that is not frozen. Such a declaration can change how a later file is read, a
# statement or the Match.lean below. Comments are removed first. The one attribute that is allowed is `@[ext]`.
decl='\b(instance|default_instance|attribute|deriving|unif_hint|notation|notation3|syntax|declare_syntax_cat|infix|infixl|infixr|prefix|postfix)\b|@\['
# code FILE...: the lines of the files without comments, as FILE:LINE:CODE
code() { awk '
  FNR == 1 { depth = 0; str = 0 }
  { out = ""; i = 1
    while (i <= length($0)) {
      c = substr($0, i, 1); two = substr($0, i, 2)
      if (depth > 0) { if (two == "/-") { depth++; i += 2 } else if (two == "-/") { depth--; i += 2 } else i++; continue }
      if (str) { if (c == "\\") { out = out two; i += 2; continue }; if (c == "\"") str = 0; out = out c; i++; continue }
      if (two == "/-") { depth = 1; out = out " "; i += 2; continue }
      if (two == "--") break
      if (substr($0, i, 3) == "\047\"\047") { out = out substr($0, i, 3); i += 3; continue }
      if (c == "\"") str = 1
      out = out c; i++
    }
    print FILENAME ":" FNR ":" out }' "$@"; }
# declared DIR: prints the forbidden declarations of the sources in DIR; succeeds if there is one
declared() {
  ( cd "$1" || exit 1
    files=$(find Lean4k Lean4k.lean -name '*.lean' | sort)
    for f in $sources; do files=$(echo "$files" | grep -vx "$f"); done
    code $files | sed 's/@\[ext\]//g' | grep -E "$decl" )
}
if declared .; then fail "an instance, attribute or notation outside the frozen files"; fi
echo "declarations: no instance, attribute or notation outside the frozen files"

# 3. the statements and their axioms. This script writes the queries itself, so no file of the project decides what is printed.
#    std FILE THEOREM: FILE has exactly one line on the axioms of THEOREM, and it names the three standard axioms.
std() {
  tr '\n' ' ' <"$1" | tr -s ' ' | sed "s/'EFX/\n'EFX/g" | grep -F "'$2' depends on axioms" >"$tmp/line"
  [ "$(wc -l <"$tmp/line" | tr -d ' ')" = 1 ] && grep -qF "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/line"
}
# sweep MODULE FILE: writes to FILE a query that fails if a module MODULE or MODULE.* declares an axiom
sweep() { cat >"$2" <<EOF
import Lean
import $1
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (c, info) in env.constants.map₁.toList do
    let some k := env.getModuleIdxFor? c | continue
    if (env.header.moduleNames[k.toNat]!).getRoot != \`$1 then continue
    n := n + 1
    if info matches .axiomInfo _ then throwError "axiom {c}"
  if n == 0 then throwError "no constants"
  logInfo m!"swept: {n} constants, no axiom among them"
EOF
}
thms="EFX.target4 EFX.target4_ordered EFX.target4_real EFX.target4_rounds EFX.target4_reduction"
{ echo "import Lean4k"; for t in $thms; do echo "#check @$t"; echo "#print axioms $t"; done; } >"$tmp/Query.lean"
lake env lean Axioms.lean >"$tmp/ax0" 2>&1 || { cat "$tmp/ax0"; fail "Axioms.lean"; }
std "$tmp/ax0" EFX.target4 || fail "axioms of EFX.target4 (Axioms.lean)"
lake env lean "$tmp/Query.lean" >"$tmp/ax" 2>&1 || { cat "$tmp/ax"; fail "the query of the axioms"; }
cat "$tmp/ax"
for t in $thms; do std "$tmp/ax" "$t" || fail "axioms of $t"; done
sweep Lean4k "$tmp/Sweep.lean"
lake env lean "$tmp/Sweep.lean" >"$tmp/sw" 2>&1 || { cat "$tmp/sw"; fail "an axiom is declared in the project"; }
grep -o 'swept: .*' "$tmp/sw" || fail "the sweep"

# 4. the statements against Spec.lean, which imports only Mathlib and frozen files. This script writes Match.lean itself.
cat >"$tmp/Match.lean" <<EOF
import Spec
import Lean4k
universe u
example : Spec.T4 := @EFX.target4
example : Spec.Ordered.{u} := @EFX.target4_ordered
example : Spec.Re := @EFX.target4_real
example : Spec.Rounds := @EFX.target4_rounds
example : Spec.Reduction := @EFX.target4_reduction
EOF
# match_spec DIR NAME: compiles DIR/Spec.lean and then Match.lean against the build in DIR, in the new directory $tmp/NAME
match_spec() {
  mkdir "$tmp/$2" && cp "$tmp/Match.lean" "$tmp/$2/" &&
  ( cd "$1" && lake env lean --root=. -o "$tmp/$2/Spec.olean" Spec.lean &&
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$1/Match.lean"' sh "$tmp/$2" )
}
match_spec . spec >"$tmp/match" 2>&1 || { cat "$tmp/match"; fail "a statement differs from Spec.lean"; }
for t in $thms; do echo "statement: $t is as in Spec.lean"; done

# 5. the controls: each test has to reject a bad input
{ cat Lean4k/Model.lean; echo; } >"$tmp/Model.lean"
frozen Lean4k/Model.lean "$tmp/Model.lean" && fail "control: a changed Model.lean passes the test of the hashes"
echo "control: a changed Model.lean is rejected"
lake env lean control/Axiom.lean >"$tmp/c1" 2>&1 || { cat "$tmp/c1"; fail "control/Axiom.lean does not compile"; }
std "$tmp/c1" EFX.control_axiom && fail "control: a theorem from a new axiom passes"
grep -q "EFX.control_axiom.*EFX.cheat" "$tmp/c1" || fail "control: unexpected output for control/Axiom.lean"
echo "control: a theorem from a new axiom is rejected"
lake env lean -o "$tmp/Fake.olean" control/Fake.lean >"$tmp/c4" 2>&1 || { cat "$tmp/c4"; fail "control/Fake.lean does not compile"; }
grep -qF "'EFX.control_fake' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/c4" || fail "control: no forged line in the output"
std "$tmp/c4" EFX.control_fake && fail "control: a forged line on the axioms passes"
echo "control: a forged line on the axioms is rejected"
sweep Fake "$tmp/Sweep2.lean"
if lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1" lean "$1/Sweep2.lean"' sh "$tmp" >"$tmp/c5" 2>&1; then fail "control: a hidden axiom passes the sweep"; fi
grep -q 'axiom EFX.hidden' "$tmp/c5" || { cat "$tmp/c5"; fail "control: unexpected output of the sweep"; }
echo "control: a hidden axiom is found in the compiled module"
lake env lean -o "$tmp/Skip.olean" control/Skip.lean >"$tmp/c2" 2>&1 || { cat "$tmp/c2"; fail "control/Skip.lean does not compile"; }
if lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1" leanchecker Skip' sh "$tmp" >"$tmp/c3" 2>&1; then fail "control: a proof that the kernel has not seen passes the replay"; fi
grep -q control_skip "$tmp/c3" || { cat "$tmp/c3"; fail "control: unexpected output of leanchecker"; }
echo "control: a proof that the kernel has not seen is rejected"

# attack NAME FILE SED SPEC: on a copy of the project, edits FILE by SED and appends control/NAME.lean. The copy builds, and both the
# spec match (at Spec.SPEC) and the search for declarations have to reject it.
attack() {
  d="$tmp/$1"; mkdir -p "$d/.lake" || fail "control $1: no copy"
  cp -R Lean4k Lean4k.lean Spec.lean lakefile.toml lake-manifest.json lean-toolchain "$d/"
  cp -R .lake/build "$d/.lake/"; ln -s "$PWD/.lake/packages" "$d/.lake/packages"
  sed "$3" "$2" >"$d/$2"; cat "control/$1.lean" >>"$d/$2"
  (cd "$d" && lake build) >"$tmp/c6" 2>&1 || { tail -40 "$tmp/c6"; fail "control $1: the copy does not build"; }
  if match_spec "$d" "spec-$1" >"$tmp/c7" 2>&1; then fail "control $1: a changed statement passes the spec"; fi
  grep -qi 'type mismatch' "$tmp/c7" && grep -qx " *Spec\.$4" "$tmp/c7" || { cat "$tmp/c7"; fail "control $1: unexpected output"; }
  declared "$d" >"$tmp/c8" && grep -q "$2:.*instance" "$tmp/c8" || fail "control $1: the instance is not found"
  echo "control: an instance that changes a numeral is rejected ($1, Spec.$4)"
}
attack A10 Lean4k/Algorithm/Rounds.lean 's/^theorem run_lt /theorem run_lt0 /; s/I\.run_lt _ s h/I.run_lt0 _ s h/' Rounds
attack A11 Lean4k/Main.lean 's/^theorem atMost4_of /theorem atMost4_of0 /; s/^theorem main /theorem main0 /; s/I\.v (atMost4_of I h)/I.v (atMost4_of0 I h)/' T4

# 6. the replay
if [ -n "$quick" ]; then echo "quick check passed (no replay)"; exit 0; fi
./replay.sh || fail "replay"
echo OK
