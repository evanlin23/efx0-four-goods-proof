#!/bin/sh
# ./check.sh           no lakefile.lean, symbolic link or package override; frozen files; a build from nothing; plain module names (Names.lean); no odd file name, no `sorry`, no escape hatches; the six
#                      statements and their axioms in the compiled environment (Verify.lean), and a kernel judgment of all of it from an empty environment (judge.sh); controls that have to fail; and a replay of all proofs
#                      of this project by the kernel (replay.sh)
# ./check.sh --quick   the same without the two kernel replays, judge.sh and replay.sh (the controls still run them on copies);
#                      does not end in OK
# On 4 cores the full check takes about an hour.
# JOBS=1 ./check.sh    the replay with one job (default 2; about 3.5 GB of memory for each job)
# The module names are tested right after the build (Names.lean), and judge.sh judges the statements in what the kernel builds from them.
# The script deletes .lake/build first, so it must not run twice at the same time in one directory, and nothing else may build here meanwhile.
# The option --no-controls stops before judge.sh, the controls and the replay. The controls use it to run this script on a copy of the project.
cd "$(dirname "$0")" || exit 1
fail() { echo "FAILED: $1"; exit 1; }
quick= nocontrols=
for a in "$@"; do case $a in --quick) quick=1 ;; --no-controls) nocontrols=1 ;; *) fail "unknown option $a" ;; esac; done
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT

# 0. the tree. `lake` prefers a lakefile.lean to the hashed lakefile.toml, and reads .lake/package-overrides.json, which can move a dependency to
#    other sources. `find` and `grep -r` below do not follow symbolic links, and `lake` does. .lake/packages (the downloads) is not looked into.
# tree DIR: DIR has none of the three
tree() {
  found=$(cd "$1" && find . -path ./.lake/packages -prune -o \( -type l -o -iname lakefile.lean -o -iname package-overrides.json \) -print) ||
    fail "cannot list $1"
  [ -z "$found" ] && return
  echo "$found" | while read -r f; do
    if [ -L "$1/$f" ]; then echo "FAILED: a symbolic link in the tree: $1/$f"
    else case $f in *.[lL][eE][aA][nN]) echo "FAILED: a lakefile.lean: $1/$f" ;; *) echo "FAILED: a package-overrides.json: $1/$f" ;; esac; fi
  done
  exit 1
}
tree .
echo "tree: no lakefile.lean, symbolic link or package override"

# 1. the frozen files: the statements, the files with the definitions that they use, and the files that this script trusts. Nothing protects this
#    script and FROZEN.sha256 themselves, so read them.
if command -v sha256sum >/dev/null; then sha() { sha256sum "$@"; }; else sha() { shasum -a 256 "$@"; }; fi
frozen() { [ "$(awk -v f="$1" '$2 == f {print $1}' FROZEN.sha256)" = "$(sha "$2" | cut -d' ' -f1)" ]; }
sources="Lean4k/Model.lean Lean4k/Statement.lean Lean4k/ModelReal.lean Lean4k/StatementReal.lean Lean4k/StatementRounds.lean Lean4k/StatementRuntime.lean
  Lean4k/Reduction/Core.lean Lean4k/States/Basic.lean Lean4k/Key/Defs.lean
  Lean4k/Run/Timed.lean Lean4k/Run/Tests.lean Lean4k/Run/Search.lean Lean4k/Run/Solve.lean"
checked="$sources Spec.lean Verify.lean Axioms.lean replay.sh Names.lean Judge.lean judge.sh
  control/Swap.lean control/SwapRounds.lean
  control/Evil.lean control/CircleStandX.lean control/CircleStandY.lean control/CircleX.lean control/CircleY.lean control/Axiom.lean control/Fake.lean control/Skip.lean control/Unseen.lean control/A10.lean control/A11.lean control/A12.lean
  control/Shadow.lean control/RunElab.lean control/Forge.lean control/Hidden.lean control/OtherSources.lakefile lakefile.toml lake-manifest.json lean-toolchain"
hashes() { for f in $checked; do frozen "$f" "$f" || fail "$f has changed (see FROZEN.sha256)"; done; }
hashes
for f in $checked; do echo "frozen: $f"; done

# 2. the build, from nothing: a compiled file that is already there is not trusted, since `lake` does not notice a replaced .olean. Then every file
#    is built; no `sorry`, no escape hatches. The hashes are compared again, since a build runs code of the project.
rm -rf .lake/build || fail "cannot delete .lake/build"
lake build >"$tmp/log" 2>&1 || { tail -40 "$tmp/log"; fail "build"; }
hashes
# the module names, by Names.lean (frozen), before anything of the project is compiled or run again; see that file. It runs with plain `lean`, not
# `lake env lean`, in a new directory that has only Names.lean and lean-toolchain, with LEAN_PATH unset, so its `import Lean` cannot find a file
# of the project. The search path of the project is an argument, which it uses to read the compiled files.
mkdir "$tmp/names" && cp Names.lean lean-toolchain "$tmp/names/" || fail "cannot set up the test of the module names"
path=$(lake env printenv LEAN_PATH) || fail "lake env"
( cd "$tmp/names" && env -u LEAN_PATH -u LEAN_SYSROOT lean --run Names.lean "$path" Lean4k ) || fail "the test of the module names"
# the names of the source files and directories: only A-Z a-z 0-9 _ . -
odd=$(LC_ALL=C find Lean4k -name '*[!A-Za-z0-9_.-]*') || fail "cannot list the sources"
[ -z "$odd" ] || fail "an unexpected file name: $odd"
mods=$(find Lean4k -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
for m in $mods; do
  f=$(echo "$m" | tr . /)
  [ -f ".lake/build/lib/lean/$f.olean" ] || fail "$m is not built"
  grep -rqx "import $m" Lean4k Lean4k.lean || fail "$m is not imported"
done
# The word search is a help for the reader; what finds a proof that the kernel has not seen is the replay, and what finds a wrong cached word in a
# compiled file is judge.sh. A word is found wherever it stands, also inside a longer one: Lean reads 0run_elab as the numeral 0 and the command
# run_elab. Three exceptions, for the source files: `axioms` (as in #print axioms) and `axiom.` at the end of a sentence are not `axiom`, and
# `elabo…` (as in elaboration) is not `elab`.
hatch='admit|native_decide|unsafe|implemented_by|extern|opaque|csimp|ofReduceBool|trustCompiler|debug\.|skipKernelTC|run_cmd|run_meta|run_elab|run_tac|by_elab'
hatch="$hatch"'|addDecl|addAndCompile|partial|Environment|setEnv|modifyEnv|getEnv|doCheck|Declaration|Elab|priority|default_instance|macro|syntax'
hatch="$hatch"'|notation|initialize|#eval|elab([^o]|$)|axiom([^s.]|\.[^[:space:]]|$)|import[[:space:]]+(all[[:space:]]+)?(«)?Lean($|[^A-Za-z0-9_])|import[[:space:]]*$'
if grep -rnE "$hatch" Lean4k Lean4k.lean; then fail "escape hatch found"; fi
if grep -rn sorry Lean4k Lean4k.lean; then fail "the word sorry occurs in a source file"; fi
if grep -q 'declaration uses' "$tmp/log"; then fail "a declaration uses sorry"; fi
echo "built: $(echo "$mods" | wc -l | tr -d ' ') modules, no sorry, no escape hatches"

# 3. the statements and their axioms, by Verify.lean (frozen), in the compiled environment. It loads no instance, elaborator, macro or notation of
#    the project, and nothing is elaborated with a proof file in scope. Spec.lean imports only Mathlib and frozen files.
verify="$PWD/Verify.lean"
# spec DIR NAME: compiles DIR/Spec.lean against the build in DIR, into the new directory $tmp/NAME
spec() { mkdir "$tmp/$2" && ( cd "$1" && lake env lean --root=. -o "$tmp/$2/Spec.olean" Spec.lean ); }
# kernel DIR OLEANS ARG...: runs Verify.lean in the project DIR, with the directory OLEANS before the project's own compiled files
kernel() {
  ( cd "$1" || exit 1; o=$2; shift 2
    lake env sh -c 'o=$1; shift; LEAN_PATH="$o:$LEAN_PATH" lean --run "$@"' sh "$o" "$verify" "$@" )
}
spec . spec >"$tmp/spec.log" 2>&1 || { cat "$tmp/spec.log"; fail "Spec.lean does not compile"; }
kernel . "$tmp/spec" || fail "the kernel check of the statements and axioms (the reason is above)"
if [ -n "$nocontrols" ]; then echo "the checks before the controls passed (no judge, no controls, no replay)"; exit 0; fi

# 3b. the statements and axioms again, in the environment that the kernel builds from the compiled files (judge.sh and Judge.lean, frozen)
if [ -z "$quick" ]; then ./judge.sh || fail "judge"; fi

# 4. the controls: each test has to reject a bad input
{ cat Lean4k/Model.lean; echo; } >"$tmp/Model.lean"
frozen Lean4k/Model.lean "$tmp/Model.lean" && fail "control: a changed Model.lean passes the test of the hashes"
echo "control: a changed Model.lean is rejected"
# the word search finds a word that stands after a digit or a name
for w in 0run_elab x.run_elab 0by_elab 0unsafe 1.5addDecl 0axiom 0macro 0elab 0sorry; do
  echo "def x := $w" | grep -qE "$hatch|sorry" || fail "control: the word search misses $w"
done
echo "control: a keyword after a digit is found by the word search"
# refused MESSAGE ARG...: Verify.lean, run on a control module in $tmp with ARG, fails with MESSAGE
refused() {
  m=$1; shift
  if kernel . "$tmp" "$@" >"$tmp/c" 2>&1; then fail "control: $* passes"; fi
  grep -qF "$m" "$tmp/c" || { cat "$tmp/c"; fail "control: unexpected output of Verify.lean $*"; }
}
lake env lean -o "$tmp/Axiom.olean" control/Axiom.lean >"$tmp/c1" 2>&1 || { cat "$tmp/c1"; fail "control/Axiom.lean does not compile"; }
refused "axioms of EFX.control_axiom: [EFX.cheat]" axioms Axiom EFX.control_axiom
echo "control: a theorem from a new axiom is rejected"
lake env lean -o "$tmp/Fake.olean" control/Fake.lean >"$tmp/c4" 2>&1 || { cat "$tmp/c4"; fail "control/Fake.lean does not compile"; }
grep -qF "'EFX.control_fake' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/c4" || fail "control: no forged line in the output"
refused "axioms of EFX.control_fake: [EFX.hidden]" axioms Fake EFX.control_fake
echo "control: a forged line on the axioms is rejected"
refused "declares the axiom EFX.hidden" sweep Fake
echo "control: a hidden axiom is found in the compiled module"
lake env lean -o "$tmp/Skip.olean" control/Skip.lean >"$tmp/c2" 2>&1 || { cat "$tmp/c2"; fail "control/Skip.lean does not compile"; }
if lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1" leanchecker Skip' sh "$tmp" >"$tmp/c3" 2>&1; then fail "control: a proof that the kernel has not seen passes the replay"; fi
grep -q control_skip "$tmp/c3" || { cat "$tmp/c3"; fail "control: unexpected output of leanchecker"; }
echo "control: a proof that the kernel has not seen is rejected"

# whole DIR DEST: copies everything in DIR except .lake into DEST, names that start with a dot included
whole() {
  for f in "$1"/* "$1"/.[!.]* "$1"/..?*; do
    case ${f##*/} in .lake) continue ;; esac
    [ -e "$f" ] || continue
    cp -R "$f" "$2/" || return 1
  done
}
# fresh NAME: a copy of the project without .lake, in $tmp/NAME, with a link to the downloads; sets d
fresh() {
  d="$tmp/$1"; mkdir -p "$d/.lake" || fail "control $1: no copy"
  whole . "$d" || fail "control $1: no copy"
  ln -s "$PWD/.lake/packages" "$d/.lake/packages"
}
# built_copy NAME: like fresh, with the compiled files
built_copy() {
  fresh "$1"
  cp -R .lake/build "$d/.lake/" || fail "control $1: no copy"
}
# attack NAME FILE SED SPEC: on a copy of the project, edits FILE by SED and appends control/NAME.lean. The copy builds, and Verify.lean has to
# reject it at Spec.SPEC.
attack() {
  built_copy "$1"
  sed "$3" "$2" >"$d/$2"; cat "control/$1.lean" >>"$d/$2"
  (cd "$d" && lake build) >"$tmp/c6" 2>&1 || { tail -40 "$tmp/c6"; fail "control $1: the copy does not build"; }
  spec "$d" "spec-$1" >"$tmp/c7" 2>&1 || { cat "$tmp/c7"; fail "control $1: Spec.lean does not compile"; }
  if kernel "$d" "$tmp/spec-$1" >"$tmp/c8" 2>&1; then fail "control $1: a changed statement passes"; fi
  grep -q "does not have the statement Spec\.$4\$" "$tmp/c8" || { cat "$tmp/c8"; fail "control $1: unexpected output"; }
  echo "control: an instance that changes a numeral is rejected ($1, Spec.$4)"
}
attack A10 Lean4k/Key/Count.lean 's/^theorem rounds_lt /theorem rounds_lt0 /' Rounds
a11='s/^theorem atMost4_of /theorem atMost4_of0 /; s/^theorem main /theorem main0 /; s/I\.v (atMost4_of I h)/I.v (atMost4_of0 I h)/'
attack A11 Lean4k/Main.lean "$a11" T4
attack A12 Lean4k/Run/CostSolve.lean 's/^theorem solve_steps /theorem solve_steps0 /' Runtime

# attacks on this script: each runs `./check.sh --no-controls` on a changed copy of the project, and it has to fail for the reason given
# rejected NAME MESSAGE WHAT
rejected() {
  if (cd "$d" && ./check.sh --no-controls) >"$tmp/r-$1" 2>&1; then tail -20 "$tmp/r-$1"; fail "control $1: the copy passes"; fi
  grep -q "^FAILED: $2\|uncaught exception: $2" "$tmp/r-$1" || { tail -20 "$tmp/r-$1"; fail "control $1: the copy fails for another reason"; }
  echo "control: $3 is rejected ($1)"
}
main=Lean4k/Main.lean
# A: a lakefile.lean that builds other sources, in which a macro accepts the weakened statement
fresh A
cp control/OtherSources.lakefile "$d/lakefile.lean"; mkdir "$d/alt"; cp -R Lean4k Lean4k.lean "$d/alt/"
cat control/Shadow.lean control/Hidden.lean >>"$d/alt/$main"
rejected A "a lakefile.lean" "a lakefile.lean that builds other sources"
# B: a weakened statement, and an elaborator built by `run_elab`. Verify.lean, run by itself, has to reject the copy, and
#    ./check.sh stops at the word search before that
built_copy B
{ echo "import Lean.Elab.Command"; cat $main control/Shadow.lean control/RunElab.lean; } >"$d/$main"
(cd "$d" && lake build) >"$tmp/cB" 2>&1 || { tail -40 "$tmp/cB"; fail "control B: the copy does not build"; }
spec "$d" spec-B >"$tmp/cB1" 2>&1 || { cat "$tmp/cB1"; fail "control B: Spec.lean does not compile"; }
if kernel "$d" "$tmp/spec-B" >"$tmp/cB2" 2>&1; then fail "control B: the copy passes Verify.lean"; fi
grep -q "uncaught exception: EFX\.target4_reduction does not have the statement" "$tmp/cB2" || { cat "$tmp/cB2"; fail "control B: unexpected output"; }
echo "control: a weakened statement is rejected by Verify.lean, with an elaborator built by run_elab (B)"
rejected B "escape hatch found" "an elaborator built by run_elab, with a weakened statement,"
# C: a weakened statement, and a macro in a directory that is reached through a symbolic link
fresh C
mkdir "$d/hidden"; cp control/Hidden.lean "$d/hidden/Macro.lean"; ln -s ../hidden "$d/Lean4k/Hidden"
{ echo "import Lean4k.Hidden.Macro"; cat $main control/Shadow.lean; } >"$d/$main"
rejected C "a symbolic link" "a symbolic link to a directory with a macro"
# D: compiled files that differ from their sources. The copy has a weakened statement in its source and its build traces, and the compiled files of
#    the unchanged project. `lake build` keeps them; check.sh deletes them, so the source is what is judged.
fresh D
cat control/Shadow.lean >>"$d/$main"
(cd "$d" && lake build) >"$tmp/c9" 2>&1 || { tail -40 "$tmp/c9"; fail "control D: the copy does not build"; }
(cd .lake/build/lib/lean && find . -name '*.olean') | while read -r f; do cp ".lake/build/lib/lean/$f" "$d/.lake/build/lib/lean/$f" || exit 1; done ||
  fail "control D: cannot plant the compiled files"
(cd "$d" && lake build) >"$tmp/c9" 2>&1 || { tail -40 "$tmp/c9"; fail "control D: the planted copy does not build"; }
cmp -s .lake/build/lib/lean/Lean4k/Main.olean "$d/.lake/build/lib/lean/Lean4k/Main.olean" || fail "control D: lake rebuilt the planted file"
rejected D "EFX.target4_reduction does not have the statement" "a planted compiled file over a weakened source"
# «/-»: the instance of control A11 between two names that a reader of comments takes for the start and the end of one
fresh Guillemet
{ sed "$a11" $main; echo 'def «/-» := 0'; cat control/A11.lean; echo 'def «-/» := 0'; } >"$d/$main"
rejected Guillemet "EFX.target4 does not have the statement" "an instance between def «/-» and def «-/»"
# E: a package override, which `lake` would follow to other sources; with a capital, since some file systems ignore the case
fresh E
echo '{"schemaVersion": "1.2.0", "packages": []}' >"$d/.lake/Package-overrides.json"
rejected E "a package-overrides.json" "a .lake/Package-overrides.json"

# proofs that the kernel has not seen (control/Unseen.lean). The word search would find this spelling, so ./replay.sh is run by itself.
# unreplayed NAME MODULE WHAT: the copy builds, and its ./replay.sh has to fail at MODULE
unreplayed() {
  (cd "$d" && lake build) >"$tmp/c10-$1" 2>&1 || { tail -40 "$tmp/c10-$1"; fail "control $1: the copy does not build"; }
  if (cd "$d" && ./replay.sh) >"$tmp/r-$1" 2>&1; then tail -20 "$tmp/r-$1"; fail "control $1: the copy passes the replay"; fi
  grep -qxF "leanchecker found a problem in $2" "$tmp/r-$1" || { tail -20 "$tmp/r-$1"; fail "control $1: the replay fails for another reason"; }
  echo "control: $3 is rejected by the replay ($1)"
}
# Q: a module with quotes in its name, imported by Main.lean; `xargs` in an earlier replay.sh dropped the quotes. The replay rejects it, and so
# does the test of the file names, before the word search.
built_copy Quoted
cp control/Unseen.lean "$d/Lean4k/Main''.lean"
{ echo "import Lean4k.Main''"; cat $main; } >"$d/$main"
unreplayed Quoted "Lean4k.Main''" "a proof that the kernel has not seen, in a module with quotes in its name,"
rejected Quoted "an unexpected file name" "a module with quotes in its name"
# R: such a proof in the root module, which the list of an earlier replay.sh did not have
built_copy Root
cat control/Unseen.lean >>"$d/Lean4k.lean"
unreplayed Root Lean4k "a proof that the kernel has not seen, in the root module Lean4k.lean,"

# the holes of a second audit: a circle of two proofs, and a module outside the library
# gut FILE NAMES TERM: in FILE, replaces the proof `:= by ...` of each `theorem NAME`, NAME one of NAMES, by TERM; fails unless it finds each
gut() {
  awk -v names="$2" -v term="$3" '
    BEGIN { count = split(names, a, " "); for (i in a) want[a[i]] = 1 }
    skip { if ($0 !~ /^[^ \t]/) next; skip = 0 }
    $1 == "theorem" && ($2 in want) { head = 1 }
    head && / := by$/ { sub(/ := by$/, " :="); print; print "  " term; print ""; head = 0; skip = 1; done++; next }
    { print }
    END { exit done != count }' "$1" >"$tmp/gut" && cp "$tmp/gut" "$1"
}
# prepend FILE LINE...: puts the LINEs before the first line of FILE
prepend() {
  p=$1; shift
  { printf '%s\n' "$@"; cat "$p"; } >"$tmp/prepend" && cp "$tmp/prepend" "$p"
}
# circular NAMES: the copy in $d builds and passes Verify.lean, and its ./judge.sh fails at one of the NAMES (a pattern of grep -E)
circular() {
  (cd "$d" && lake build) >"$tmp/c11" 2>&1 || { tail -40 "$tmp/c11"; fail "control Circle: the copy does not build"; }
  spec "$d" spec-Circle >"$tmp/c12" 2>&1 || { cat "$tmp/c12"; fail "control Circle: Spec.lean does not compile"; }
  kernel "$d" "$tmp/spec-Circle" >"$tmp/c13" 2>&1 || { cat "$tmp/c13"; fail "control Circle: Verify.lean rejects the copy"; }
  if (cd "$d" && ./judge.sh) >"$tmp/r-Circle" 2>&1; then tail -20 "$tmp/r-Circle"; fail "control Circle: the copy passes the judge"; fi
  grep -qE "unknown constant '($1)'" "$tmp/r-Circle" && grep -qxF "judge failed" "$tmp/r-Circle" ||
    { tail -20 "$tmp/r-Circle"; fail "control Circle: the judge fails for another reason"; }
  echo "control: two theorems that prove each other are rejected by the judge (Circle)"
}
# A circle of two proofs (control/Circle*.lean) under the main theorem, whose own proof is removed. The test of the names and Verify.lean pass
# this copy, and the replay by module does not see it; ./judge.sh has to reject it.
built_copy Circle
mkdir "$d/Lean4k/ControlDup" && cp control/CircleStandX.lean "$d/Lean4k/ControlDup/Sx.lean" &&
  cp control/CircleStandY.lean "$d/Lean4k/ControlDup/Sy.lean" && cp control/CircleX.lean "$d/Lean4k/ControlDup/Px.lean" &&
  cp control/CircleY.lean "$d/Lean4k/ControlDup/Py.lean" || fail "control Circle: no copy"
gut "$d/$main" "main" EFX.control_x.elim || fail "control Circle: cannot remove the proof"
prepend "$d/$main" "import Lean4k.ControlDup.Sx" "import Lean4k.ControlDup.Sy" "import Lean4k.ControlDup.Px" "import Lean4k.ControlDup.Py" ||
  fail "control Circle: no copy"
circular "EFX\.control_[xy]"
# Escape: the module Lean4k.«..».Evil, which lake reads from ./Evil.lean, outside the library, with a proof of False that no kernel has seen,
# used for the main theorem
fresh Escape
cp control/Evil.lean "$d/Evil.lean" || fail "control Escape: no copy"
gut "$d/$main" main EFX.control_evil.elim || fail "control Escape: cannot remove the proof"
prepend "$d/$main" 'import Lean4k.«..».Evil' || fail "control Escape: no copy"
rejected Escape "an unexpected module name: Lean4k.«..».Evil" "a module outside the library"

# Swap: control/Swap.lean and control/SwapRounds.lean replace the recursor of a type by a `partial` definition, which the kernel replaces by the real
# one. Then Verify.lean reads `≤ 4` and `15` where the kernel sees `≤ 0` and `10 ^ 12`, and passes the copy. ./judge.sh has to reject it, and
# ./check.sh stops at the word search before that.
built_copy Swap
count=Lean4k/Key/Count.lean
{ echo "import Lean.Elab.Command"; sed "$a11" $main; cat control/Swap.lean; } >"$d/$main"
{ echo "import Lean.Elab.Command"; sed 's/^theorem rounds_lt /theorem rounds_lt0 /' $count; cat control/SwapRounds.lean; } >"$d/$count"
(cd "$d" && lake build) >"$tmp/cS" 2>&1 || { tail -40 "$tmp/cS"; fail "control Swap: the copy does not build"; }
spec "$d" spec-Swap >"$tmp/cS1" 2>&1 || { cat "$tmp/cS1"; fail "control Swap: Spec.lean does not compile"; }
kernel "$d" "$tmp/spec-Swap" >"$tmp/cS2" 2>&1 || { cat "$tmp/cS2"; fail "control Swap: Verify.lean rejects the copy, so this is not the attack"; }
if (cd "$d" && ./judge.sh) >"$tmp/r-Swap" 2>&1; then tail -20 "$tmp/r-Swap"; fail "control Swap: the copy passes the judge"; fi
for m in "EFX.target4 does not have the statement Spec.T4" "EFX.target4_rounds does not have the statement Spec.Rounds" "the compiled file of Lean4k.Main has another EFX.J4.rec than the one the kernel built" "the compiled file of Lean4k.Key.Count has another EFX.J15.rec than the one the kernel built"; do
  grep -qxF "judge: $m" "$tmp/r-Swap" || { tail -20 "$tmp/r-Swap"; fail "control Swap: the judge does not report: $m"; }
done
echo "control: a recursor replaced by a partial definition, which Verify.lean passes, is rejected by the judge (Swap)"
rejected Swap "escape hatch found" "the same copy"

# Forge: the kernel believes the data that a compiled file carries about its own terms (a hash, "has a level parameter", …). control/Forge.lean writes
# one wrong bit of it and so proves False with no axiom, with a keyword after a digit, which an earlier word search missed.
# Here it is under the main theorem, whose own proof is removed. Verify.lean passes the copy; ./judge.sh computes the data again and has to reject it,
# and ./check.sh stops at the word search.
built_copy Forge
cp control/Forge.lean "$d/Lean4k/ControlForge.lean" || fail "control Forge: no copy"
gut "$d/$main" main EFX.Forge.no.elim || fail "control Forge: cannot remove the proof"
prepend "$d/$main" "import Lean4k.ControlForge" || fail "control Forge: no copy"
(cd "$d" && lake build) >"$tmp/cF" 2>&1 || { tail -40 "$tmp/cF"; fail "control Forge: the copy does not build"; }
spec "$d" spec-Forge >"$tmp/cF1" 2>&1 || { cat "$tmp/cF1"; fail "control Forge: Spec.lean does not compile"; }
kernel "$d" "$tmp/spec-Forge" >"$tmp/cF2" 2>&1 || { cat "$tmp/cF2"; fail "control Forge: Verify.lean rejects the copy, so this is not the attack"; }
if (cd "$d" && ./judge.sh) >"$tmp/r-Forge" 2>&1; then tail -20 "$tmp/r-Forge"; fail "control Forge: the copy passes the judge"; fi
grep -qF "while replaying declaration 'EFX.Forge.up'" "$tmp/r-Forge" && grep -qF "declaration type mismatch" "$tmp/r-Forge" &&
  grep -qxF "judge failed" "$tmp/r-Forge" || { tail -20 "$tmp/r-Forge"; fail "control Forge: the judge fails for another reason"; }
echo "control: a proof of False from a wrong cached word in a compiled file is rejected by the judge (Forge)"
rejected Forge "escape hatch found" "the same copy"

# 5. the replay
if [ -n "$quick" ]; then echo "quick check passed (no judge of the tree itself, no replay)"; exit 0; fi
./replay.sh || fail "replay"
echo OK
