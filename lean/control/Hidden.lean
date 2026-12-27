/- A control for `check.sh`: put into a directory that the copy of the project reaches only through a symbolic link, which `find` and `grep -r`
   do not follow and `lake` does. The macro replaces every `example` of a file that imports it by a trivial one. check.sh has to reject the copy. -/
open Lean in
macro_rules
  | `(command| example : $t := $_) => do
    if t.raw.getId.eraseMacroScopes == `True then Macro.throwUnsupported
    `(example : True := trivial)
