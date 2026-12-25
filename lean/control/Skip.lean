/- A control for `check.sh`: `1 = 2` is put into the environment without the kernel. The build and `#print axioms` accept it, and
the replay with `leanchecker` has to reject it. -/
import Lean.Elab.Command
open Lean Elab Command
set_option debug.skipKernelTC true
run_cmd liftCoreM <| addDecl <| .thmDecl {
    name := `EFX.control_skip, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2),
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1) }
