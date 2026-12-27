/- A control for `check.sh`: a proof of `False` that the kernel does not see. check.sh puts it into a module whose name has quote characters, and
into a root module, of a copy of the project. The build accepts it, and `./replay.sh` has to reject both. -/
set_option «debug».skipKernelTC true in
theorem EFX.control_unseen : False := by decide +kernel
