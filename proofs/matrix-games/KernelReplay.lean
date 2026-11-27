import CertificateAxiomAudit
import Lean.Replay

open Lean Elab Command

/-! The first pass elaborates the source files using Lake. This second pass sends
the stored declarations back to the same Lean kernel, in an environment containing
only the external imports. It also exports the proposition of each theorem.
The two input lists come from the actual source tree via verify.py. -/
run_cmd do
  let inputs : System.FilePath := (← IO.getEnv "GAME_REPLAY_INPUT").getD "."
  let moduleNames (s : String) := (s.replace "\r" "").splitOn "\n"
    |>.filter (!·.isEmpty) |>.map String.toName
  let sourceModules := moduleNames (← IO.FS.readFile (inputs / "theorem-modules.txt"))
  let externalModules := moduleNames (← IO.FS.readFile (inputs / "external-imports.txt"))
  let env ← getEnv
  let mut selected : Std.HashSet Name := {}
  for name in sourceModules do
    unless env.header.moduleNames.contains name do
      throwError "Source module missing from the public imports: {name}"
    selected := selected.insert name
  let mut groups : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  let mut theorems : Array (String × Name) := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if selected.contains moduleName then
        let constants := groups.getD moduleName {}
        groups := groups.insert moduleName (constants.insert name info)
        if let .thmInfo _ := info then
          theorems := theorems.push (moduleName.toString, name)
  if theorems.isEmpty then throwError "Empty theorem inventory"
  let dependencies ← importModules (externalModules.toArray.map fun n => { module := n }) {} 0
  for name in sourceModules do
    if dependencies.header.moduleNames.contains name then
      throwError "Project module already present in the replay environment: {name}"
  let mut checked := dependencies
  -- The header lists imports before the modules that use them. Carry the
  -- checked kernel declarations forward, giving every source module a fresh
  -- elaborator name table. Distinct modules can have the same private spelling.
  for moduleName in env.header.moduleNames do
    if let some constants := groups[moduleName]? then
      let previous := Environment.ofKernelEnv checked.toKernelEnv
      checked ← previous.replay constants
  let path := (← IO.getEnv "GAME_THEOREM_INDEX").getD "theorems.tsv"
  let output ← IO.FS.Handle.mk path .write
  output.putStrLn "module\tdeclaration\tproposition"
  let entries := theorems.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.toString < b.2.toString)
  for (moduleName, name) in entries do
    unless (checked.toKernelEnv.find? name).isSome do throwError "Missing replayed theorem: {name}"
    let info ← getConstInfo name
    let rendered ← liftTermElabM (Meta.ppExpr info.type)
    let oneLine := (rendered.pretty 120).replace "\n" " " |>.replace "\r" " " |>.replace "\t" " "
    output.putStrLn (moduleName ++ "\t" ++ name.toString ++ "\t" ++ oneLine)
  output.flush
  logInfo m!"Kernel replay passed for {entries.size} theorems in {selected.size} source modules."
