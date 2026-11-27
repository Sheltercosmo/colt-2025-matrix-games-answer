import Lake
import Lake.Load.Workspace

/-! Validate module resolution using only the release's Lake configuration and source files.
This check is independent of the presence of precompiled first-party libraries. -/
open Lake

def main : IO Unit := do
  let (elan, some lean, some lake) ← findInstall? | throw <| IO.userError "Missing Lean or Lake installation"
  let lakeEnv ← IO.ofExcept (← (Env.compute lake lean elan).toBaseIO)
  let some ws ← (loadWorkspaceRoot {lakeEnv, wsDir := ← IO.currentDir, relConfigFile := "lakefile.toml"}).toBaseIO
    | throw <| IO.userError "Could not load lakefile.toml"
  let input ← IO.FS.readFile "theorem-modules.txt"
  let sources := (input.replace "\r" "").splitOn "\n" |>.filter (!·.isEmpty)
  for source in sources do
    let some mod := ws.root.findModule? source.toName
      | throw <| IO.userError s!"Lake cannot build {source} from this package"
    unless ← mod.leanFile.pathExists do throw <| IO.userError s!"No Lean source for {source}"
  IO.println s!"Lake resolves all {sources.length} local modules to buildable sources."
