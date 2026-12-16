import Lean.CoreM
import Lean.Replay

/- The kernel primitive and the selection of the most private olean part follow
   Lean 4.36.0, src/LeanChecker.lean, replayFromImports. Load only Mathlib and
   Lean as a base. Extend the kernel environment one module at a time. If a
   theorem name has already occurred, the Python driver additionally checks
   the complete module in isolation with replayFromImports. -/

open Lean

private def linesOf (path : String) : IO (Array Name) := do
  let rows := (← IO.FS.lines path).filter (· != "")
  return rows.map (·.toName)

private def loadParts (m : Name) : IO (ModuleData × ModuleData) := do
  let f ← findOLean m
  let mut paths := #[f]
  let s := OLeanLevel.server.adjustFileName f
  if ← s.pathExists then
    paths := paths.push s
    let p := OLeanLevel.private.adjustFileName f
    if ← p.pathExists then
      paths := paths.push p
  let parts ← readModuleDataParts paths
  if h : parts.size = 0 then throw <| IO.userError s!"empty module {m}"
  else return (parts[0].1, parts[parts.size-1].1)

def main (args : List String) : IO Unit := do
  let [base, plan] := args | throw <| IO.userError "expected base and module list"
  initSearchPath (← findSysroot)
  let roots ← linesOf base
  let names ← linesOf plan
  for n in roots do
    unless (`Mathlib).isPrefixOf n || (`Lean).isPrefixOf n || n == `Init do
      throw <| IO.userError s!"invalid base {n}"
  let env ← importModules (roots.map fun n => { module := n, importAll := true }) {} 0
  let mut seen : NameSet := ∅
  for n in env.header.moduleNames do
    seen := seen.insert n
  let mut k := env.toKernelEnv
  for m in names do
    if seen.contains m then throw <| IO.userError s!"unexpected preloaded module {m}"
    let (header, data) ← loadParts m
    for dep in header.imports do
      unless seen.contains dep.module do
        throw <| IO.userError s!"unverified import {m} {dep.module}"
    let mut entries : Std.HashMap Name ConstantInfo := {}
    let mut shared := 0
    let mut skipped := 0
    for n in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"runtime\t{m}\t{n}"
      else
        if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {m} {n}"
        if let some prev := k.find? n then
          match prev, ci with
          | .thmInfo a, .thmInfo b =>
            unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
              throw <| IO.userError s!"incompatible theorems {m} {n}"
            shared := shared + 1
            IO.println s!"shared\t{m}\t{n}"
          | _, _ => throw <| IO.userError s!"redefinition {m} {n}"
        else
          entries := entries.insert n ci
    unless entries.size + shared + skipped == data.constants.size do
      throw <| IO.userError s!"count mismatch {m}"
    try
      k ← k.replay entries
    catch e =>
      throw <| IO.userError s!"kernel rejected {m}: {e}"
    seen := seen.insert m
    IO.println s!"module\t{m}\t{entries.size}\t{shared}\t{skipped}"
  IO.println s!"verified\t{names.size}"
