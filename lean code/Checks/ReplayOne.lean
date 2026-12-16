import LeanChecker

/- Driver for Checks/replay.py, for both Strauss and the pinned source modules.
Each child replays one project module against its imports. The proof library does
not import this driver. Use separate processes to avoid a shared checker crash. -/
#eval show IO Unit from do
  match ← IO.getEnv "STRAUSS_REPLAY_CHILD" with
  | some name =>
    Lean.initSearchPath (← Lean.findSysroot)
    replayFromImports name.toName
    IO.println s!"replaying {name}"
  | none => throw (IO.userError "Missing module")
