import LeanChecker

/- Run from the repository root with 'lake env lean Replay.lean' after 'lake build'.
Each child replays one project module against its imports. The proof library does
not import this driver. Use separate processes to avoid a shared checker crash. -/
#eval do
  let mut names := #["Strauss"]
  for path in (← System.FilePath.walkDir "Strauss") do
    if path.extension == some "lean" then
      names := names.push (String.intercalate "." (path.withExtension "").components)
  match ← IO.getEnv "STRAUSS_REPLAY_CHILD" with
  | some name =>
    unless names.contains name do
      throw (IO.userError s!"Unknown project module {name}")
    Lean.initSearchPath (← Lean.findSysroot)
    replayFromImports name.toName
    IO.println s!"Replayed {name}"
  | none =>
    for name in names.qsort (· < ·) do
      let child ← IO.Process.output {
        cmd := (← IO.appPath).toString
        args := #["Replay.lean"]
        env := #[("STRAUSS_REPLAY_CHILD", some name)]
      }
      if child.exitCode != 0 then
        throw (IO.userError s!"Replay failed for {name} ({child.exitCode})\n{child.stdout}{child.stderr}")
      IO.print child.stdout
      if !child.stderr.isEmpty then IO.eprint child.stderr
