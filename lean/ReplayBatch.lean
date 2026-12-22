/- Runs the stock `replayFromImports` of Lean 4.33.1's own LeanChecker module (the function behind
`leanchecker Mod`) on every module named in the file $REPLAY_LIST, one after the other, without the
stock command line's scan of the whole search path for each module. One result line per module. -/
import LeanChecker
open Lean

unsafe def replayOne (n : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  try
    replayFromImports n.toName
    IO.println s!"REPLAY_OK {n} {(← IO.monoMsNow) - t0}"
  catch e =>
    IO.println s!"REPLAY_FAIL {n} {(toString e).replace "\n" " "}"
  (← IO.getStdout).flush

#eval show IO Unit from do
  let some f ← IO.getEnv "REPLAY_LIST" | throw <| IO.userError "REPLAY_LIST is not set"
  for n in (← IO.FS.lines f) do
    unless n.isEmpty do unsafe replayOne n
