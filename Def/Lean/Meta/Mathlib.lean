-- LEAN_MATHLIB_JSONL=server/json/mathlib.jsonl lake env lean Def/Lean/Meta/Mathlib.lean
-- stdout receives the same JSONL when LEAN_MATHLIB_JSONL is unset.

module

public import Mathlib

@[expose] public section

open Lean Meta


def hasStrValLiteral: Expr → Bool
  | .app fn arg =>
    hasStrValLiteral fn || hasStrValLiteral arg
  | .lam _ binderType body _
  | .forallE _ binderType body _ =>
    hasStrValLiteral binderType || hasStrValLiteral body
  | .letE _ type value body _ =>
    hasStrValLiteral type || hasStrValLiteral value || hasStrValLiteral body
  | .lit (.strVal _) =>
    true
  | .mdata _ expr =>
    hasStrValLiteral expr
  | .proj _ _ struct =>
    hasStrValLiteral struct
  | _ =>
    false

-- #eval show MetaM Unit from do
#eval Meta.MetaM.run' do
  let env ← getEnv
  -- optional strided chunking for parallel runs:
  -- CHUNK_IDX=i NUM_CHUNKS=n LEAN_MATHLIB_JSONL=server/json/mathlib.$i.jsonl lake env lean Def/Lean/Meta/Mathlib.lean
  let chunkIdx := (← IO.getEnv "CHUNK_IDX").map String.toNat! |>.getD 0
  let numChunks := (← IO.getEnv "NUM_CHUNKS").map String.toNat! |>.getD 1
  -- Same idea as `Echo.logInfo`: emit one compressed JSON object and drop it.
  -- `constants.toList` keeps every declaration alive for the whole run, and a
  -- stdout redirect keeps the whole JSONL in the process buffer. Walk the map
  -- and flush each object so the pretty-printed type can be freed first.
  let file ← match ← IO.getEnv "LEAN_MATHLIB_JSONL" with
    | some path =>
      let path := System.FilePath.mk path
      if let some dir := path.parent then
        if dir.toString != "" && dir.toString != "." then
          IO.FS.createDirAll dir
      pure <| some (← IO.FS.Handle.mk path .write)
    | none =>
      pure none
  let stdout ← IO.getStdout
  let emit (line : String) : IO Unit := do
    match file with
    | some h =>
      h.putStrLn line
      h.flush
    | none =>
      stdout.putStrLn line
      stdout.flush
  let idx ← IO.mkRef 0
  env.constants.forM fun name info => do
    let i ← idx.modifyGet fun n => (n, n + 1)
    if numChunks > 1 && i % numChunks != chunkIdx then
      return
    if ← isInstance name then
      return
    let name := name.toString
    if name.contains "._" ||
      name.startsWith "_private." ||
      (
        let name' := (name.dropEndWhile Char.isDigit).copy
        if name' == name then
          false
        else
          name'.endsWith ".proof_" || name'.endsWith ".eq_"
      ) then
      return

    if info.isThm then
      let type := info.type
      if hasStrValLiteral type then
        return
      let line := Json.compress (Json.mkObj [
        ("name", name),
        ("type", (← Meta.ppExpr type).pretty)
      ])
      emit line

