module
public import Lean
@[expose] public section
open Lean


def Name.constructor_order (declName : Name) : CoreM Bool := do
  let env ← getEnv
  match ← findDocString? env declName with
  | some doc =>
    return doc.contains "constructor order"
  | none =>
    return false
