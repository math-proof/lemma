module
@[expose] public section
open Lean


/-- Identifiers occurring in a syntax tree (deduplicated, first occurrence first). -/
meta partial def LiftRV.idents (stx : Syntax) (acc : Array Ident := #[]) : Array Ident :=
  if stx.isIdent then
    if acc.any (·.getId == stx.getId) then acc else acc.push ⟨stx⟩
  else
    stx.getArgs.foldl (fun acc a => LiftRV.idents a acc) acc
