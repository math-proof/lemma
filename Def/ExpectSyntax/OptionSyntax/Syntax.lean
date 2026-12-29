module
public import Def.ExpectSyntax.Bool.SyntaxNodeKind
@[expose] public section
open Lean


/-- Resolve an indexing node even when the parser reports multiple alternatives. -/
meta def ExpectSyntax.asGetElem (e : Syntax) : Option Syntax :=
  if ExpectSyntax.isGetElemKind e.getKind then
    some e
  else if e.getKind == `choice then
    let args := e.getArgs
    match args.find? (fun a => a.getKind == `«term__[_]») with
    | some g => some g
    | none => args.find? (fun a => ExpectSyntax.isGetElemKind a.getKind)
  else
    none
