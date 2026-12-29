module
public import Def.Macro.Bool.SyntaxNodeKind
@[expose] public section
open Lean


/-- Pick the GetElem alternative out of a `choice` (prefer std `«term__[_]»`). -/
meta def Expectation.Macro.asGetElem (e : Syntax) : Option Syntax :=
  if Expectation.Macro.isGetElemKind e.getKind then
    some e
  else if e.getKind == `choice then
    let args := e.getArgs
    match args.find? (fun a => a.getKind == `«term__[_]») with
    | some g => some g
    | none => args.find? (fun a => Expectation.Macro.isGetElemKind a.getKind)
  else
    none
