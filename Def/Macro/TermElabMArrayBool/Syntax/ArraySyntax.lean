module
public import Def.Macro.MacroMBool.Bool.Name.Syntax
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Rebind a binder unless it is already a local whose body occurrences are all `ℙ` random-variable
slots (those must keep seeing the outer local). -/
meta def Expectation.Macro.rebindMask (xs : Array Syntax) (body : Syntax) : TermElabM (Array Bool) :=
  xs.mapM fun x => do
    let inScope := (← getLCtx).findFromUserName? x.getId |>.isSome
    if !inScope then
      return true
    else
      Lean.Elab.liftMacroM <| Expectation.Macro.bodyValueUse body x.getId
