module
public import Def.Macro.MacroMBool.Bool.Name.Syntax
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Locals named in `body` that live on the space of `π`, are used as values (not only as
`ℙ` random-variable slots), and are not among the integrated binders `xs`. -/
meta def Expectation.Macro.freeRVs (π : Term) (xs : Array Syntax) (body : Syntax) :
    TermElabM (Array Syntax) := do
  let μe ← try
      withoutErrToSorry (elabTerm π none)
    catch _ => return #[]
  let μty ← whnf (← instantiateMVars (← inferType μe))
  unless μty.isAppOfArity ``MeasureTheory.Measure 2 do return #[]
  let Ω := μty.appFn!.appArg!
  let mut ys : Array Syntax := #[]
  for id in LiftRV.idents body do
    if xs.any (fun x => x.getId == id.getId) then continue
    let some (fv, []) ← resolveLocalName id.getId | continue
    let ty ← instantiateMVars (← inferType fv)
    if (← LiftRV.kind Ω ty).isNone then continue
    unless (← liftMacroM <| Expectation.Macro.bodyValueUse body id.getId) do continue
    ys := ys.push id
  return ys
