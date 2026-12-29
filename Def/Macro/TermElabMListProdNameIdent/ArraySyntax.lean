module
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Fresh `x₀`-style aliases for integrated binders that are already locals (outer processes). -/
meta def Expectation.Macro.mkOuterAliases (xs : Array Syntax) : TermElabM (List (Name × Ident)) := do
  let mut acc : List (Name × Ident) := []
  for x in xs do
    let n := x.getId
    if (← getLCtx).findFromUserName? n |>.isSome then
      let cand := Name.appendAfter n "₀"
      let aliasName ←
        if (← getLCtx).findFromUserName? cand |>.isSome then
          mkFreshUserName cand
        else
          pure cand
      acc := acc ++ [(n, mkIdent aliasName)]
  return acc
