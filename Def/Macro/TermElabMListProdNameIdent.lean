module
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Outer `let x₀ := x` aliases already in scope (written by an enclosing `𝔼`). -/
meta def Expectation.Macro.outerAliasesFromCtx : TermElabM (List (Name × Ident)) := do
  let lctx ← getLCtx
  let mut acc : List (Name × Ident) := []
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let some val := ldecl.value? | continue
    let val ← instantiateMVars val
    let some fid := val.consumeMData.fvarId? | continue
    let some orig := lctx.find? fid | continue
    let prefix_ := orig.userName.toString ++ "₀"
    if ldecl.userName.toString.startsWith prefix_ then
      acc := acc ++ [(orig.userName, mkIdent ldecl.userName)]
  return acc
