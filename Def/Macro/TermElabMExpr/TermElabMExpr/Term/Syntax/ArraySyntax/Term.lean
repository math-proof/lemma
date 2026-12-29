module
public import Def.Macro.TermElabMArraySyntax.Syntax.ArraySyntax.Term
public import Def.Macro.TermElabMExpr.Term.ArraySyntax.Term
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Try the existing scalar elaboration first. If that fails and the body has free RVs
on `π` used as samples, elaborate as `fun ω ↦ 𝔼[xs : π](… y ω …)` (the inner `𝔼` is
then the original legal scalar form). Existing legal scalar forms are unchanged. -/
meta def Expectation.Macro.elabExpectOrLift
    (π : Term) (xs : Array Syntax) (body : Syntax) (stx : Term)
    (scalar : TermElabM Expr) : TermElabM Expr := do
  let saved ← saveState
  try
    withoutErrToSorry scalar
  catch ex =>
    if let .internal id _ := ex then
      if id == postponeExceptionId then throw ex
    let failed ← saveState
    saved.restore
    let ys ← withoutModifyingState (Expectation.Macro.freeRVs π xs body)
    if ys.isEmpty then
      failed.restore
      throw ex
    try
      Expectation.Macro.elabLiftedExpect π ys stx
    catch _ =>
      failed.restore
      throw ex
