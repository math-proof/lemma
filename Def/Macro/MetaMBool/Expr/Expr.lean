module
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Carriers of two `Measure` types agree. Instance arguments are ignored: during
nested elaboration they are often still metavariables, so a full `isDefEq` fails
even when both measures live on `α`. -/
meta def Expectation.Macro.measureCarrierDefEq (ty want : Expr) : MetaM Bool := do
  let ty ← whnf ty
  let want ← whnf want
  -- Full type match first so shorthand measures such as `M[x] θ`
  -- (GetElem applied to a parameter) are accepted, not only kernel CoeFun.
  if ← isDefEq ty want then
    return true
  if ty.getAppArgs.size ≥ 1 && want.getAppArgs.size ≥ 1 then
    isDefEq ty.getAppArgs[0]! want.getAppArgs[0]!
  else
    pure false
