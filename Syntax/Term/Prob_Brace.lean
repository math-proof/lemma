module
public meta import Syntax.Term.ModRv
public meta section
open MeasureTheory
open Lean


syntax:max (name := probEvent) "ℙ[" term "]" "{" term "}" : term

open Lean Elab Term Meta in
elab_rules : term
  | `(probEvent| ℙ[$π]{$e}) => do
    let πe ← elabTerm π none
    synthesizeSyntheticMVarsNoPostponing
    let πe ← instantiateMVars πe
    let πty ← whnf (← instantiateMVars (← inferType πe))
    unless πty.isAppOfArity ``MeasureTheory.Measure 2 do
      throwError "ℙ event: expected a measure, got {πe}"
    let Ω := πty.appFn!.appArg!
    let predTy ← mkArrow Ω (mkSort Level.zero)
    -- Prefer `LiftRV` whenever the body names a local RV/process on `Ω` (e.g. `∑ i, x[i]`
    -- with `x : ℕ → Ω → ℝ`). Plain elaboration often succeeds as a *closed* `Prop` via
    -- Pi/`∀` instances on `Ω → ℝ` and would skip lifting; `withoutErrToSorry` would also
    -- hide failures and block the lift path.
    let mut hasRV := false
    for id in LiftRV.idents e do
      let some (fv, []) ← resolveLocalName id.getId | continue
      let ty ← instantiateMVars (← inferType fv)
      if (← LiftRV.kind Ω ty).isSome then
        hasRV := true
        break
    let pred ← do
      if hasRV then
        try
          LiftRV.lift π e (some predTy)
        catch ex =>
          try
            elabTerm e (some predTy)
          catch _ =>
            throw ex
      else
        try
          elabTerm e (some predTy)
        catch ex =>
          if let .internal id _ := ex then
            if id == postponeExceptionId then throw ex
          try
            let p ← elabTerm e (some (mkSort Level.zero))
            let p ← instantiateMVars p
            pure (mkLambda `ω BinderInfo.default Ω p)
          catch _ =>
            throw ex
    synthesizeSyntheticMVarsNoPostponing
    let pred ← instantiateMVars pred
    if pred.hasSorry then
      throwError "ℙ event: failed to elaborate event as a predicate on the sample space"
    mkAppM ``MeasureTheory.Measure.real #[πe, ← mkAppM ``Set.ofPred #[pred]]
