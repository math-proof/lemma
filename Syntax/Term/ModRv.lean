module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Def.Probability.SymbolicProbability
public import Def.LiftRV.TermElabMExpr.OptionExpr.Term.Term
public meta section


syntax (name := liftRV) "rv%[" term "] " term:max : term

open Lean Elab Term Meta in
elab_rules : term
  | `(rv%[$μ] $x) => do
    let saved ← saveState
    try
      withoutErrToSorry (Lean.Elab.Term.elabTerm x none)
    catch ex =>
      if let .internal id _ := ex then
        if id == postponeExceptionId then throw ex
      let failed ← saveState
      saved.restore
      try
        LiftRV.lift μ x none
      catch _ =>
        failed.restore
        throw ex
