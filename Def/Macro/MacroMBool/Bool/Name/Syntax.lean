module
public import Syntax.Term.Prob_Brace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Def.Probability.SymbolicProbability
public meta import Syntax.Probability.Probability.LiftRV
public import Def.Probability.JointRv
public import Def.Macro.MacroMTerm.ArraySyntax
public import Syntax.Term.Prob_Joint
public import Syntax.Term.Prob_CondJointS
public import Syntax.Term.Prob_Cond_AndEqS
public import Syntax.Term.Prob_AndEqS
public import Syntax.Term.Prob_CondAndSEqS
public import Syntax.Term.Prob_CondAndEqS
@[expose] public section
open Lean


/-- `true` when `name` occurs in `stx` as an integrated *value* (anything that is not a
random-variable slot of a `ℙ`). Random-variable slots are RA terms (`ℙ[π](a t | s t)` —
the whole term is an RV slot) and the left-hand side of each `=`
(`ℙ[π](a t = u | s t = x)`). -/
meta partial def Expectation.Macro.bodyValueUse
    (stx : Syntax) (name : Name) (inRV : Bool := false) : MacroM Bool := do
  let rec goArgs (stxs : Array Syntax) (rv : Bool) : MacroM Bool :=
    stxs.foldlM (init := false) fun acc s => return acc || (← bodyValueUse s name rv)
  match stx with
  | `(ℙ[$_]($xs:term,*)) => goArgs xs (rv := true)
  | `(ℙ[$_]($xs:term,* | $ys:term,*)) =>
      return (← goArgs xs true) || (← goArgs ys true)
  | `(ℙ[$_]($xs:term,* | $[$y:term = $y0:term]∧*)) =>
      return (← goArgs xs true) || (← goArgs y true) || (← goArgs y0 false)
  | `(ℙ[$_]($[$x:term = $x0:term]∧* | $[$y:term = $y0:term]∧*)) =>
      return (← goArgs x true) || (← goArgs x0 false) || (← goArgs y true) || (← goArgs y0 false)
  | `(ℙ[$_]($[$x:term = $x0:term]∧* | $ys:term,*)) =>
      return (← goArgs x true) || (← goArgs x0 false) || (← goArgs ys true)
  | `(ℙ[$_]($[$x:term = $x0:term]∧*)) =>
      return (← goArgs x true) || (← goArgs x0 false)
  | _ =>
      if stx.isIdent then
        return !inRV && stx.getId == name
      else
        goArgs stx.getArgs inRV
