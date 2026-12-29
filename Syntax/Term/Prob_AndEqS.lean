module
public import Def.Macro.MacroMTerm.ArraySyntax
public meta section
open MeasureTheory
open Lean


syntax:max "ℙ[" term "]" "(" sepBy1(term:max "=" term:lead, "∧") ")" : term

macro_rules
  | `(ℙ[$π]($[$x:term = $x0:term]∧*)) => do
    let x ← Probability.Macro.mkJointRV x
    let x0 ← Probability.Macro.mkProd x0
    `(Measure.prob $π $x $x0)
