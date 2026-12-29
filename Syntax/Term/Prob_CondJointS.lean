module
public import Def.Macro.MacroMTerm.ArraySyntax
public meta section
open MeasureTheory
open Lean


syntax:max "ℙ[" term "]" "(" term:51,+ "|" term:51,+ ")" : term

macro_rules
  | `(ℙ[$π]($xs:term,* | $ys:term,*)) => do
    let x ← Probability.Macro.mkJointRV xs
    let y ← Probability.Macro.mkJointRV ys
    `(Measure.probCondRA $π (JointRandomSymbol $x $y))
