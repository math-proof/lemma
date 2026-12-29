module
public import Def.Macro.MacroMTerm.ArraySyntax
public meta section
open MeasureTheory
open Lean


syntax:max "ℙ[" term "]" "(" term:51,+ "|" sepBy1(term:max "=" term:lead, "∧") ")" : term

macro_rules
  | `(ℙ[$π]($xs:term,* | $[$y:term = $y0:term]∧*)) => do
    let x ← Probability.Macro.mkJointRV xs
    let y ← Probability.Macro.mkJointRV y
    let y0 ← Probability.Macro.mkProd y0
    `(Measure.probCond $π (JointRandomSymbol $x $y) $y0)
