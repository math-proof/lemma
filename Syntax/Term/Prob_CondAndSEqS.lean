module
public import Def.Macro.MacroMTerm.ArraySyntax
public meta section
open MeasureTheory
open Lean


syntax:max "ℙ[" term "]" "(" sepBy1(term:max "=" term:lead, "∧") "|" sepBy1(term:max "=" term:lead, "∧") ")" : term

macro_rules
  | `(ℙ[$π]($[$x:term = $x0:term]∧* | $[$y:term = $y0:term]∧*)) => do
    let x ← Probability.Macro.mkJointRV x
    let x0 ← Probability.Macro.mkProd x0
    let y ← Probability.Macro.mkJointRV y
    let y0 ← Probability.Macro.mkProd y0
    `(Measure.condProb $π (JointRandomSymbol $x $y) ($x0, $y0))
