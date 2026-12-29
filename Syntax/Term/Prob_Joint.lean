module
public import Def.Macro.MacroMTerm.ArraySyntax
public meta section
open MeasureTheory
open Lean


/-- RA slots are `term:51` (idents, apps `a t`, and GetElem `a[t]`); observation forms keep
`term:max "=" term:lead` so `x = x0` is never swallowed by the RA parsers. -/
syntax:max "ℙ[" term "]" "(" term:51,+ ")" : term

macro_rules
  | `(ℙ[$π]($xs:term,*)) => do
    let x ← Probability.Macro.mkJointRV xs
    `(Measure.probRA $π $x)
