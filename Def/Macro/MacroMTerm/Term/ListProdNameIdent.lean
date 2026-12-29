module
public import Def.Macro.Bool.Syntax.Name
@[expose] public section
open Lean


/-- Wrap `core` with `let a₀ := a; …` for each outer alias that `core` actually mentions.
Unused aliases (the typical `let x₀ := x` around a body that never uses RA sugar)
are omitted so proof goals do not show a hygienic unused `let`. -/
meta def Expectation.Macro.wrapAliases (aliases : List (Name × Ident)) (core : Term) : MacroM Term := do
  let mut result := core
  for (n, a) in aliases.reverse do
    if Expectation.Macro.containsUserName a.getId core then
      let b := mkIdent n
      result ← `(let $a := $b; $result)
  pure result
