module
@[expose] public section
open Lean


/-- Replace occurrences of ident `y` in `stx` with `val`. -/
meta partial def Expectation.Macro.substIdent (y : Name) (val : Syntax) (stx : Syntax) : Syntax :=
  if stx.isIdent && stx.getId == y then
    val
  else
    stx.setArgs (stx.getArgs.map (Expectation.Macro.substIdent y val))
