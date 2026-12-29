module
@[expose] public section
open Lean


/-- Whether `stx` mentions `n` as an identifier (ignoring macro scopes). -/
meta partial def Expectation.Macro.containsUserName (n : Name) (stx : Syntax) : Bool :=
  if stx.isIdent && stx.getId.eraseMacroScopes == n.eraseMacroScopes then
    true
  else
    stx.getArgs.any (Expectation.Macro.containsUserName n)
