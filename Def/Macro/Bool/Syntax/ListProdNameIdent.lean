module
public import Def.Macro.OptionName.Syntax
@[expose] public section
open Lean


meta def Expectation.Macro.isAliasable (aliases : List (Name × Ident)) (e : Syntax) : Bool :=
  match Expectation.Macro.raHead e with
  | some n => aliases.any (fun p => p.1 == n)
  | none => false
