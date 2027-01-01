module
public import Syntax.Macro.Data.String.String
@[expose] public section


def Lean.RecursorRule.toString : Lean.RecursorRule → String
  | ⟨ctor, nfields, rhs⟩ => "{%s}".format s!"
  ctor : {ctor},
  nfields : {nfields},
  rhs : {rhs}
"
