module
public import Syntax.Macro.Term.Format
@[expose] public section


def Lean.RecursorRule.toString : Lean.RecursorRule → String
  | ⟨ctor, nfields, rhs⟩ => "{%s}".format s!"
  ctor : {ctor},
  nfields : {nfields},
  rhs : {rhs}
"
