module

public import Initialize.Lean.Meta.CtorName
public meta import Def.Lean.Meta.CtorName
public import Lean.Meta
public import Lean
public import Def.Char.ListChar.ListChar
public import Macro.Data.String.String
public import Def.String.String.String.String
public import Def.String.String
public import Def.String.Bool.String
public import Def.String.Bool

@[expose] public section


#eval mkCtorName ``Lean.ConstantInfo


def Lean.ConstantVal.toString : Lean.ConstantVal → String
  | ⟨name, levelParams, type⟩ => "{%s}".format s!"
  name = {name},
  levelParams = {levelParams},
  type = {type}
"

