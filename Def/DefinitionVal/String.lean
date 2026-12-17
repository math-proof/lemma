module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.DefinitionVal.toString : Lean.DefinitionVal → String
  | ⟨constantVal, value, _, _, all⟩ => "{%s}".format s!"
  constantVal : {constantVal},
  value : {value},
  all : {all}
"
