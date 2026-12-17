module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.TheoremVal.toString : Lean.TheoremVal → String
  | ⟨constantVal, value, all⟩ => "{%s}".format s!"
  constantVal : {constantVal},
  value : {value},
  all : {all}
"
