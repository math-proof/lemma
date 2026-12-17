module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.QuotVal.toString : Lean.QuotVal → String
  | ⟨constantVal, _⟩ => "{%s}".format s!"
  constantVal : {constantVal}
"
