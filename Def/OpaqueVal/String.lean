module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.OpaqueVal.toString : Lean.OpaqueVal → String
  | ⟨constantVal, value, isUnsafe, all⟩ => "{%s}".format s!"
  constantVal : {constantVal},
  value : {value},
  isUnsafe : {isUnsafe},
  all : {all}
"
