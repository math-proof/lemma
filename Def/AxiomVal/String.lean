module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.AxiomVal.toString : Lean.AxiomVal → String
  | ⟨constantVal, isUnsafe⟩ => "{%s}".format s!"
  constantVal : {constantVal},
  isUnsafe : {isUnsafe}
"
