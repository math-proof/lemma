module
public import Instance.ToString.ConstantVal
public import Instance.ToString.RecursorRule
@[expose] public section


def Lean.RecursorVal.toString : Lean.RecursorVal → String
  | ⟨constantVal, all, numParams, numIndices, numMotives, numMinors, rules, k, isUnsafe⟩ =>
    "{%s}".format s!"
  constantVal : {constantVal},
  all : {all},
  numParams : {numParams},
  numIndices : {numIndices},
  numMotives : {numMotives},
  numMinors : {numMinors},
  rules : {rules},
  k : {k},
  isUnsafe :
  {isUnsafe}
"
