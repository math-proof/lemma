module
public import Instance.ToString.ConstantVal
@[expose] public section


def Lean.InductiveVal.toString : Lean.InductiveVal → String
  | ⟨constantVal, numParams, numIndices, all, ctors, numNested, isRec, isUnsafe, isReflexive⟩ =>
    "{%s}".format s!"
  constantVal : {constantVal},
  numParams : {numParams},
  numIndices : {numIndices},
  all : {all},
  ctors : {ctors},
  numNested : {numNested},
  isRec : {isRec},
  isUnsafe : {isUnsafe},
  isReflexive : {isReflexive}
"
