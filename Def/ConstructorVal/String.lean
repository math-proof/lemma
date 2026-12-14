module
public import Def.Lean.ConstructorVal
@[expose] public section


def Lean.ConstructorVal.toString (ctor : ConstructorVal) : String :=
  ToString.toString (toJson ctor)
