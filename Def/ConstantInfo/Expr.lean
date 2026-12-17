module
public import Lean
@[expose] public section


def Lean.ConstantInfo.proof (info : ConstantInfo) : Expr :=
  info.value! (allowOpaque := true)
