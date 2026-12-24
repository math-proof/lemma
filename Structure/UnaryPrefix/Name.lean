module
public import Initialize.Lean.Meta.CtorName
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


@[mkCtorName]
structure UnaryPrefix where
  name : Name
deriving BEq, Repr
