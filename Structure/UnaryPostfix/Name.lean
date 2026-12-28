module
public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.UnaryPrefix.Func
public import Def.UnaryPrefix.Bool
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


structure UnaryPostfix where
  name : Name
deriving BEq, Repr
