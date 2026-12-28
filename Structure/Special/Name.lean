module
public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.Lean.Expr.Part4
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


structure Special where
  name : Name
deriving BEq, Repr
