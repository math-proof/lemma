module
public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.Lean.Expr.Part5
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


namespace Lean

public inductive ExprWithAttr where
  | LeanFunction (name : Name)
  | LeanOperatorname (name : Name)
  | LeanTypeclass (name : Name)
  | LeanLemma (name : Name)
  | LeanMethod (name : Name) (idx : Nat) --idx denotes the first index of the self parameter in the default argument list
  | LeanProperty (name : Name)
deriving BEq, Repr

end Lean
