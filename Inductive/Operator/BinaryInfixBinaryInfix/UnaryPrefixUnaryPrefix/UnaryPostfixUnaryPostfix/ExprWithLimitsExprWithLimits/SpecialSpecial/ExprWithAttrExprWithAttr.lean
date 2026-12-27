module
public import Inductive.Lean.LeanFunctionName.LeanOperatornameName.LeanTypeclassName.LeanLemmaName.LeanMethodNameNat.LeanPropertyName
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


@[mkCtorName]
public inductive Operator where
  | BinaryInfix (op : BinaryInfix)
  | UnaryPrefix (op : UnaryPrefix)
  | UnaryPostfix (op : UnaryPostfix)
  | ExprWithLimits (op : ExprWithLimits)
  | Special (op : Special)
  | ExprWithAttr (op : Lean.ExprWithAttr)
deriving BEq, Repr
