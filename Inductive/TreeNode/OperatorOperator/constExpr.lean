module
public import Initialize.Lean.Meta.CtorName
public import Class.Lean.Meta.CtorName
public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.Lean.Expr.Operator
public import Inductive.Expr.nil.constConstant.sortLevel.SymbolNameExpr.BasicOperatorListExprNat.BinderBinderNameExprExpr
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


public inductive TreeNode where
  | Operator (op : Operator)
  | const (expr : Expr)
