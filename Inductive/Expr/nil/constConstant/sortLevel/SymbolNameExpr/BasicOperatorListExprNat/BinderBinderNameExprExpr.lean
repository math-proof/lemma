module
public import Initialize.Lean.Meta.CtorName
public import Class.Lean.Meta.CtorName
public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.Lean.Expr.Part6
public import Inductive.Operator.BinaryInfixBinaryInfix.UnaryPrefixUnaryPrefix.UnaryPostfixUnaryPostfix.ExprWithLimitsExprWithLimits.SpecialSpecial.ExprWithAttrExprWithAttr
@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)


@[mkCtorName]
public inductive Expr where

  | nil

  | const (val : Constant)

  | sort (u : Level)

  | Symbol (name : Name) (type : Expr)

  | Basic (func : Operator) (args : List Expr) (level : Nat)

  | Binder (binder : Binder) (binderName : Name) (binderType : Expr) (value : Expr)
deriving Inhabited, BEq
