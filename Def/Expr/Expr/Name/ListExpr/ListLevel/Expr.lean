module
public import Def.Expr.Expr.Bool.Name.ListExpr.ListLevel.Expr
@[expose] public section


def Lean.Expr.mpr (type h : Expr) (us : List Level) (args : List Expr) (lemmaName : Name) :=
  type.mp h us args lemmaName true
