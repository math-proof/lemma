module
public import Def.Expr.Expr
@[expose] public section


def Lean.Expr.mp (type h : Expr) (us : List Level) (args : List Expr) (lemmaName : Name) (reverse : Bool := false) :=
  (Expr.const (if reverse then `Iff.mpr else `Iff.mp) []).mkApp [
    (Expr.const `Not []).mkApp [type],
    type.Not,
    (Expr.const lemmaName us).mkApp args,
    h
  ]
