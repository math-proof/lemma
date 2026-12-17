module
public import Def.Lean.Meta.Expr
public import Def.Expr.ProdListLevel_Expr
@[expose] public section
open Lean


def Expr.cast.value (type : Expr) (comm : Bool := false) : Expr :=
  let (us, α, Vector, n, m, a, b) := Expr.cast.extract type
  (Expr.const (if comm then `SEq.cast.comm else `SEq.cast) us).mkApp [α, Vector, n, m, a, b]
