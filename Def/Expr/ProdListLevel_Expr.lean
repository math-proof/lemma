module
public import Lean
@[expose] public section
open Lean


def Expr.cast.extract: Expr → List Level × Expr × Expr × Expr × Expr × Expr × Expr
  | .app (.app (.app (.app (.app (.app (.const `SEq us) α) Vector) n) m) a) b => (us, α, Vector, n, m, a, b)
  | type => panic! s!"Expected an operator of SEq, but got {type.ctorName} :\n{type}"
