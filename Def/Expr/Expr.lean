module
public import Def.Lean.Meta.Expr
@[expose] public section


def Lean.Expr.Not : Expr → Expr
  | .app (.const `Not _) arg =>
    arg
  | .app (.app (.app (.const `Ne us) α) a) b =>
    (Expr.const `Eq us).mkApp [α, a, b]
  | (.app (.app (.const `Or _) p) q) =>
    (Expr.const `And []).mkApp [(Expr.const `Not []).mkApp [p], (Expr.const `Not []).mkApp [q]]
  | type =>
    (Expr.const `Not []).mkApp [type]
