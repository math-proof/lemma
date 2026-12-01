module

public import Def.EventuallyLayer.Expr.Expr

@[expose] public section

def List.wrapEventually (layers : List EventuallyLayer) (body : Lean.Expr) : Lean.Expr :=
  layers.foldr (fun layer body => layer.wrap body) body
