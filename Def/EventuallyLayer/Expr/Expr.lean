module

public import Def.Tactic.Attr.Basic
public import Def.Expr.ProdList_Expr

@[expose] public section

def EventuallyLayer.wrap (layer : EventuallyLayer) (body : Lean.Expr) : Lean.Expr :=
  let p := Lean.Expr.lam layer.binderName layer.binderType body layer.binderInfo
  (Lean.Expr.const `Filter.Eventually layer.us).mkApp [layer.α, p, layer.f]
