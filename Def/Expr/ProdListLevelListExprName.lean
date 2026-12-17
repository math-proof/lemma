module
public import Lean
@[expose] public section


def Lean.Expr.decomposeNot : Expr → List Level × List Expr × Name
  | .app (.const `Not us) arg => ⟨us, [arg], `Classical.not_not⟩
  | .app (.app (.app (.const `Ne us) α) a) b => ⟨us, [α, a, b], `not_ne_iff⟩
  | .app (.app (.const `Or us) p) q => ⟨us, [p, q], `not_or⟩
  | _ => ⟨[], [], default⟩
