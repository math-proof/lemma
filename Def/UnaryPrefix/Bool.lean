module
public import Structure.Lean.Expr.Part2
@[expose] public section


def UnaryPrefix.isProp : UnaryPrefix → Bool
  | ⟨`Not⟩ => true
  | _ => false
