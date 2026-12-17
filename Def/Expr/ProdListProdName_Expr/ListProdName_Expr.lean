module
public import Batteries.Data.String
@[expose] public section


/-- Peel consecutive top-level `letE`s (term-level `have`/`let` in the statement). -/
def Lean.Expr.decompose_letE (lets : List (Name × Lean.Expr × Lean.Expr) := []) :
    Lean.Expr → List (Name × Lean.Expr × Lean.Expr) × Lean.Expr
  | .letE name ty val body _ => body.decompose_letE (⟨name, ty, val⟩ :: lets)
  | e => (lets, e)
