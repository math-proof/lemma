module
public import Mathlib.Analysis.Calculus.Gradient.Basic
@[expose] public section
open Lean Elab Term Meta in


/-- Strip outer term parentheses so `∇[θ] (F θ)` and `∇[θ] F θ` share one match. -/
meta partial def GradSugar.stripParens : Term → Term
  | `(($e)) => GradSugar.stripParens e
  | e => e
