module
public import Def.GradSugar.TermElabMBool.Term.Ident
@[expose] public section
open Lean Elab Term Meta in


/-- Scalar expansion unless `body` is vector-valued, then the componentwise gradient
`fun j ↦ gradient (fun x ↦ body j) p`. Elaborate the vector expansion independently of
the expected type so a matrix-shaped expectation cannot specialize the gradient's domain. -/
meta def GradSugar.elabGradBody (x : Ident) (b body p : Term) : TermElabM Expr := do
  if ← GradSugar.isVectorBody x b then
    elabTerm (← `(fun j => gradient (fun $x:ident ↦ $b j) $p)) none
  else
    elabTerm (← `(gradient (fun $x:ident ↦ $body) $p)) none
