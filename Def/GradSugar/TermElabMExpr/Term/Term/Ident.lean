module
public import Def.GradSugar.Term.Term
public import Def.GradSugar.TermElabMExpr.Term.Term.Term.Ident
@[expose] public section
open Lean Elab Term Meta in


/-- `∇[x] body` at `p = x`, or `∇[x = p] body` at the given `p`.

Scalar bodies keep the syntactic expansions (definitionally unchanged):
scalar `∇[x] f x` (with `x` the last explicit argument) ↦ `gradient f p`, and
`∇[x] j` ↦ `gradient j p`. The bare identifier stays scalar; every other body is
checked for a function codomain and, when vector-valued, expands to the componentwise
gradient `fun j ↦ gradient (fun x ↦ body j) p`. Other scalar bodies use the lambda form
`gradient (fun x ↦ body) p`. -/
meta def GradSugar.elabGrad (x : Ident) (body p : Term) : TermElabM Expr := do
  let b := GradSugar.stripParens body
  match b with
  | `($f $y:ident) =>
    if y.getId == x.getId && !(← GradSugar.isVectorBody x b) then
      elabTerm (← `(gradient $f $p)) none
    else
      GradSugar.elabGradBody x b body p
  | `($j:ident) =>
    elabTerm (← `(gradient $j $p)) none
  | _ =>
    GradSugar.elabGradBody x b body p
