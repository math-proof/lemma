module
public import Mathlib.Analysis.Calculus.Gradient.Basic
@[expose] public section
open Lean PrettyPrinter Delaborator SubExpr in


/-- Remove the final component argument `j` from `body j`. Do not produce a bare
identifier, since that form deliberately keeps scalar elaboration. -/
meta def GradSugar.etaGradientBody (j : Ident) (body : Term) : Option Term := do
  let `($f $args*) := body | failure
  if args.isEmpty then failure
  let y := args.back!
  if !y.raw.isIdent || y.raw.getId != j.getId then failure
  let args := args.pop
  let result := Syntax.mkApp f args
  match result with
  | `($_f:ident) => none
  | _ => some result
