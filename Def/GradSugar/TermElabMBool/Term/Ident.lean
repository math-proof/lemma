module
public import Mathlib.Analysis.Calculus.Gradient.Basic
@[expose] public section
open Lean Elab Term Meta in


/-- `true` when `fun x ↦ body` returns a function, i.e. its codomain `ι → 𝕜` (after
`whnf`, e.g. `Fin n → ℝ`) is itself a `forallE`. Such a body is vector-valued, so `∇`
takes the componentwise gradient. A scalar codomain `𝕜` (or anything else) stays on
Mathlib's `gradient`. The probe term is discarded; the caller elaborates the body again. -/
meta def GradSugar.isVectorBody (x : Ident) (body : Term) : TermElabM Bool := do
  let saved ← saveState
  let vec ← try
      let lam ← withoutErrToSorry <| elabTerm (← `(fun $x:ident ↦ $body)) none
      let ty ← whnf (← inferType lam)
      match ty with
      | .forallE _ _ cod _ => pure (← whnf cod).isForall
      | _ => pure false
    catch ex =>
      if let .internal id _ := ex then
        if id == postponeExceptionId then throw ex
      pure false
  saved.restore
  return vec
