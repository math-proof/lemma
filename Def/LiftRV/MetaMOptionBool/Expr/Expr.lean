module
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section
open Lean Meta in


/-- `some false` if `ty` is `Ω → α` (a random variable on `Ω`), `some true` if it is an indexed family
`ℕ → Ω → α` or `Fin n → Ω → α` (a process), `none` otherwise.
A process is lifted by `let s := fun k ↦ s k ω` (`s t` beta-reduces to `s t ω`). -/
meta def LiftRV.kind (Ω ty : Expr) : MetaM (Option Bool) := withNewMCtxDepth do
  match ← whnf ty with
  | .forallE _ d b _ =>
    if b.hasLooseBVars then return none
    if ← isDefEq d Ω then return some false
    let d ← whnf d
    unless d.isConstOf ``Nat || d.isAppOfArity ``Fin 1 do return none
    match ← whnf b with
    | .forallE _ d' b' _ =>
      if !b'.hasLooseBVars && (← isDefEq d' Ω) then return some true else return none
    | _ => return none
  | _ => return none
