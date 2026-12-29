module
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Codomain `α` of a bare `ℕ → Ω → α` (also `Fin n → Ω → α`) process, if `ty` is one. -/
meta def Expectation.Macro.funProcessCodomain (ty : Expr) : MetaM (Option Expr) := do
  match ← whnf ty with
  | .forallE _ d b _ =>
    let d ← whnf d
    unless d.isConstOf ``Nat || d.isAppOfArity ``Fin 1 do return none
    match ← whnf b with
    | .forallE _ _ c _ =>
      if c.hasLooseBVars then return none else return some c
    | _ => return none
  | _ => return none
