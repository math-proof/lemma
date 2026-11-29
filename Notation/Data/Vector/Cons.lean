module

public import Mathlib.Data.Vector.Basic
public import Mathlib.Tactic
public import Def.Data.Vector.Basic

/-!
# `::ᵥ` on `Fin n → α`

Mathlib's `infixr:67 " ::ᵥ " => Vector.cons` only accepts `List.Vector`. This file adds a term
elaborator for the same token that keeps the `List.Vector` case and, when that fails, falls back to
`Function.cons` — the function view of `List.Vector.cons` on `Fin n → α`.

Because both parse alternatives are active, `a ::ᵥ b` becomes an overloaded node; the elaborator
tries Mathlib's `List.Vector.cons` first and only dispatches to `Function.cons` when the head/tail
types do not fit a `List.Vector`.
-/

@[expose] public section

open Lean Elab Term Meta

syntax:67 (name := termVCons) term:68 " ::ᵥ " term:67 : term

@[term_elab termVCons] meta def elabTermVCons : TermElab := fun stx _ => do
  let a := stx[0]
  let b := stx[2]
  let s ← Term.saveState
  let plain? ← try
      let ea ← elabTerm a none
      let eb ← elabTerm b none
      pure (some (← mkAppM ``List.Vector.cons #[ea, eb]))
    catch _ => pure none
  match plain? with
  | some _ =>
    -- `List.Vector`: let Mathlib's `infixr:67 " ::ᵥ " => Vector.cons` handle it, so the two
    -- alternatives do not both succeed (which Lean reports as "Ambiguous term").
    throwError "::ᵥ: not the function view"
  | none =>
    Term.SavedState.restore s
    let ea ← elabTerm a none
    let eb ← elabTerm b none
    mkAppM ``Function.cons #[ea, eb]
