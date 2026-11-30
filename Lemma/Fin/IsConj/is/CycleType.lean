module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.v1.Atlas.AlgebraNotes.code.SymmetricGroups
open Equiv Equiv.Perm SymmetricGroups
public section


@[path]
private lemma main
  [Fintype α]
  [DecidableEq α]
  {n : ℕ}
  {σ τ : Perm (Fin n)} :
-- imply
  IsConj σ τ ↔ σ.cycleType = τ.cycleType := by
-- proof
  apply Equiv.Perm.isConj_iff_cycleType_eq


-- created on 2026-10-23
-- updated on 2026-11-29
