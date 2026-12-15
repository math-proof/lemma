import Instance.Data.Fin.Exp
import Lemma.Bool.SEqUFnS.of.SEq
import Instance.Data.Vector.Functions
open Bool Exp


@[path]
private lemma main
  [Exp α]
  {x : List.Vector α n}
  {y : List.Vector α n'}
-- given
  (h : x ≃ y) :
-- imply
  exp x ≃ exp y := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma Fun
  [Exp α]
  {x : Fin n → α}
  {y : Fin n' → α}
-- given
  (h : SEq (Vector := fun k => Fin k → α) x y) :
-- imply
  SEq (Vector := fun k => Fin k → α) (exp x) (exp y) := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2025-12-04
-- updated on 2026-12-15
