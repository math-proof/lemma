import Instance.Data.Fin.Exp
import Lemma.Vector.SEq.SEq.SEqUFnS
import Instance.Data.Vector.Functions
open Bool Exp Vector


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
  apply SEq.SEq.SEqUFnS h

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
  apply SEq.SEq.SEqUFnS h


-- created on 2025-12-04
-- updated on 2026-12-15
