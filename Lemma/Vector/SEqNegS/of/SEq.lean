import Instance.Data.Vector.Basic.Arithmetic
import Lemma.Bool.SEqUFnS.of.SEq
import Theorem.Data.Vector.Basic
open Bool


@[path]
private lemma main
  [Neg α]
  {x : List.Vector α n}
  {y : List.Vector α n'}
-- given
  (h : x ≃ y) :
-- imply
  -x ≃ -y := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma Fun
  [Neg α]
  {x : Fin n → α}
  {y : Fin n' → α}
-- given
  (h : x ≃ y) :
-- imply
  -x ≃ -y := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2025-12-04
-- updated on 2026-11-29
