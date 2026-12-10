import Instance.Data.Vector.Functions
import Def.Function.Function
open Exp


@[path]
private lemma main
  [Exp α]
-- given
  (x : List.Vector α n) :
-- imply
  x.softmax = exp x / (exp x).sum := by
-- proof
  unfold List.Vector.softmax
  simp [Exp.exp]

@[path]
private lemma Fun
  [Exp α]
-- given
  (x : Fin n → α) :
-- imply
  x.softmax = exp x / (exp x).sum := by
-- proof
  rfl


-- created on 2025-10-03
-- updated on 2026-12-10
