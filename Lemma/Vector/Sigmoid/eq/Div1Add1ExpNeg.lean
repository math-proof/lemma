import Instance.Data.Vector.Functions
import Instance.Data.Fin.Exp
open Exp


@[path]
private lemma main
  [Exp α]
-- given
  (x : List.Vector α n) :
-- imply
  x.sigmoid = 1 / (1 + exp (-x)) := by
-- proof
  unfold List.Vector.sigmoid
  rfl

@[path]
private lemma Fun
  [Exp α]
-- given
  (x : Fin n → α) :
-- imply
  x.sigmoid = 1 / (1 + exp (-x)) := by
-- proof
  unfold Function.sigmoid
  rfl


-- created on 2026-07-05
-- updated on 2026-11-29
