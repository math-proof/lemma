import Instance.Data.Vector.Vector
import Def.Data.Vector.Basic


@[path]
private lemma main
-- given
  (a : α)
  (l : List.Vector α n) :
-- imply
  (a ::ᵥ l.tail).tail = l.tail :=
-- proof
  rfl

@[path]
private lemma Fun
-- given
  (a : α)
  (l : Fin (n + 1) → α) :
-- imply
  (Function.cons a l.tail).tail = l.tail :=
-- proof
  rfl


-- created on 2025-10-03
-- updated on 2026-11-29
