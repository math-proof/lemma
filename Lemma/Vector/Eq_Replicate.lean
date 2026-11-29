import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [NatCast α]
-- given
  (r : ℕ) :
-- imply
  (r : List.Vector α n) = List.Vector.replicate n (r : α) :=
-- proof
  rfl

@[path]
private lemma Fun
  [NatCast α]
-- given
  (r : ℕ) :
-- imply
  (r : Fin n → α) = Function.replicate n (r : α) :=
-- proof
  rfl


-- created on 2026-07-08
-- updated on 2026-11-29
