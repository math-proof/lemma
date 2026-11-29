import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector
import Notation.Data.Vector.Cons


@[path]
private lemma main
-- given
  (s : List.Vector α n)
  (a default : α) :
-- imply
  (a ::ᵥ s).headD default = a :=
-- proof
  rfl

@[path]
private lemma Fun
-- given
  (s : Fin n → α)
  (a default : α) :
-- imply
  Function.headD (a ::ᵥ s) default = a := by
-- proof
  simp [Function.headD]


-- created on 2024-07-01
-- updated on 2026-11-29
