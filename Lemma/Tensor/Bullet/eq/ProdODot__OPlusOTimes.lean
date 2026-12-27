import Initialize.Tactic.Attr.Basic
import Class.Algebra.Bullet
import Notation.Infixl.Bullet


@[path]
private lemma main
  [OPlus α]
  [OTimes α]
  [ODot α]
  [Bullet α]
  {cᵢ c_j : α × α} :
-- imply
  cᵢ • c_j = ⟨cᵢ.fst ⊙ c_j.fst, (cᵢ.snd ⊗ c_j.fst) ⊕ c_j.snd⟩ :=
-- proof
  Bullet.property cᵢ c_j


-- created on 2024-12-08
