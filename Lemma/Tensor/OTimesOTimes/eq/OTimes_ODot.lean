import Initialize.Tactic.Attr.Basic
import Class.Algebra.Bullet
import Notation.Infixl.Bullet


@[path]
private lemma main
  [OPlus α]
  [OTimes α]
  [ODot α]
  {a b c : α} :
-- imply
  ((a ⊗ b) ⊗ c) = a ⊗ (b ⊙ c) :=
  ODot.semiassociative a b c


-- created on 2024-12-08
