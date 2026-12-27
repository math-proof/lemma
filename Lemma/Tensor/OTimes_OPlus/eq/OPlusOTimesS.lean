import Initialize.Tactic.Attr.Basic
import Class.Algebra.Bullet
import Notation.Infixl.Bullet


@[path]
private lemma main
  [OPlus α]
  [OTimes α]
  {a b c : α} :
-- imply
  (a ⊕ b) ⊗ c = a ⊗ c ⊕ b ⊗ c :=
-- proof
  OTimes.distributive a b c


-- created on 2025-05-02
