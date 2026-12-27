import Initialize.Tactic.Attr.Basic
import Class.Algebra.Bullet
import Notation.Infixl.Bullet


@[path]
private lemma main
  [OPlus α]
  [Std.Associative (α := α) OPlus.oplus]
  {a b c : α} :
-- imply
  ((a ⊕ b) ⊕ c) = a ⊕ (b ⊕ c) :=
  Std.Associative.assoc a b c


-- created on 2024-12-08
