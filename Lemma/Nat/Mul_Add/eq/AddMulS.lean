module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [Mul α] [Add α] [LeftDistribClass α]
-- given
  (x a b : α) :
-- imply
  x * (a + b) = x * a + x * b := by
-- proof
  apply mul_add x a b


-- created on 2018-03-01
-- updated on 2026-11-29
