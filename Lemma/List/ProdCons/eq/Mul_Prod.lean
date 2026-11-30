module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [Mul M] [One M]
-- given
  (a : M)
  (l : List M) :
-- imply
  (a :: l).prod = a * l.prod := by
-- proof
  apply List.prod_cons


-- created on 2024-07-01
-- updated on 2026-11-29
