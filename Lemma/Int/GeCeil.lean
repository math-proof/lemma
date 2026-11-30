module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


/--
attribute generated:
- [path](?lemma=Int.GeCeil)
- [comm](?lemma=Int.GeCeil)
-/
@[path, comm]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {x : α} :
-- imply
  ⌈x⌉ ≥ x :=
-- proof
  Int.le_ceil x


-- created on 2018-05-10
-- updated on 2026-11-30
