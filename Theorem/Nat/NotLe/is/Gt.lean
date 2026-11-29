module

public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Nat.NotLe.is.Gt)
- [comm](?lemma=Nat.NotLe.is.Gt)
- [mp](?lemma=Nat.NotLe.is.Gt)
- [mp.comm](?lemma=Nat.NotLe.is.Gt)
-/
@[path, comm, mp, mp.comm]
private theorem main
  [LinearOrder α]
  {a b : α} :
-- imply
  ¬(a ≤ b) ↔ a > b :=
-- proof
  not_le


-- created on 2025-03-29
-- updated on 2026-10-26
