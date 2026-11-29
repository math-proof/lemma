module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


/--
attribute generated:
- [path](?lemma=Nat.LeSubS.of.Le)
- [comm 1](?lemma=Nat.LeSubS.of.Le)
-/
@[path, comm 1]
private lemma main
  {x y : ℕ}
-- given
  (h : x ≤ y)
  (z : ℕ) :
-- imply
  x - z ≤ y - z :=
-- proof
  Nat.sub_le_sub_right h z


-- created on 2024-07-01
-- updated on 2026-11-29
