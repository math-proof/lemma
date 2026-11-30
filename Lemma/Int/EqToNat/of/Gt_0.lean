module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.EqToNat.of.Ge_0
public import Theorem.Nat.Ge.of.Gt
open Int Nat
public section


/--
attribute generated:
- [path](?lemma=Int.EqToNat.of.Gt_0)
- [comm](?lemma=Int.EqToNat.of.Gt_0)
-/
@[path, comm]
private lemma main
  {n : ℤ}
-- given
  (h : n > 0) :
-- imply
  n.toNat = n :=
-- proof
  EqToNat.of.Ge_0 (Ge.of.Gt h)


-- created on 2025-05-04
-- updated on 2026-11-29
