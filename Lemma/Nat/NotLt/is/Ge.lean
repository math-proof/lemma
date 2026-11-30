module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


/--
attribute generated:
- [path](?lemma=Nat.NotLt.is.Ge)
- [comm](?lemma=Nat.NotLt.is.Ge)
- [mp](?lemma=Nat.NotLt.is.Ge)
- [mp.comm](?lemma=Nat.NotLt.is.Ge)
-/
@[path, comm, mp, mp.comm]
private lemma main
  [LinearOrder α]
  {a b : α} :
-- imply
  ¬a < b ↔ a ≥ b :=
-- proof
  not_lt


-- created on 2025-04-18
-- updated on 2026-11-30
