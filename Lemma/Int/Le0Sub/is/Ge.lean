module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr


/--
attribute generated:
- [path](?lemma=Int.Le0Sub.is.Ge)
- [comm](?lemma=Int.Ge.is.Le0Sub)
- [mp](?lemma=Int.Ge.of.Le0Sub)
- [mpr](?lemma=Int.Le0Sub.of.Ge)
- [mp.comm](?lemma=Int.Le.of.Ge_0Sub)
- [mpr.comm](?lemma=Int.Ge_0Sub.of.Le)
- [comm.is](?lemma=Int.Ge_0Sub.is.Le)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} :
-- imply
  x - y ≥ 0 ↔ x ≥ y :=
-- proof
  sub_nonneg


-- created on 2018-07-03
-- updated on 2026-12-07
