module

public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Int.Le0Sub.is.Ge)
- [comm](?lemma=Int.Le0Sub.is.Ge)
- [mp](?lemma=Int.Le0Sub.is.Ge)
- [mpr](?lemma=Int.Le0Sub.is.Ge)
- [mp.comm](?lemma=Int.Le0Sub.is.Ge)
- [mpr.comm](?lemma=Int.Le0Sub.is.Ge)
- [comm.is](?lemma=Int.Le0Sub.is.Ge)
-/
@[comm, mp, mpr, mp.comm, mpr.comm, comm.is]
public theorem Int.Le0Sub.is.Ge
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} :
-- imply
  x - y ≥ 0 ↔ x ≥ y :=
-- proof
  sub_nonneg



public theorem Int.Le0Sub.of.Ge
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} (h : x ≥ y) : x - y ≥ 0 :=
  (Int.Le0Sub.is.Ge).mpr h

-- created on 2018-07-03
-- updated on 2026-10-26
