module

public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Int.Ge0Sub.is.Le)
- [comm](?lemma=Int.Ge0Sub.is.Le)
- [mp](?lemma=Int.Ge0Sub.is.Le)
- [mpr](?lemma=Int.Ge0Sub.is.Le)
- [mp.comm](?lemma=Int.Ge0Sub.is.Le)
- [mpr.comm](?lemma=Int.Ge0Sub.is.Le)
- [comm.is](?lemma=Int.Ge0Sub.is.Le)
-/
@[comm, mp, mpr, mp.comm, mpr.comm, comm.is]
public theorem Int.Ge0Sub.is.Le
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} :
-- imply
  x - y ≤ 0 ↔ x ≤ y :=
-- proof
  sub_nonpos



public theorem Int.Ge0Sub.of.Le
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} (h : x ≤ y) : x - y ≤ 0 :=
  (Int.Ge0Sub.is.Le).mpr h

-- created on 2025-03-15
-- updated on 2026-10-26
