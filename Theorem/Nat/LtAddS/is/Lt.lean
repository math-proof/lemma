module

public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Nat.LtAddS.is.Lt)
- [comm](?lemma=Nat.LtAddS.is.Lt)
- [mp 4](?lemma=Nat.LtAddS.is.Lt)
- [mpr 8](?lemma=Nat.LtAddS.is.Lt)
- [mp.comm 4](?lemma=Nat.LtAddS.is.Lt)
- [mpr.comm 8](?lemma=Nat.LtAddS.is.Lt)
- [comm.is](?lemma=Nat.LtAddS.is.Lt)
-/
@[comm, mp 4, mpr 8, mp.comm 4, mpr.comm 8, comm.is]
public theorem Nat.LtAddS.is.Lt
  [Add α]
  [LT α]
  [AddRightStrictMono α]
  [AddRightReflectLT α]
-- given
  (a x y : α) :
-- imply
  x + a < y + a ↔ x < y :=
-- proof
  -- add_lt_add_iff_right a
  ⟨lt_of_add_lt_add_right, (add_lt_add_left · a)⟩


@[comm, mp 4, mpr 8, mp.comm 4, mpr.comm 8, comm.is]
public theorem Nat.LtAddS.is.Lt.left
  [Add α]
  [LT α]
  [AddLeftStrictMono α]
  [AddLeftReflectLT α]
-- given
  (a x y : α) :
-- imply
  a + x < a + y ↔ x < y :=
-- proof
  -- add_lt_add_iff_left a
  ⟨lt_of_add_lt_add_left, (add_lt_add_right · a)⟩



public theorem Nat.GtAddS.of.Gt
  [Add α] [LT α] [AddRightStrictMono α]
  {a x y : α}
  (h : x > y) :
  x + a > y + a :=
  add_lt_add_left h a

public theorem Nat.Lt.of.LtAddS.left
  [Add α] [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α]
  {a x y : α}
  (h : a + x < a + y) :
  x < y :=
  (Nat.LtAddS.is.Lt.left a x y).mp h

-- created on 2018-10-10
