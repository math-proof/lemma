module
public import Initialize.Tactic.Attr.Basic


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
@[path, comm, mp 4, mpr 8, mp.comm 4, mpr.comm 8, comm.is]
private lemma main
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


@[path, comm, mp 4, mpr 8, mp.comm 4, mpr.comm 8, comm.is]
private lemma left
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


-- created on 2018-10-10
