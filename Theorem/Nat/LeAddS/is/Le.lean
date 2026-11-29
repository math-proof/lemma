module

public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


@[path, comm, mp.comm 8, mpr.comm 4, comm.is]
private theorem left
  [Add α]
  [LE α]
  [AddLeftReflectLE α]
  [AddLeftMono α]
-- given
  (a b c : α) :
-- imply
  a + b ≤ a + c ↔ b ≤ c :=
-- proof
  ⟨le_of_add_le_add_left, (add_le_add_right · a)⟩


/--
attribute generated:
- [path](?lemma=Nat.LeAddS.is.Le)
- [comm](?lemma=Nat.LeAddS.is.Le)
- [mp 8](?lemma=Nat.LeAddS.is.Le)
- [mpr 4](?lemma=Nat.LeAddS.is.Le)
- [mp.comm 8](?lemma=Nat.LeAddS.is.Le)
- [mpr.comm 4](?lemma=Nat.LeAddS.is.Le)
- [comm.is](?lemma=Nat.LeAddS.is.Le)
-/
@[path, comm, mp.comm 8, mpr.comm 4, comm.is]
private theorem main
  [Add α]
  [LE α]
  [AddRightReflectLE α]
  [AddRightMono α]
-- given
  (a b c : α) :
-- imply
  b + a ≤ c + a ↔ b ≤ c :=
-- proof
  ⟨le_of_add_le_add_right, (add_le_add_left · a)⟩



public theorem Nat.Le.of.LeAddS
  [Add α] [LE α] [AddRightReflectLE α] [AddRightMono α]
  {a b c : α}
  (h : b + a ≤ c + a) :
  b ≤ c :=
  (Nat.LeAddS.is.Le a b c).mp h

public theorem Nat.LeAddS.of.Le
  [Add α] [LE α] [AddRightMono α]
  {b c : α}
  (a : α)
  (h : b ≤ c) :
  b + a ≤ c + a :=
  add_le_add_left h a

public theorem Nat.LeAddS.of.Le.left
  [Add α] [LE α] [AddLeftMono α]
  {b c : α}
  (a : α)
  (h : b ≤ c) :
  a + b ≤ a + c :=
  add_le_add_right h a

-- created on 2018-02-25
