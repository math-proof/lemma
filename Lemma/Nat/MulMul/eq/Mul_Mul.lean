module
public import Initialize.Tactic.Attr.Basic
open Nat


/--
attribute generated:
- [path](?lemma=Nat.MulMul.eq.Mul_Mul)
- [comm](?lemma=Nat.Mul_Mul.eq.MulMul)
-/
@[path, comm]
private lemma main
  [Semigroup α]
  {a b c : α} :
-- imply
  a * b * c = a * (b * c) :=
-- proof
  mul_assoc a b c

@[path, comm]
private lemma Comm
  [CommSemigroup α]
  {a b c : α} :
-- imply
  a * b * c = a * (c * b) :=
-- proof
  (mul_assoc a b c).trans (congrArg (a * ·) (mul_comm b c))

@[path, comm]
private lemma swap
  [CommSemigroup α]
  {a b c : α} :
-- imply
  a * b * c = b * (a * c) :=
-- proof
  (mul_assoc a b c).trans (mul_left_comm a b c)

@[path, comm]
private lemma rotate
  [CommSemigroup α]
  {a b c : α} :
-- imply
  a * b * c = b * (c * a) :=
-- proof
  ((mul_assoc a b c).trans (mul_left_comm a b c)).trans (congrArg (b * ·) (mul_comm a c))

@[path, comm]
private lemma permute
  [CommSemigroup α]
  {a b c : α} :
-- imply
  a * b * c = c * (a * b) :=
-- proof
  mul_comm (a * b) c

@[path, comm]
private lemma reverse
  [CommSemigroup α]
  {a b c : α} :
-- imply
  a * b * c = c * (b * a) :=
-- proof
  (mul_comm (a * b) c).trans (congrArg (c * ·) (mul_comm a b))


-- created on 2024-07-01
-- updated on 2026-12-06
