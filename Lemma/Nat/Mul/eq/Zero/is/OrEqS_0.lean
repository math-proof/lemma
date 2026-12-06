import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Mul.eq.Zero.is.OrEqS_0)
- [comm](?lemma=Nat.OrEqS_0.is.Mul.eq.Zero)
- [mp](?lemma=Nat.OrEqS_0.of.Mul.eq.Zero)
- [mpr](?lemma=Nat.Mul.eq.Zero.of.OrEqS_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [MulZeroClass α] [NoZeroDivisors α]
  {a b : α} :
-- imply
  a * b = 0 ↔ a = 0 ∨ b = 0 :=
-- proof
  mul_eq_zero


-- created on 2024-11-29
