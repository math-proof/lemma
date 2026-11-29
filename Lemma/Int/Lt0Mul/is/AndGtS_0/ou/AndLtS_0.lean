import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Lt0Mul.is.AndGtS_0.ou.AndLtS_0)
- [comm](?lemma=Int.Lt0Mul.is.AndGtS_0.ou.AndLtS_0)
- [mp](?lemma=Int.Lt0Mul.is.AndGtS_0.ou.AndLtS_0)
- [mpr](?lemma=Int.Lt0Mul.is.AndGtS_0.ou.AndLtS_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [Semiring α]
  [LinearOrder α]
  [ExistsAddOfLE α]
  [PosMulStrictMono α] [MulPosStrictMono α]
  [AddLeftStrictMono α] [AddLeftReflectLT α]
-- given
  (a b : α) :
-- imply
  a * b > 0 ↔ a > 0 ∧ b > 0 ∨ a < 0 ∧ b < 0 :=
-- proof
  mul_pos_iff


-- created on 2025-04-18
