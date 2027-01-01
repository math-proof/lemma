import Instance.Data.Int.Integers
import Notation.Data.Int.Integers
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Odd.is.Any_Eq_AddMul2)
- [comm](?lemma=Nat.Odd.is.Any_Eq_AddMul2)
- [mp](?lemma=Nat.Odd.is.Any_Eq_AddMul2)
- [mpr](?lemma=Nat.Odd.is.Any_Eq_AddMul2)
-/
@[path, comm, mp, mpr]
private lemma main
  [Semiring α]
-- given
  (n : α) :
-- imply
  n is odd ↔ ∃ k, n = 2 * k + 1 :=
-- proof
  odd_iff_exists_bit1


-- created on 2025-03-04
-- updated on 2026-10-26
