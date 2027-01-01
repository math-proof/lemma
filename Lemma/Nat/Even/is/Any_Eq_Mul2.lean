import Instance.Data.Int.Integers
import Notation.Data.Int.Integers
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Even.is.Any_Eq_Mul2)
- [comm](?lemma=Nat.Even.is.Any_Eq_Mul2)
- [mp](?lemma=Nat.Even.is.Any_Eq_Mul2)
- [mpr](?lemma=Nat.Even.is.Any_Eq_Mul2)
-/
@[path, comm, mp, mpr]
private lemma main
  [Semiring α]
-- given
  (n : α) :
-- imply
  n is even ↔ ∃ k, n = 2 * k :=
-- proof
  even_iff_exists_two_mul


-- created on 2025-08-13
