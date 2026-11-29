import Lemma.Nat.Even.is.Any_Eq_Mul2
import Lemma.Nat.Odd.is.Any_Eq_AddMul2
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Even.is.OddAdd_1)
- [comm](?lemma=Nat.Even.is.OddAdd_1)
- [mp](?lemma=Nat.Even.is.OddAdd_1)
- [mpr](?lemma=Nat.Even.is.OddAdd_1)
-/
@[path, comm, mp, mpr]
private lemma main
  [IntegerRing Z]
-- given
  (n : Z) :
-- imply
  n is even ↔ (n + 1) is odd := by
-- proof
  rw [Even.is.Any_Eq_Mul2]
  rw [Odd.is.Any_Eq_AddMul2]
  simp


-- created on 2025-08-13
