import Lemma.Nat.Even.is.OddAdd_1
import Lemma.Nat.Odd.is.NotEven
open Nat Bool


/--
attribute generated:
- [path](?lemma=Nat.EvenAdd_1.is.Odd)
- [comm](?lemma=Nat.EvenAdd_1.is.Odd)
- [mp](?lemma=Nat.EvenAdd_1.is.Odd)
- [mpr](?lemma=Nat.EvenAdd_1.is.Odd)
-/
@[path, comm, mp, mpr]
private lemma main
  [IntegerRing Z]
-- given
  (n : Z) :
-- imply
  (n + 1) is even ↔ n is odd := by
-- proof
  rw [Even.is.NotOdd]
  rw [← IffNotS.of.Iff (Even.is.OddAdd_1 n)]
  rw [Odd.is.NotEven]


-- created on 2026-08-16
