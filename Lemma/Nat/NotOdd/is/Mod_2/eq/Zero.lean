import Instance.Data.Int.Integers
import Initialize.Tactic.Attr.Basic
import Notation.Data.Int.Integers


/--
attribute generated:
- [path](?lemma=Nat.NotOdd.is.Mod_2.eq.Zero)
- [comm](?lemma=Nat.Mod_2.eq.Zero.is.NotOdd)
- [mp](?lemma=Nat.Mod_2.eq.Zero.of.NotOdd)
- [mpr](?lemma=Nat.NotOdd.of.Mod_2.eq.Zero)
-/
@[path, comm, mp, mpr]
private lemma main
  [IntegerRing Z]
-- given
  (n : Z) :
-- imply
  n isn't odd ↔ n % 2 = 0 := by
-- proof
  rw [IntegerRing.odd_iff]
  apply IntegerRing.mod_two_ne_one


-- created on 2025-08-13
-- updated on 2026-12-30
