import Theorem.Algebra.Power.Part2
import Lemma.Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Eq_0.is.EqSquare_0)
- [mp 6](?lemma=Nat.Eq_0.is.EqSquare_0)
- [mpr](?lemma=Nat.Eq_0.is.EqSquare_0)
- [mp.mt 6](?lemma=Nat.Eq_0.is.EqSquare_0)
- [mpr.mt](?lemma=Nat.Eq_0.is.EqSquare_0)
-/
@[path, mp 6, mpr, mp.mt 6, mpr.mt]
private lemma main
  [MonoidWithZero α]
  [NoZeroDivisors α]
  [NeZero (1 : α)]
-- given
  (x : α) :
-- imply
  x = 0 ↔ x² = 0 :=
-- proof
  ⟨Pow.eq.Zero.of.Eq_0.Gt_0 two_pos, Eq_0.of.Pow.eq.Zero.Gt_0 two_pos⟩


-- created on 2025-12-20
-- updated on 2026-10-26
