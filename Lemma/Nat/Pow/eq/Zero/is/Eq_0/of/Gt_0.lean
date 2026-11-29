import Lemma.Nat.EqPow0_0.of.Gt_0
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
- [comm](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
- [mp](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
- [mpr 6](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
- [mp.mt](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
- [mpr.mt 6](?lemma=Nat.Pow.eq.Zero.is.Eq_0.of.Gt_0)
-/
@[path, comm, mp, mpr 6, mp.mt, mpr.mt 6]
private lemma main
  [MonoidWithZero α]
  [NoZeroDivisors α]
  [NeZero (1 : α)]
  {x : α}
  {n : ℕ}
-- given
  (hn : n > 0) :
-- imply
  x ^ n = 0 ↔ x = 0 :=
-- proof
  ⟨(pow_eq_zero_iff hn.ne').mp, (EqPow0_0.of.Gt_0.Eq_0 · hn)⟩


-- created on 2018-11-03
-- updated on 2026-08-23
