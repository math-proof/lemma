import Lemma.Vector.SumCons.eq.Add_Sum
import Lemma.Vector.EqCons_Tail
import Lemma.Vector.Sum.eq.Zero
import Lemma.Vector.EqHeadD
import Lemma.Vector.EqHeadDCons
open Vector


@[path]
private lemma main
  [AddMonoid α]
-- given
  (v : List.Vector α n) :
-- imply
  v.sum = v.headD 0 + v.tail.sum := by
-- proof
  match n with
  | 0 =>
    simp [EqHeadD, Sum.eq.Zero]
  | n + 1 =>
    rw [Eq_Cons_Tail v]
    simp [SumCons.eq.Add_Sum, EqHeadDCons]

@[path]
private lemma Fun
  [AddCommMonoid α]
-- given
  (v : Fin n → α) :
-- imply
  v.sum = v.headD 0 + v.tail.sum := by
-- proof
  match n with
  | 0 =>
    simp [EqHeadD.fun, Sum.eq.Zero.fun]
  | n + 1 =>
    have h := SumCons.eq.Add_Sum.fun v.head v.tail
    rw [EqCons_Tail.fun_head v] at h
    simpa [Function.headD, Function.head] using h


-- created on 2024-07-01
-- updated on 2026-12-05
