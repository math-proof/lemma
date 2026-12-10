import Lemma.Nat.AddAdd.eq.Add_Add
open Nat


@[path]
private lemma main
  [AddCommSemigroup α]
  {a b : α} :
-- imply
  a + (b + c) = b + (a + c) := by
-- proof
  rw [Add_Add.eq.AddAdd]
  rw [add_comm (b := b)]
  rw [AddAdd.eq.Add_Add]


-- created on 2025-07-18
-- updated on 2026-12-10
