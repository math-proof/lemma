module
public import Lemma.List.Drop.eq.Cons_Drop_Add_1.of.GtLength
public import Lemma.List.Drop.eq.Nil
open List Nat


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.drop (s.length - 1) = [s[s.length - 1]'(Nat.sub_one_lt (Nat.ne_of_gt h))] := by
-- proof
  rw [Drop.eq.Cons_Drop_Add_1.of.GtLength (by simp_all)]
  rw [EqAddSub.of.Ge (by linarith)]
  rw [Drop.eq.Nil]


-- created on 2025-06-17
-- updated on 2026-12-05
