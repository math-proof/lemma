module
public import Lemma.List.Drop.eq.Cons_Drop_Add_1.GtLength
public import Lemma.List.Drop.eq.Nil
open List Nat
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h_s : s.length > 0) :
-- imply
  s.drop (s.length - 1) = [s[s.length - 1]] := by
-- proof
  
  rw [Drop.eq.Cons_Drop_Add_1.GtLength (by omega)]
  rw [EqAddSub.of.Ge (by omega)]
  rw [Drop.eq.Nil]


-- created on 2025-10-22
-- updated on 2026-12-30
