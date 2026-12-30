module
public import Lemma.List.Drop_SubLength_1.eq.Get_SubLength_1.GeLength_1
open List


/--
attribute generated:
- [path](?lemma=List.Drop.eq.ListGetS.of.GeLength_2)
- [comm](?lemma=List.ListGetS.eq.Drop.of.GeLength_2)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ 2) :
-- imply
  s.drop (s.length - 2) =
    [s[s.length - 2]'(Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two h) Nat.zero_lt_two),
     s[s.length - 1]'(Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two h) Nat.one_pos)] := by
-- proof
  rw [Drop.eq.Cons_Drop_Add_1.GtLength (by omega)]
  apply (List.cons.injEq _ _ _ _).mpr
  constructor
  ·
    rfl
  ·
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    apply Drop_SubLength_1.eq.Get_SubLength_1.GeLength_1
    omega


-- created on 2026-01-03
-- updated on 2026-12-30
