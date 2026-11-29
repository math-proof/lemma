module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=List.ProdTake_1.eq.HeadD_1)
- [comm](?lemma=List.ProdTake_1.eq.HeadD_1)
-/
@[path, comm]
private lemma main
  [Monoid α]
-- given
  (s : List α) :
-- imply
  (s.take 1).prod = s.headD 1 := by
-- proof
  cases s <;>
    simp


-- created on 2025-07-15
-- updated on 2026-11-29
