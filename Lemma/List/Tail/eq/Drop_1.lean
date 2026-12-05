module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.Tail.eq.Drop_1)
- [comm](?lemma=List.Drop_1.eq.Tail)
-/
@[path, comm]
private lemma main
-- given
  (s : List α) :
-- imply
  s.tail = s.drop 1 := by
-- proof
  simp


-- created on 2025-05-05
-- updated on 2026-12-05
