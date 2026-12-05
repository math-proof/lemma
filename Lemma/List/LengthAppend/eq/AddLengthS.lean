module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.LengthAppend.eq.AddLengthS)
- [comm](?lemma=List.AddLengthS.eq.LengthAppend)
-/
@[path, comm]
private lemma main
-- given
  (a b : List α) :
-- imply
  (a ++ b).length = a.length + b.length := by
-- proof
  apply List.length_append


-- created on 2025-05-08
-- updated on 2026-12-05
