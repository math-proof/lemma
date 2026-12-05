module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.Cons_Append.eq.AppendCons)
- [comm](?lemma=List.AppendCons.eq.Cons_Append)
-/
@[path, comm]
private lemma main
-- given
  (x : α)
  (a b : List α) :
-- imply
  x :: (a ++ b) = x :: a ++ b :=
-- proof
  List.cons_append.symm


-- created on 2025-06-20
-- updated on 2026-12-05
