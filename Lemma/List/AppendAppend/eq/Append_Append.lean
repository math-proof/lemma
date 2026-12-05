module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.AppendAppend.eq.Append_Append)
- [comm](?lemma=List.Append_Append.eq.AppendAppend)
-/
@[path, comm]
private lemma main
-- given
  (a b c : List α) :
-- imply
  a ++ b ++ c = a ++ (b ++ c) :=
-- proof
  List.append_assoc a b c


-- created on 2025-05-17
-- updated on 2026-12-05
