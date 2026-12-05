module
public import Theorem.Nat.Lt_Sub.of.LtAdd
open Nat


/--
attribute generated:
- [path](?lemma=List.GetDrop.eq.Get_Add.of.GtLength_Add)
- [comm](?lemma=List.Get_Add.eq.GetDrop.of.GtLength_Add)
-/
@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length > i + j) :
-- imply
  have : j < (s.drop i).length :=
    (List.length_drop (i := i) (l := s)).symm ▸ Lt_Sub.of.LtAdd.left h
  (s.drop i)[j] = s[i + j] :=
-- proof
  (List.getElem_drop' h).symm


-- created on 2025-06-07
-- updated on 2026-12-05
