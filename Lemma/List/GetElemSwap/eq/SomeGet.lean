module
public import Initialize.Tactic.Attr.Basic
open List


@[path]
private lemma main
  {s : List α}
-- given
  (i j : Fin s.length) :
-- imply
  (s.swap i j)[i]? = some (s[j.val]'j.isLt) :=
-- proof
  (Fin.getElem?_fin (s.swap i j) i).trans
    ((List.getElem?_eq_getElem (List.length_swap.symm ▸ i.isLt)).trans
      (congrArg some (List.getElem_swap_left_of_lt j.isLt (List.length_swap.symm ▸ i.isLt))))

@[path]
private lemma left
  {s : List α}
-- given
  (i j : Fin s.length) :
-- imply
  (s.swap i j)[j]? = some (s[i.val]'i.isLt) :=
-- proof
  (Fin.getElem?_fin (s.swap i j) j).trans
    ((List.getElem?_eq_getElem (List.length_swap.symm ▸ j.isLt)).trans
      (congrArg some (List.getElem_swap_right_of_lt i.isLt (List.length_swap.symm ▸ j.isLt))))


-- created on 2025-05-15
-- updated on 2026-12-07
