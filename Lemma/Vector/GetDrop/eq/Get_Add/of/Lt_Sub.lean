import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.GetDrop.eq.Get_Add.of.Lt_Sub)
- [fin](?lemma=Vector.GetDrop.eq.Get_Add.of.Lt_Sub)
-/
@[path, fin]
private lemma main
-- given
  (h_j : j < m - n)
  (v : List.Vector α m) :
-- imply
  (v.drop n)[j] = v[n + j] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [List.Vector.drop]
  cases v
  simp

@[path, Fun]
private lemma Fun
-- given
  (h_j : j < m - n)
  (v : Fin m → α) :
-- imply
  (Function.drop n (n := m) (fun i => v ⟨i.1, by omega⟩))[j]'(h_j) = v[n + j] := by
-- proof
  simp [Function.drop, List.Vector.get_eq_get_toList, List.Vector.toList_drop,
    List.Vector.toList_ofFn, List.getElem_drop]


-- created on 2025-05-31
-- updated on 2026-11-29
