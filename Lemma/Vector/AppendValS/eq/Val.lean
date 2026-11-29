import Instance.Data.Fin.Append
import Instance.Data.Fin.Fun
import Instance.Data.Vector.Vector
import Lemma.List.EqAppendTake__Drop
open List


@[path]
private lemma main
-- given
  (v : List.Vector α (m + n)) :
-- imply
  (v.take m).val ++ (v.drop m).val = v.val := by
-- proof
  simp [List.Vector.take]
  simp [List.Vector.drop]
  cases v
  simp

@[path]
private lemma Fun
-- given
  (v : Fin (m + n) → α) :
-- imply
  (v.take m) ++ (v.drop m) = v := by
-- proof
  funext i
  change Fin.append (fun k => v[Fin.castAdd n k]) (fun j => v[Fin.natAdd m j]) i = v[i]
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp


-- created on 2025-05-09
-- updated on 2026-11-29
