import Lemma.Vector.EqGetReplicate
import Lemma.Vector.GetDrop.eq.Get_Add.of.Lt_Sub
open Vector


@[path]
private lemma main
-- given
  (x : α)
  (n d : ℕ) :
-- imply
  (List.Vector.replicate n x).drop d = List.Vector.replicate (n - d) x := by
-- proof
  ext i
  rw [GetDrop.eq.Get_Add.of.Lt_Sub.fin]
  repeat rw [EqGetReplicate]

@[path]
private lemma Fun
-- given
  (x : α)
  (n d : ℕ) :
-- imply
  (Function.replicate n x).drop d = Function.replicate (n - d) x := by
-- proof
  ext i
  simp [Function.drop, Function.replicate, List.Vector.get_eq_get_toList,
    List.Vector.toList_drop, List.Vector.toList_ofFn, List.getElem_drop]


-- created on 2025-11-30
-- updated on 2026-12-10
