import Def.FunctionFin.FunctionFin.Eq
import Lemma.Vector.EqGetReplicate
import Lemma.Vector.GetTake.eq.Get.of.Lt_Min
open Vector


@[path]
private lemma main
-- given
  (x : α)
  (n d : ℕ) :
-- imply
  (List.Vector.replicate n x).take d = List.Vector.replicate (d ⊓ n) x := by
-- proof
  ext i
  rw [GetTake.eq.Get.of.Lt_Min.fin]
  repeat rw [EqGetReplicate]

@[path]
private lemma Fun
-- given
  (x : α)
  (n d : ℕ) :
-- imply
  Function.take (d ⊓ n) (n := n) (Function.replicate n x) =
    (Function.replicate (d ⊓ n) x).cast (by omega) := by
-- proof
  funext i
  simp [Function.take, Function.replicate, Function.cast, List.Vector.get_eq_get_toList,
    List.Vector.toList_take, List.Vector.toList_ofFn, List.getElem_take]


-- created on 2025-11-30
-- updated on 2026-11-30
