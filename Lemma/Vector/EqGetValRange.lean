import Lemma.Vector.GetVal.eq.Get.of.Lt
import Lemma.Vector.EqGetRange
open Vector


@[path]
private lemma main
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  (List.Vector.range n).val[i] = i := by
-- proof
  simp_all [GetVal.eq.Get.of.Lt]
  apply EqGetRange

@[path]
private lemma Fun
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  (Function.range n).val[i]'(by simp [Function.val]) = i := by
-- proof
  simp [Function.val, Function.range, List.getElem_ofFn]


-- created on 2025-07-05
-- updated on 2026-11-29
