import Lemma.Vector.AppendValS.eq.Val
import Lemma.Vector.ValCast.eq.Val.of.Eq
open Vector


@[path]
private lemma main
-- given
  (h : m + n = N)
  (v : List.Vector α N) :
-- imply
  (v.take m).val ++ (v.drop m).val = v.val := by
-- proof
  let v' : List.Vector α (m + n) := cast (by rw [h]) v
  have := AppendValS.eq.Val v'
  rw [show v'.val = v.val by grind] at this
  simp [List.Vector.take, List.Vector.drop] at *
  cases v'
  cases v
  simp

@[path]
private lemma Fun
-- given
  (h : m + n = N)
  (v : Fin N → α) :
-- imply
  (Function.take m (v.cast h.symm)).val ++ (Function.drop m (v.cast h.symm)).val = v.val := by
-- proof
  let w := v.cast h.symm
  have hw : List.ofFn w = List.ofFn v := ValCast.eq.Val.of.Eq.fun h.symm v
  have h4 : List.ofFn (w.take m) = List.take m (List.ofFn w) := by
    rw [← List.Vector.toList_ofFn, Function.take, List.Vector.ofFn_get,
      List.Vector.toList_take, List.Vector.toList_ofFn]
  have h5 : List.ofFn (w.drop m) = List.drop m (List.ofFn w) := by
    rw [← List.Vector.toList_ofFn, Function.drop, List.Vector.ofFn_get,
      List.Vector.toList_drop, List.Vector.toList_ofFn]
  simp only [Function.val]
  rw [h4, h5, List.take_append_drop, hw]


-- created on 2025-05-09
-- updated on 2026-12-02
