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
  have hv := ValCast.eq.Val.of.Eq.fun h.symm v
  rw [← hv]
  simp only [Function.val]
  rw [← List.ofFn_fin_append]
  congr 1
  exact Fin.append_castAdd_natAdd


-- created on 2025-05-09
-- updated on 2026-11-29
