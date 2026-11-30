import Lemma.Vector.MapGetSlice.eq.GetSliceMap
import Instance.Data.Fin.Exp
import Instance.Data.Vector.Functions
open Vector Exp


@[path]
private lemma main
  [Exp α]
-- given
  (x : List.Vector α n)
  (s : Slice) :
-- imply
  exp (x.getSlice s) = (exp x).getSlice s := by
-- proof
  simp [Exp.exp]
  rw [MapGetSlice.eq.GetSliceMap]

@[path]
private lemma Fun
  [Exp α]
-- given
  (x : Fin n → α)
  (s : Slice) :
-- imply
  exp (Function.getSliceFin x s) = Function.getSliceFin (exp x) s := by
-- proof
  rfl


-- created on 2026-08-14
-- updated on 2026-11-29
