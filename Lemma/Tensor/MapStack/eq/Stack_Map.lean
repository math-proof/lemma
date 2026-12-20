import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetMap.eq.MapGet
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MapStack.eq.Stack_Map)
- [comm](?lemma=Tensor.Stack_Map.eq.MapStack)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (X : Fin n → Tensor α s) :
-- imply
  ([i < n] X[i]).map f = [i < n] X[i].map f := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  have hR : ([k < n] map f X[k]).get i = map f X[i] := by
    simpa using EqGetStack.fin (f := fun k => map f X[k]) i
  rw [hR]
  have hL : (map f ([k < n] X[k])).get i = map f (([k < n] X[k]).get i) :=
    GetMap.eq.MapGet.fin (X := [k < n] X[k]) f (i := ⟨i, by simp [Tensor.length]⟩)
  rw [hL]
  congr 1
  have hM : ([k < n] X[k]).get i = X[i] := by
    simpa using EqGetStack.fin (f := fun k => X[k]) i
  rw [hM]

@[path, comm]
private lemma ndarray
  {f : α → β}
-- given
  (X : Fin n → NDArray α s) :
-- imply
  ([i : n] X[i]).map f = [i : n] X[i].map f := by
-- proof
  rfl


-- created on 2026-07-29
-- updated on 2026-12-20
