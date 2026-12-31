import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander


@[path]
private lemma main
  {x y : Tensor (Fin n) [n]}
  {a : Tensor α [n]}
-- given
  (h : x = y) :
-- imply
  [i < n] a[x[i]] = [i < n] a[y[i]] := by
-- proof
  rw [h]

@[path]
private lemma ndarray
  {x y : NDArray (Fin n) [n]}
  {a : NDArray α [n]}
-- given
  (h : x = y) :
-- imply
  [i : n] a.get ((x.get i).data ⟨0, by simp⟩) =
    [i : n] a.get ((y.get i).data ⟨0, by simp⟩) := by
-- proof
  rw [h]


-- created on 2021-08-26
-- updated on 2026-12-11
