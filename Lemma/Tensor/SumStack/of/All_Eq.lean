import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander


@[path]
private lemma main
  [Add α] [Zero α]
  {X Y : Fin n → Tensor α s}
-- given
  (h : ∀ i : Fin n, X[i] = Y[i]) :
-- imply
  ∑ i < n, X[i] = ∑ i < n, Y[i] := by
-- proof
  have := h
  aesop

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {X Y : Fin n → NDArray α s}
-- given
  (h : ∀ i : Fin n, X[i] = Y[i]) :
-- imply
  ([i : n] X[i]).sum 0 = ([i : n] Y[i]).sum 0 := by
-- proof
  have := h
  aesop


-- created on 2026-07-22
-- updated on 2026-12-11
