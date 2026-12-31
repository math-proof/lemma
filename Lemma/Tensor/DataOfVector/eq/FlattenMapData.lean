import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons


@[path]
private lemma main
-- given
  (v : List.Vector (Tensor α s) n) :
-- imply
  (Tensor.OfVector v).data = (v.map Tensor.data).flatten := by
-- proof
  unfold Tensor.OfVector
  simp

@[path]
private lemma ndarray
-- given
  (v : Fin n → NDArray α s) :
-- imply
  (NDArray.OfVector v).data =
    cast (congrArg (fun k => Fin k → α) (List.prod_cons (a := n) (l := s)).symm)
      (v.map NDArray.data).flatten := by
-- proof
  rfl


-- created on 2025-11-01
-- updated on 2026-12-28
