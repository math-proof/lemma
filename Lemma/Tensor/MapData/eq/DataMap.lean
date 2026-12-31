import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons


/--
attribute generated:
- [path](?lemma=Tensor.MapData.eq.DataMap)
- [comm](?lemma=Tensor.DataMap.eq.MapData)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (X : Tensor α s) :
-- imply
  X.data.map f = (X.map f).data := by
-- proof
  rfl

@[path, comm]
private lemma ndarray
  {f : α → β}
-- given
  (X : NDArray α s) :
-- imply
  (fun i => f (X.data i)) = (X.map f).data := by
-- proof
  rfl


-- created on 2026-07-29
-- updated on 2026-12-10
