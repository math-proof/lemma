import Lemma.Tensor.EqData1'1
import Lemma.Vector.EqGet1_1.of.Lt
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Tensor.Type
open Tensor Vector


@[path]
private lemma main
  [One α] :
-- imply
  (1 : Tensor α []).item = 1 := by
-- proof
    simp only [Tensor.item, EqData1'1]
    exact Vector.EqGet1_1.of.Lt.fin (i := 0) Nat.zero_lt_one

@[path]
private lemma ndarray
  [One α] :
-- imply
  (1 : NDArray α []).item = 1 :=
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-15
