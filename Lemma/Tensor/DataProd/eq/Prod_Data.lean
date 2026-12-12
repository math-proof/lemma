import Instance.Data.Tensor.Tensor
import Lemma.Tensor.EqData1'1
import Lemma.Finset.UFnProd.eq.Prod_UFn.All_EqUFnMul.EqUFn_1
open Tensor Finset


/--
attribute generated:
- [path](?lemma=Tensor.DataProd.eq.Prod_Data)
- [comm](?lemma=Tensor.Prod_Data.eq.DataProd)
-/
@[path, comm]
private lemma main
  [DecidableEq ι]
  [CommMonoid α]
-- given
  (S : Finset ι)
  (A : ι → Tensor α s) :
-- imply
  (∏ i ∈ S, A i).data = ∏ i ∈ S, (A i).data := by
-- proof
  apply UFnProd.eq.Prod_UFn.All_EqUFnMul.EqUFn_1 (f := Tensor.data) _ _ S A
  ·
    apply EqData1'1
  ·
    simp [DataMul.eq.MulDataS]

@[path, comm]
private lemma ndarray
  [DecidableEq ι]
  [CommMonoid α]
-- given
  (S : Finset ι)
  (A : ι → NDArray α s) :
-- imply
  (∏ i ∈ S, A i).data = ∏ i ∈ S, (A i).data :=
-- proof
  map_prod
    ({ toFun := NDArray.data
       map_one' := rfl
       map_mul' := fun _ _ => rfl } : NDArray α s →* (Fin s.prod → α)) A S


-- created on 2026-09-06
-- updated on 2026-12-12
