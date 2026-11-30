import Instance.Data.Tensor.Tensor
import Lemma.Finset.UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0
open Tensor Finset


/--
attribute generated:
- [path](?lemma=Tensor.DataSum.eq.Sum_Data)
- [comm](?lemma=Tensor.DataSum.eq.Sum_Data)
-/
@[path, comm]
private lemma main
  [DecidableEq ι]
  [AddCommMonoid α]
-- given
  (S : Finset ι)
  (A : ι → Tensor α s) :
-- imply
  (∑ i ∈ S, A i).data = ∑ i ∈ S, (A i).data := by
-- proof
  apply UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 (f := Tensor.data) _ _ S A
  ·
    aesop
  ·
    simp [DataAdd.eq.AddDataS]

@[path, comm]
private lemma ndarray
  [DecidableEq ι]
  [AddCommMonoid α]
-- given
  (S : Finset ι)
  (A : ι → NDArray α s) :
-- imply
  (∑ i ∈ S, A i).data = ∑ i ∈ S, (A i).data := by
-- proof
  apply UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 (f := NDArray.data)
  ·
    rfl
  ·
    intro a b
    rfl


-- created on 2025-07-14
-- updated on 2026-11-29
