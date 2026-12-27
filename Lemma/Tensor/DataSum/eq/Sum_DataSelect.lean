import Lemma.Tensor.Sum.eq.Sum_Select
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.DataSum.eq.Sum_DataSelect)
- [comm](?lemma=Tensor.Sum_DataSelect.eq.DataSum)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α s)
  (d : Fin s.length) :
-- imply
  (X.sum d).data = ∑ i, (X.select d i).data := by
-- proof
  rw [Sum.eq.Sum_Select]
  rw [DataSum.eq.Sum_Data]

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α s)
  (d : Fin s.length) :
-- imply
  (X.sum d).data = ∑ i, (X.select d i).data := by
-- proof
  rw [Sum.eq.Sum_Select.ndarray]
  rw [DataSum.eq.Sum_Data.ndarray]


-- created on 2025-11-28
-- updated on 2026-12-26
