import Lemma.Tensor.DataSum.eq.Sum_DataSelect
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.DataSum.eq.Sum_DataSelect.of.Lt)
- [comm](?lemma=Tensor.Sum_DataSelect.eq.DataSum.of.Lt)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α s)
  (h_d : d < s.length) :
-- imply
  (X.sum d).data = ∑ i, (X.select ⟨d, h_d⟩ i).data := by
-- proof
  have := DataSum.eq.Sum_DataSelect X ⟨d, h_d⟩
  aesop

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α s)
  (h_d : d < s.length) :
-- imply
  (X.sum d).data = ∑ i, (X.select ⟨d, h_d⟩ i).data := by
-- proof
  have := DataSum.eq.Sum_DataSelect.ndarray X ⟨d, h_d⟩
  aesop


-- created on 2026-04-24
-- updated on 2026-12-27
