import Theorem.Data.Tensor.Functions
import Lemma.List.EqEraseIdx.of.LeLength
open List


@[path, comm]
private lemma main
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) (EqEraseIdx.of.LeLength h).symm) X).keepdim = X := by
-- proof
  simp_all [Tensor.keepdim]


-- created on 2025-11-28
