import Theorem.Data.Tensor.Functions


/--
attribute generated:
- [path](?lemma=Tensor.XEq.is.XEqDataS)
- [comm](?lemma=Tensor.XEq.is.XEqDataS)
- [mp](?lemma=Tensor.XEq.is.XEqDataS)
- [mpr](?lemma=Tensor.XEq.is.XEqDataS)
-/
@[path, comm, mp, mpr]
private lemma main
  [XEq α]
-- given
  (A B : Tensor α s) :
-- imply
  A ≈ B ↔ A.data ≈ B.data := by
-- proof
  cases A
  cases B
  aesop


-- created on 2025-12-23
