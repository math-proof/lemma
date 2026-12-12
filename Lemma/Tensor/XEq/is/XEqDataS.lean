import Instance.Data.Tensor.IsClose


/--
attribute generated:
- [path](?lemma=Tensor.XEq.is.XEqDataS)
- [comm](?lemma=Tensor.XEqDataS.is.XEq)
- [mp](?lemma=Tensor.XEqDataS.of.XEq)
- [mpr](?lemma=Tensor.XEq.of.XEqDataS)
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

@[path, comm, mp, mpr]
private lemma ndarray
  [XEq α]
-- given
  (A B : NDArray α s) :
-- imply
  A ≈ B ↔ A.data ≈ B.data :=
-- proof
  Iff.rfl


-- created on 2025-12-23
-- updated on 2026-12-11
