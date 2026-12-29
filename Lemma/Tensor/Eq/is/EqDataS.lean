module
public import Structure.Data.Tensor.Defs


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.EqDataS)
- [comm](?lemma=Tensor.EqDataS.is.Eq)
- [mp](?lemma=Tensor.EqDataS.of.Eq)
- [mpr](?lemma=Tensor.Eq.of.EqDataS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Tensor α s) :
-- imply
  A = B ↔ A.data = B.data := by
-- proof
  cases A
  cases B
  simp

@[path, comm, mp, mpr]
private lemma ndarray
-- given
  (A B : NDArray α s) :
-- imply
  A = B ↔ A.data = B.data := by
-- proof
  cases A
  cases B
  simp


-- created on 2025-05-06
-- updated on 2026-12-28
