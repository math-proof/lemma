import Instance.Data.Tensor.Defs.Part2
import Instance.Data.Fin.Arithmetic


/--
attribute generated:
- [path](?lemma=Tensor.Lt.is.LtDataS)
- [comm](?lemma=Tensor.LtDataS.is.Lt)
- [mp](?lemma=Tensor.LtDataS.of.Lt)
- [mpr](?lemma=Tensor.Lt.of.LtDataS)
-/
@[path, comm, mp, mpr]
private lemma main
  [LT α]
-- given
  (A B : Tensor α s) :
-- imply
  A < B ↔ A.data < B.data := by
-- proof
  cases A
  cases B
  simp only [LT.lt]

@[path, comm, mp, mpr]
private lemma ndarray
  [LT α]
-- given
  (A B : NDArray α s) :
-- imply
  A < B ↔ A.data < B.data := by
-- proof
  rfl


-- created on 2026-07-26
-- updated on 2026-12-10
