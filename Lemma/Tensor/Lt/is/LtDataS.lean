import Instance.Data.Tensor.Defs.Part2


/--
attribute generated:
- [path](?lemma=Tensor.Lt.is.LtDataS)
- [comm](?lemma=Tensor.Lt.is.LtDataS)
- [mp](?lemma=Tensor.Lt.is.LtDataS)
- [mpr](?lemma=Tensor.Lt.is.LtDataS)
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


-- created on 2026-07-26
-- updated on 2026-11-20
