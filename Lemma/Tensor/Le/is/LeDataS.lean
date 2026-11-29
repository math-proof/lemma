import Instance.Data.Tensor.Defs.Part2


/--
attribute generated:
- [path](?lemma=Tensor.Le.is.LeDataS)
- [comm](?lemma=Tensor.Le.is.LeDataS)
- [mp](?lemma=Tensor.Le.is.LeDataS)
- [mpr](?lemma=Tensor.Le.is.LeDataS)
-/
@[path, comm, mp, mpr]
private lemma main
  [LE α]
-- given
  (A B : Tensor α s) :
-- imply
  A ≤ B ↔ A.data ≤ B.data := by
-- proof
  cases A
  cases B
  simp only [LE.le]


-- created on 2026-07-26
-- updated on 2026-11-20
