import Instance.Data.Tensor.Defs.Part2


/--
attribute generated:
- [path](?lemma=Tensor.Le.is.LeDataS)
- [comm](?lemma=Tensor.LeDataS.is.Le)
- [mp](?lemma=Tensor.LeDataS.of.Le)
- [mpr](?lemma=Tensor.Le.of.LeDataS)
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

@[path, comm, mp, mpr]
private lemma ndarray
  [LE α]
-- given
  (A B : NDArray α s) :
-- imply
  A ≤ B ↔ A.data ≤ B.data := by
-- proof
  rfl


-- created on 2026-07-26
-- updated on 2026-12-09
