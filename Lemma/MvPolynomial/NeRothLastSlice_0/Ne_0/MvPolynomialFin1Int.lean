module
public import Lemma.Fin.CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndexRothLastTail.RothMvIndexAdd_1
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {P : MvPolynomial (Fin 1) ℤ}
-- given
  (h_P : P ≠ 0) :
-- imply
  rothLastSlice P (0 : RothMvIndex 0) ≠ 0 := by
-- proof
  intro hzero
  apply h_P
  ext d
  have htail : rothLastTail d = (0 : RothMvIndex 0) := Subsingleton.elim _ _
  rw [← EqRothLastIndexRothLastTail.RothMvIndexAdd_1 d, htail,
    ← CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex, hzero]
  simp


-- created on 2026-10-21
-- updated on 2026-12-20
