module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndex.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {n : ℕ}
-- given
  (r : Fin (n + 1) → ℕ)
  (i : RothMvIndex n)
  (a : ℕ) :
-- imply
  rothMvWeight r (rothLastIndex i a) =
    rothMvWeight (fun h ↦ r[h.castSucc]) i + (a : ℝ) / r[Fin.last n] := by
-- proof
  unfold rothMvWeight
  rw [Fin.sum_univ_castSucc]
  simp only [EqRothLastIndex.RothMvIndex, EqRothLastIndex_Last.of.RothMvIndex]
  rfl


-- created on 2026-10-21
-- updated on 2026-12-20
