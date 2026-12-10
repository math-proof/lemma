import Lemma.Hyperreal.Any_IsSt.is.NotInfinite
import Instance.Analysis.Real.Relational
import Instance.Data.Tensor.Defs.Part3
open Hyperreal


/--
attribute generated:
- [path](?lemma=Tensor.NotInfiniteGetData)
- [fin](?lemma=Tensor.NotInfiniteGetData.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor ℝ s)
  (i : Fin s.prod) :
-- imply
  ¬(X : Tensor ℝ* s).data[i] → ∞ := by
-- proof
  rw [← Any_IsSt.is.NotInfinite]
  refine Exists.intro X.data[i] ?_
  simp [Tensor.map, GetElem.getElem]

@[path]
private lemma ndarray
-- given
  (X : NDArray ℝ s)
  (i : Fin s.prod) :
-- imply
  ¬(X : NDArray ℝ* s).data i → ∞ := by
-- proof
  rw [← Any_IsSt.is.NotInfinite]
  refine Exists.intro (X.data i) ?_
  simp [NDArray.map]


-- created on 2026-08-08
-- updated on 2026-12-11
