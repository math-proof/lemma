import Lemma.Hyperreal.Any_IsSt.is.NotInfinite
import Def.Data.Tensor.Prod
import Theorem.Analysis.Real.Relational
import Instance.Data.Tensor.Defs.Part3
import Def.Data.Tensor.Defs.Part4
open Hyperreal


/--
| attributes | lemma |
| :---: | :---: |
| path | Tensor.NotInfiniteGetData |
| fin | Tensor.NotInfiniteGetData.fin |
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


-- created on 2026-08-08
