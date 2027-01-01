import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Abbrev.FiniteTensorCategoryFPData.FormalProjectiveSumI


open FiniteTensorCategoryFPData



/--
[regularObject_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObject.lean)
-/
@[path]
private lemma regularObject_coeff
  {D : FiniteTensorCategoryFPData}
  {i : D.I} :
-- imply
  D.regularObject.coeff i = D.fpDimSimple i := by
-- proof
  classical
  simp [regularObject, FormalProjectiveSum.coeff, FormalProjectiveSum.basis, Finsupp.single_apply]



/--
[fpdimRegularObject_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObject.lean)
-/
@[path]
private lemma fpdimRegularObject_eq
  {D : FiniteTensorCategoryFPData} :
-- imply
  D.fpdimRegularObject = ∑ i : D.I, D.fpDimSimple i * D.fpDimProjCover i := by
-- proof
  simp [fpdimRegularObject, FormalProjectiveSum.fpdim, regularObject_coeff]



-- created on 2026-10-23


-- created on 2026-10-23
-- created on 2026-10-23
